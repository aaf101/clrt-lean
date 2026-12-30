module

public import CLRT.PlugSizeInfinity
import all CLRT.Geometry
public import CLRT.PlugRawPurifyHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Almost sure limits of the statistics before thresholding in `sec:plugsize`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff
namespace CLRT.PlugSize
open Real

variable {k n m : ℕ} {u : Fin k → ℝ}



def LR (S T : Fin k → ℝ) := lrStatistic (colSq S) (colSq T) (colDot S T)


private theorem direct_LR (S T : Fin k → ℝ) (hq : colSq S < colSq T) :
    LR S T = colDot S T ^ 2 / (colSq T + LR S T - colSq S) := by
  have hp : 0 < colSq T + LR S T - colSq S := by
    unfold LR
    linarith only [hq,(lr_bounds S T).2.1]
  rw [eq_div_iff hp.ne']
  unfold LR lrStatistic
  linarith only [CLRT.char_eq (colSq S) (colSq T) (colDot S T)]


private theorem normalized_LR (S T : Fin k → ℝ) (hq : colSq S < colSq T) :
    LR S T = colDot S (direction T) ^ 2 / (1 + LR S T / colSq T - colSq S / colSq T) := by
  have hq' : 0 < colSq T := lt_of_le_of_lt (Finset.sum_nonneg fun _ _ => sq_nonneg _) hq
  have hp : colDot S (direction T) = colDot S T / √(colSq T) := by
    simp only [direction,colDot,Pi.smul_apply,smul_eq_mul,Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hp,div_pow,sq_sqrt hq'.le,
    show 1 + LR S T / colSq T - colSq S / colSq T =
      (colSq T + LR S T - colSq S)/colSq T by
        rw [sub_div,add_div,div_self hq'.ne'],
    div_div_div_cancel_right₀ hq'.ne']
  exact direct_LR S T hq


private theorem lr_tendsto {ι : Type*} {l : Filter ι} (S : Fin k → ℝ) {T : ι → Fin k → ℝ}
    (hq : Tendsto (fun i => colSq (T i)) l atTop)
    (hu : Tendsto (fun i => direction (T i)) l (𝓝 u)) :
    Tendsto (fun i => LR S (T i)) l (𝓝 (colDot u S ^ 2)) := by
  have h₁ : Tendsto (fun i => colSq S / colSq (T i)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop hq
  have h₂ : Tendsto (fun i => LR S (T i) / colSq (T i)) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₁ ?_ ?_
    · exact fun i => div_nonneg (lr_bounds _ _).2.1 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · exact fun i => div_le_div_of_nonneg_right (lr_bounds _ _).2.2
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hs : Continuous (colDot S) := by unfold colDot; fun_prop
  have h := (((hs.tendsto _).comp hu).pow 2).div ((h₂.const_add 1).sub h₁)
    (by norm_num : (1:ℝ)+0-0 ≠ 0)
  rw [add_zero,sub_zero,div_one,show colDot S u = colDot u S by simp [colDot,mul_comm]] at h
  refine h.congr' ?_
  filter_upwards [hq.eventually (eventually_gt_atTop (colSq S))] with i hi
  exact (normalized_LR S _ hi).symm



private theorem direction_tendsto (W : Fin k → ℝ) (hu : colSq u = 1) :
    Tendsto (fun B : ℝ => colSq (B • u + W)) atTop atTop ∧
    Tendsto (fun B : ℝ => direction (B • u + W)) atTop (𝓝 u) := by
  let v := fun B : ℝ => B⁻¹ • (B • u + W)
  have hi := tendsto_inv_atTop_zero (𝕜:=ℝ)
  have hv : Tendsto v atTop (𝓝 u) := by
    have h := (hi.smul (tendsto_const_nhds (x := W))).const_add u
    rw [zero_smul,add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with B hB
    simp only [v,smul_add,inv_smul_smul₀ hB.ne']
  have hx : Continuous (colSq (ι := Fin k)) := by unfold colSq; fun_prop
  have h := (hx.tendsto _).comp hv
  rw [hu] at h
  constructor
  · refine ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).atTop_mul_pos zero_lt_one h).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with B hB
    simp only [v,Function.comp_apply,colSq_smul]
    field_simp
  · have ht := (h.sqrt.inv₀ (by simp)).smul hv
    rw [sqrt_one,inv_one,one_smul] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with B hB
    exact PlugRaw.scale_direction (inv_pos.mpr hB) _


theorem strong_statistics (m : ℕ) (hu : colSq u = 1) :
    ∀ᵐ x ∂law (m+2) (0:Fin k → ℝ),
      let S := (plugin x).1
      let T := fun b : ℝ => (plugin (adjust (b • u) x)).2
      Tendsto (fun b => colSq (T b)) atTop atTop ∧
      Tendsto (fun b => direction (T b)) atTop (𝓝 u) ∧
      (∀ᶠ b : ℝ in atTop, LR S (T b) = colDot S (T b)^2 /
        (colSq (T b) + LR S (T b) - colSq S)) ∧
      Tendsto (fun b => LR S (T b)) atTop (𝓝 (ratio u x)) := by
  have h : ∀ᵐ x ∂law (m+2) (0:Fin k → ℝ), 0 < secondSD x.2 :=
    measurePreserving_snd.quasiMeasurePreserving.ae ((residual_positive m).mono
      fun _ hx => hx.2)
  filter_upwards [h] with x hx
  intro S T
  let W := (secondSD x.2)⁻¹ • (x.1.2 - coef x.2 • x.1.1)
  have he (b : ℝ) : (b / secondSD x.2) • u + W = T b := by
    change (b / secondSD x.2) • u + W =
        (secondSD x.2)⁻¹ • (b • u + x.1.2 - coef x.2 • x.1.1)
    rw [add_sub_assoc,smul_add,smul_smul,div_eq_mul_inv,mul_comm]
  have hd := tendsto_id.atTop_div_const hx
  obtain ⟨hq,hu'⟩ := direction_tendsto W hu
  have hn : Tendsto (fun b => colSq (T b)) atTop atTop := by
    simpa only [Function.comp_def,id_eq,he] using hq.comp hd
  have hf : Tendsto (fun b => direction (T b)) atTop (𝓝 u) := by
    simpa only [Function.comp_def,id_eq,he] using hu'.comp hd
  refine ⟨hn,hf,(hn.eventually (eventually_gt_atTop (colSq S))).mono
    (fun _ hh => direct_LR _ _ hh),?_⟩
  rw [ratio_eq]
  exact lr_tendsto S hn hf

end CLRT.PlugSize

