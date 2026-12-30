module

public import CLRT.PlugSizeCoupling
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Strong-signal limits in `sec:plugsize`. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace CLRT.PlugSize
open Real

open Conditional FirstOrder

variable {k n m : ℕ} {b c t x y α γ : ℝ}

variable {ι : Type*} {l : Filter ι} {p : ι → Index} {r : Index}
    {B : ι → ℝ} {u : Fin (n+1) → ℝ}

private theorem scaled_decision (p : Index) (S T : Fin (n+1) → ℝ)
    {d : ℝ} (hd : d ≠ 0) :
    let c := critical n p (colSq T)
    let v := d • T
    (asTest (levelRule p.2 n) (n+1)).reject (S,T) =
      if c * (colSq v + d^2*(c-colSq S)) < colDot S v ^ 2 then 1 else 0 := by
  intro c v
  have hz : colDot S v = d * colDot S T := by
    simp only [colDot,v,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [reject_det]
  apply if_congr _ rfl rfl
  rw [hz,mul_pow]
  unfold v
  rw [colSq_smul]
  change 0 < colDot S T ^ 2 - c*(colSq T+c-colSq S) ↔ _
  rw [sub_pos]
  convert (mul_lt_mul_iff_right₀ (sq_pos_of_ne_zero hd)).symm using 2
  ring

theorem strong_decision (hp : Tendsto p l (𝓝 r)) (hB : Tendsto B l atTop)
    (S W : Fin (n+1) → ℝ) (hu : colSq u = 1) (hne : (colDot u S)^2 ≠ star r) :
    Tendsto (fun i => (asTest (levelRule (p i).2 n) (n+1)).reject (S,B i • u + W)) l
      (𝓝 (if star r < (colDot u S)^2 then 1 else 0)) := by
  let T := fun i => B i • u + W
  let v := fun i => (B i)⁻¹ • T i
  let c := fun i => critical n (p i) (colSq (T i))
  have hi := tendsto_inv_atTop_zero.comp hB
  have hn : ∀ᶠ i in l, B i ≠ 0 :=
    (hB.eventually (eventually_gt_atTop 0)).mono (fun _ h => h.ne')
  have hv : Tendsto v l (𝓝 u) := by
    have h := (hi.smul (tendsto_const_nhds (x := W))).const_add u
    rw [zero_smul,add_zero] at h
    refine h.congr' ?_
    filter_upwards [hn] with i h
    simp only [v,T,Function.comp_apply,smul_add,inv_smul_smul₀ h]
  have hx : Continuous (colSq (ι := Fin (n+1))) := by unfold colSq;fun_prop
  have hq : Tendsto (fun i => colSq (T i)) l atTop := by
    have h := (hx.tendsto _).comp hv
    rw [hu] at h
    refine ((hB.atTop_mul_atTop₀ hB).atTop_mul_pos zero_lt_one h).congr' ?_
    filter_upwards [hn] with i h'
    simp only [v,Function.comp_apply,colSq_smul,← sq]
    field_simp
  have hc : Tendsto c l (𝓝 (star r)) := critical_infinity n hp hq
  have hz : Continuous (colDot S) := by unfold colDot;fun_prop
  have h₁ : Tendsto (fun i => c i * (colSq (v i) + ((B i)⁻¹)^2*(c i-colSq S)))
      l (𝓝 (star r)) := by
    have h := hc.mul (((hx.tendsto _).comp hv).add ((hi.pow 2).mul (hc.sub_const (colSq S))))
    simpa only [Function.comp_apply,hu,zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero,mul_one] using h
  have h₂ : Tendsto (fun i => colDot S (v i)^2) l (𝓝 ((colDot u S)^2)) := by
    rw [show colDot u S = colDot S u by simp [colDot,mul_comm]]
    exact ((hz.tendsto _).comp hv).pow 2
  refine (indicator_limit h₁ h₂ hne.symm).congr' ?_
  filter_upwards [hn] with i hi
  exact (scaled_decision (p i) S (T i) (inv_ne_zero hi)).symm

def ratio (u : Fin k → ℝ) (x : Columns k × Columns m) :=
  (colDot u x.1.1)^2/(colSq x.2.1/m)

theorem ratio_eq (u : Fin k → ℝ) (x : Columns k × Columns m) :
    ratio u x = (colDot u ((firstSD x.2)⁻¹ • x.1.1))^2 := by
  have he : colDot u ((firstSD x.2)⁻¹ • x.1.1) = (firstSD x.2)⁻¹ * colDot u x.1.1 := by
    simp only [colDot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [he,mul_pow,inv_pow,firstSD_sq,ratio,div_eq_mul_inv,mul_comm]

theorem ratio_ne (m : ℕ) (hu : colSq u = 1) (c : ℝ) :
    ∀ᵐ x ∂law (m+1) 0, ratio u x ≠ c := by
  let H := fun p : ℝ × ℝ => p.1/(p.2/((m+1:ℕ):ℝ)) ≠ c
  have hm : MeasurableSet {p | H p} := (measurableSet_eq_fun
    (measurable_fst.div (measurable_snd.div_const _)) measurable_const).compl
  refine (projection_pair (m+1) u 0 hu).quasiMeasurePreserving.ae (p:=H) ?_
  rw [ae_prod_reverse hm]
  filter_upwards [chi_pos m] with d hd
  have h : 0 < d/((m+1:ℕ):ℝ) := by positivity
  have he : ∀ᵐ y ∂chiSqLaw 1, y ≠ c*(d/((m+1:ℕ):ℝ)) := by rw [ae_iff];simp
  exact he.mono fun _ hy h' => hy ((div_eq_iff h.ne').mp h')

theorem ratio_tail (m : ℕ) (hu : colSq u = 1) (v : Fin (n+1) → ℝ) (c : ℝ) :
    (∫ x, if c < ratio u x then (1:ℝ) else 0 ∂law m v) = Ftail 1 m c := by
  let A := {p : ℝ × ℝ | c < p.1/(p.2/m)}
  have ha : MeasurableSet A := measurableSet_lt measurable_const (by fun_prop)
  let f := fun x : Columns (n+1) × Columns m => ((colDot u x.1.1)^2,colSq x.2.1)
  have hp := projection_pair m u v hu
  have he : (fun x => if c < ratio u x then (1:ℝ) else 0) =
      (f ⁻¹' A).indicator 1 := by ext; simp only [Set.indicator,f,Set.mem_preimage,
        A,Set.mem_ofPred_eq,ratio,Pi.one_apply];exact if_congr Iff.rfl rfl rfl
  rw [he,integral_indicator_one (hp.measurable ha),hp.measureReal_preimage ha.nullMeasurableSet]
  simp only [A,Ftail,Nat.cast_one,div_one]

theorem strong_limit [l.IsCountablyGenerated] (m : ℕ) (hu : colSq u = 1)
    (hp : Tendsto p l (𝓝 r)) (hB : Tendsto B l atTop) :
    Tendsto (fun i => rejection n (m+2) (p i).2 (B i • u)) l
      (𝓝 (Ftail 1 (m+2) (star r))) := by
  rw [← ratio_tail _ hu 0]
  apply rejection_dct
  have h : ∀ᵐ x ∂law (m+2) (0:Fin (n+1) → ℝ), 0 < secondSD x.2 :=
    measurePreserving_snd.quasiMeasurePreserving.ae ((residual_positive m).mono
      fun _ hx => hx.2)
  filter_upwards [h,ratio_ne (m+1) hu (star r)] with x hx hne
  rw [ratio_eq] at hne ⊢
  let W := (secondSD x.2)⁻¹ • (x.1.2 - coef x.2 • x.1.1)
  refine (strong_decision hp (hB.atTop_div_const hx) _ W hu hne).congr' ?_
  exact Eventually.of_forall fun i => by
    have he : (B i / secondSD x.2) • u + W =
        (secondSD x.2)⁻¹ • (B i • u + x.1.2 - coef x.2 • x.1.1) := by
      rw [add_sub_assoc,smul_add,smul_smul,div_eq_mul_inv,mul_comm]
    dsimp only
    rw [he]
    rfl

theorem overreject (m : ℕ) (hu : colSq u = 1) (hγ : γ ∈ Ioo (0:ℝ) 1) :
    ∀ᶠ b : ℝ in atTop, γ < rejection n (m+2) hγ (b • u) :=
  (strong_limit m hu (tendsto_const_nhds (x:=(⟨γ,hγ⟩ : Index))) tendsto_id).eventually_const_lt
    (Ftail_strict (by omega : 0 < m+2) hγ)

end CLRT.PlugSize
