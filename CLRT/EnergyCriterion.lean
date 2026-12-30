module
public import CLRT.EnergyCells
public import CLRT.EnergyIntegral
import all CLRT.FisherWeighted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

import Mathlib.Tactic.FieldSimp

/-! Intrinsic energy inequality for arbitrary Lipschitz weights (`eq:fisher`). -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Real WithLp
open scoped NNReal
namespace CLRT.Fisher.Energy
open Conditional (gaussian)
open Window
variable {k n : ℕ} {f : (Fin k → ℝ) → ℝ} {A : ℝ≥0}
  {α a b s : ℝ} {u v : Fin k → ℝ}

open FirstOrder Rates

theorem Lip.bounded (hf : Lip f A) (j : Fin k) :
    ∃ D : ℝ, ∀ u : Fin k → ℝ, colSq u = 1 → |f u| ∈ Icc (0:ℝ) D := by
  let e : Fin k → ℝ := Pi.single j 1
  have he : colSq e = 1 := by simp [colSq,e,Pi.single_apply]
  refine ⟨|f e| + (A:ℝ)*2,fun u hu => ⟨abs_nonneg _,?_⟩⟩
  have h := lipschitzOnWith_iff_norm_sub_le.mp hf (x:=toLp 2 u) (unit_vec hu)
    (y:=toLp 2 e) (unit_vec he)
  have hn := norm_sub_le (toLp 2 u : Vec k) (toLp 2 e)
  rw [unit_vec hu,unit_vec he] at hn
  rw [Real.norm_eq_abs] at h
  change |f u - f e| ≤ _ at h
  linarith only [h,mul_le_mul_of_nonneg_left hn A.coe_nonneg,abs_sub_abs_le_abs_sub (f u) (f e)]

def budget (b : ℝ) (f : (Fin k → ℝ) → ℝ) (p : Columns k) :=
  wNorm b f 0 p + 16 * charge b f p

theorem budget_sum (hf : Lip f A) (hm : Measurable f) (j : Fin k) (b : ℝ) :
    Integrable (budget b f) (joint k b) ∧
    (∫ p, budget b f p ∂joint k b) =
      noiseMoment k * ((∫ u, f u^2 ∂directions k) + 16*avgEnergy f) := by
  obtain ⟨D,hD⟩ := hf.bounded j
  obtain ⟨hi,he⟩ := norm_integral j b hm.norm (measurable_const (a:=(0:ℝ)))
    (B := D) (fun u hu => ⟨by rw [Real.norm_eq_abs]; exact hD u hu,
      le_rfl,(hD u hu).1.trans (hD u hu).2⟩)
  have hw : wNorm b (fun u => ‖f u‖) (fun _ => 0) = wNorm b f 0 := by
    ext p; simp [wNorm]
  rw [hw] at hi he
  obtain ⟨hc,hg⟩ := charge_int hf j b
  refine ⟨hi.add (hc.const_mul _),?_⟩
  simp only [budget,integral_add hi (hc.const_mul 16),integral_const_mul,hg,he,
    Real.norm_eq_abs,sq_abs,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,integral_zero]
  ring

private theorem event_budget (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ ψ : Test (Columns (n+2)), CondSimilar α ψ →
      ∀ a b : ℝ, a ≠ 0 → b ≠ 0 → a^2 ≤ b^2 →
      ∀ f : (Fin (n+2) → ℝ) → ℝ, ∀ A, Lip f A →
      let φ := (clrtLevel n hα).1
      ∀ᵐ p ∂joint (n+2) b,
        b^4 * (wGain ψ φ a f p + wGain ψ φ a f (flipLine p)) ≤
          Decay.discount a * K * (budget b f p + budget b f (flipLine p)) := by
  obtain ⟨K,hK,h⟩ := Decay.weighted_event n hα
  refine ⟨K,hK,?_⟩
  intro ψ hψ a b ha hb hab f A hf φ
  filter_upwards [joint_unit 0 b, joint_similar hψ (known_clrt_condSimilar n hα) b,
    along_ae hf 0 b] with p hu hs hd
  let u := p.1
  let v := mirror p.2 p.1
  let E := ∫ s in Ioc (0:ℝ) 1, gradient f (inside s p)^2
  have he : 0 ≤ E := integral_nonneg fun _ => sq_nonneg _
  have hv : colSq v = 1 := ((mirror_preserves p.2).2 p.1).1.trans hu
  have hL (hh : √(colSq (u-v)) ≤ 1/2) :
      |f u - f v| ≤ √(colSq (u-v)) * (4*√E + 0) := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs,add_zero,mul_pow,sq_sqrt (by unfold colSq; positivity),mul_pow,sq_sqrt he]
    have hh' : (f u - f v)^2 ≤ 16*colSq (u-v)*E := chord_bound hf hu hv hh hd
    linarith only [hh']
  apply (h ψ a b ha hb hab _ _ hu hs (f u) (f v) (4*√E) 0 hL).trans
  have hpos : 0 ≤ charge b f (flipLine p) :=
    mul_nonneg (exp_pos _).le (integral_nonneg fun _ => sq_nonneg _)
  rw [mul_assoc (Decay.discount a * K),mul_pow,sq_sqrt he]
  apply mul_le_mul_of_nonneg_left _ (mul_pos (Decay.positive _) hK).le
  have hq : charge b f p = exp (colSq (p.2-b • p.1)/4) * E := rfl
  simp only [budget,hq,wNorm,flipLine,mirror_noise,Pi.zero_apply]
  unfold u v
  unfold flipLine at hpos
  linarith only [hpos]

def paired (ψ φ : Test (Columns k)) (a b : ℝ) (u : Fin k → ℝ) :=
  (gain (columnsLaw (a • u) (b • u)) ψ φ +
    gain (columnsLaw (-a • u) (b • u)) ψ φ)/2

private theorem weighted_gain (hf : Lip f A) (hm : Measurable f) (j : Fin k)
    (ψ φ : Test (Columns k)) (a b : ℝ) :
    Integrable (wGain ψ φ a f) (joint k b) ∧
    (∫ p, wGain ψ φ a f p ∂joint k b) =
      2 * ∫ u, f u^2 * paired ψ φ a b u ∂directions k := by
  obtain ⟨D,hD⟩ := hf.bounded j
  have hi := wGain_integrable j ψ φ a b hm.norm (B:=D)
    (fun u hu => by rw [Real.norm_eq_abs]; exact hD u hu)
  have he : wGain ψ φ a (fun u => ‖f u‖) = wGain ψ φ a f := by ext p; simp [wGain]
  rw [he] at hi
  have hi' := hi.comp_measurable (move_meas _ _)
  simp only [Function.comp_def] at hi'
  refine ⟨hi,?_⟩
  rw [joint,integral_map (move_meas _ _).aemeasurable hi.aestronglyMeasurable,
    integral_prod _ hi',←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  simp only [wGain,move,integral_const_mul,paired,(pair_shift ψ φ u a b).2]
  ring

/-- `eq:fisher`, multiplied by B⁴ and divided by surface area. In the
pullback to the unit sphere the intrinsic gradient acquires a factor B.
Weights may have either sign. The constant is independent of the rule,
the Lipschitz constant, both means and the weight. -/
theorem fisher (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ C ψ, feasible C n hα ψ →
      ∀ a b : ℝ, a^2 ≤ b^2 → b ≠ 0 →
      ∀ f : (Fin (n+2) → ℝ) → ℝ, Measurable f → ∀ A, Lip f A →
      b^4 * (∫ u, f u^2 * paired ψ (clrtLevel n hα).1 a b u ∂directions (n+2)) ≤
        K * exp (-(a^2)/16384) * ((∫ u, f u^2 ∂directions (n+2)) + avgEnergy f) := by
  obtain ⟨D,hD,hp⟩ := event_budget n hα
  have hn := noise_pos (n+2)
  refine ⟨8*D*noiseMoment (n+2),by positivity,?_⟩
  intro C ψ hψ a b hab hb f hm A hf
  let φ := (clrtLevel n hα).1
  have hx : 0 ≤ ∫ u, f u^2 ∂directions (n+2) := integral_nonneg fun _ => sq_nonneg _
  have hy : 0 ≤ avgEnergy f := integral_nonneg fun _ => sq_nonneg _
  by_cases ha : a = 0
  · simp only [paired,ha,neg_zero,zero_smul,feasible_null hψ,add_zero,zero_div,mul_zero,
      integral_zero]
    positivity
  obtain ⟨hi,he⟩ := weighted_gain hf hm 0 ψ φ a b
  obtain ⟨hc,hg⟩ := budget_sum hf hm 0 b
  have hh := symm_bound hi hc (hp ψ (feasible_similar hψ) a b ha hb hab f A hf)
  rw [he,hg,Decay.discount] at hh
  unfold φ at hh
  linarith only [hh,show 0 ≤ D*exp (-(a^2)/16384)*noiseMoment (n+2)*
    (∫ u, f u^2 ∂directions (n+2)) by positivity]

end CLRT.Fisher.Energy
