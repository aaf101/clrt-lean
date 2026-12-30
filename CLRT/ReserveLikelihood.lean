module

public import CLRT.ReserveLikelihoodTilt
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The unconditional effect of a transfer between conditional rejection regions. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace CLRT.Reserve
open Oracle Conditional

variable {n : ℕ} {a b α : ℝ} {u : Fin (n+2) → ℝ} {ψ φ : Test Data}
  {Δ : ℝ → ℝ × ℝ → ℝ}

private def signed (n : ℕ) (a b : ℝ) (p : Columns (n+2)) :=
  (directionalK 0 a b p + directionalK 0 (-a) b p)/2

private theorem signed_power (hu : colSq u = 1) (ψ : Test Data) (a b : ℝ) :
    meanPower ψ a b u = Real.exp (-((a^2+b^2)/2)) *
      ∫ p, (asTest ψ (n+2)).reject p * signed n a b p ∂columnsLaw 0 0 := by
  have hp := average_tilt 0 a b hu ψ
  have hn := average_tilt 0 (-a) b hu ψ
  rw [meanPower_neg,neg_sq] at hn
  simp only [signed, ← mul_div_assoc,mul_add,integral_div,integral_add
    ((asTest ψ _).mul_integrable (directionalK_integrable 0 a b))
    ((asTest ψ _).mul_integrable (directionalK_integrable 0 (-a) b))]
  linarith only [hp,hn]

private theorem signed_delta (hu : colSq u = 1) (ψ φ : Test Data) (a b : ℝ) :
    let g := fun p => ((asTest ψ (n+2)).reject p - (asTest φ _).reject p) * signed n a b p
    Integrable g (columnsLaw 0 0) ∧ meanPower ψ a b u - meanPower φ a b u =
      Real.exp (-((a^2+b^2)/2)) * ∫ p, g p ∂columnsLaw 0 0 := by
  have hi : Integrable (signed n a b) (columnsLaw 0 0) :=
    ((directionalK_integrable 0 a b).add (directionalK_integrable 0 (-a) b)).div_const 2
  have hp := (asTest ψ _).mul_integrable hi
  have hn := (asTest φ _).mul_integrable hi
  simp only [sub_mul,signed_power hu,integral_sub hp hn,mul_sub]
  exact ⟨hp.sub hn,trivial⟩

private theorem joint_measurable (hm : Measurable (Function.uncurry Δ)) (n : ℕ) (a b : ℝ) :
    Measurable (fun p : ℝ × ℝ × ℝ => Δ p.1 p.2 * K n a (b*p.1) p.2.1 p.2.2) := by
  have hg : Measurable (fun p : ℝ × ℝ × ℝ => (b*p.1,p.2)) :=
    (measurable_const.mul measurable_fst).prodMk measurable_snd
  have hh := hm.mul ((K_measurable n a).comp hg)
  simp only [Function.comp_def,Pi.mul_def,Function.uncurry] at hh
  exact hh

private theorem inner_formula
    (hm : Measurable (Function.uncurry Δ))
    (hΔ : ∀ S T : Fin (n+2) → ℝ, 0 < colSq T →
      (asTest ψ _).reject (S,T) - (asTest φ _).reject (S,T) =
        Δ (Real.sqrt (colSq T)) (colDot (lineUnit T) S ^ 2,perp (lineUnit T) S))
    (a b : ℝ) (T : Fin (n+2) → ℝ) (hT : 0 < colSq T) :
    (∫ S, ((asTest ψ _).reject (S,T) - (asTest φ _).reject (S,T)) *
      signed n a b (S,T) ∂gaussian 0) =
      ∫ p, Δ (Real.sqrt (colSq T)) p * K n a (b * Real.sqrt (colSq T)) p.1 p.2 ∂ydLaw n := by
  have hg : Measurable (fun p : ℝ × ℝ => (Real.sqrt (colSq T),p)) :=
    measurable_const.prodMk measurable_id
  have hh := (joint_measurable hm n a b).comp hg
  simp only [Function.comp_def] at hh
  simp_rw [fun S => hΔ S T hT, signed, fun S => signed_kernel a b S T hT]
  exact yd_integral T hT hh

/-- `sec:invariant`. Exact integration formula for the gain at any two
mean coefficients. The outer expectation uses the actual shifted law. -/
theorem meanPower_difference
    (hm : Measurable (Function.uncurry Δ))
    (hΔ : ∀ S T : Fin (n+2) → ℝ, 0 < colSq T →
      (asTest ψ _).reject (S,T) - (asTest φ _).reject (S,T) =
        Δ (Real.sqrt (colSq T)) (colDot (lineUnit T) S ^ 2,perp (lineUnit T) S))
    (a b : ℝ) (hu : colSq u = 1) :
    let g := fun T : Fin (n+2) → ℝ =>
      (∫ p, Δ (Real.sqrt (colSq T)) p * K n a (b * Real.sqrt (colSq T)) p.1 p.2 ∂ydLaw n) /
        sphereF (0:Fin (n+2)) ((b * Real.sqrt (colSq T))^2)
    Integrable g (gaussian (b • u)) ∧
      meanPower ψ a b u - meanPower φ a b u =
        Real.exp (-(a^2)/2) * ∫ T, g T ∂gaussian (b • u) := by
  obtain ⟨hi,he⟩ := signed_delta hu ψ φ a b
  let g := fun t => ∫ p, Δ t p * K n a (b*t) p.1 p.2 ∂ydLaw n
  have hg : Measurable g :=
    (joint_measurable hm n a b).stronglyMeasurable.integral_prod_right'.measurable
  have hf : (fun T => ∫ S, ((asTest ψ _).reject (S,T) - (asTest φ _).reject (S,T)) *
      signed n a b (S,T) ∂gaussian 0) =ᵐ[gaussian 0] fun T => g (Real.sqrt (colSq T)) :=
    (norm_positive_ae 0).mono fun T => inner_formula hm hΔ a b T
  obtain ⟨hi',he'⟩ := tilted_radius hu b hg (hi.integral_prod_right.congr hf)
  refine ⟨hi',?_⟩
  unfold columnsLaw at he
  rw [he,integral_prod_symm _ hi,integral_congr_ae hf,he',← mul_assoc,← Real.exp_add,
    show -(a^2)/2 + -(b^2)/2 = -((a^2+b^2)/2) by ring]

end CLRT.Reserve
