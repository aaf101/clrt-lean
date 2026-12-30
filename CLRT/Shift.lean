module

public import CLRT.Rotation

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set WithLp
namespace CLRT
open Conditional (gaussian gaussian_axis axialPower)

variable {k : ℕ}

theorem shifted_gaussian (m : Fin k → ℝ) :
    (gaussian 0).map (fun x => m + x) = gaussian m := by
  let f (i : Fin k) := fun x : ℝ => m i + x
  have h (i : Fin k) : AEMeasurable (f i) (gaussianReal 0 1) :=
    (measurable_const.add measurable_id).aemeasurable
  simpa [gaussian, f, gaussianReal_map_const_add, Pi.add_def] using
    (Measure.pi_map_pi (μ := fun _ => gaussianReal 0 1) (f := f) h)

theorem rotate_add (H : Vec k ≃ₗᵢ[ℝ] Vec k) (x y : Fin k → ℝ) :
    rotate H (x + y) = rotate H x + rotate H y := by
  unfold rotate
  rw [show (toLp 2 (x + y) : Vec k) = toLp 2 x + toLp 2 y from rfl, map_add]
  rfl

theorem rotate_shift (H : Vec k ≃ₗᵢ[ℝ] Vec k) (m : Fin k → ℝ) :
    (gaussian m).map (rotate H) = gaussian (rotate H m) := by
  have hm (v : Fin k → ℝ) : Measurable (fun x => v + x) := measurable_const.add measurable_id
  rw [← shifted_gaussian m, ← shifted_gaussian (rotate H m),
    Measure.map_map (rotate_measurable H) (hm m)]
  have he : rotate H ∘ (fun x => m + x) = (fun x => rotate H m + x) ∘ rotate H :=
    funext (rotate_add H m)
  rw [he, ← Measure.map_map (hm (rotate H m)) (rotate_measurable H),
    rotate_gaussian]

private theorem axial_identity {n : ℕ} (r : ℝ) (j : Fin (n+1))
    (f : (Fin (n+1) → ℝ) → ℝ) :
    (∫ x, f x ∂gaussian (Pi.single j r)) =
      Real.exp (-(colSq (Pi.single j r)) / 2) *
      ∫ x, f x * Real.exp (colDot (Pi.single j r) x) ∂gaussian 0 := by
  rw [gaussian_axis]
  simp [axialPower, Function.eval, colSq, colDot, Pi.single_apply, ite_pow, ite_mul]

/-- `eq:experiment`. The single-column Gaussian change of measure, including
all directions and the zero mean. -/
theorem column_tilt (m : Fin k → ℝ) {f : (Fin k → ℝ) → ℝ} (hf : Measurable f) :
    (∫ x, f x ∂gaussian m) = Real.exp (-(colSq m) / 2) *
      ∫ x, f x * Real.exp (colDot m x) ∂gaussian 0 := by
  cases k with
  | zero =>
    have he : m = 0 := Subsingleton.elim _ _
    simp [he, colSq, colDot]
  | succ n =>
    let j : Fin (n+1) := 0
    let r := Real.sqrt (colSq m)
    let v := (Pi.single j r : Fin (n+1) → ℝ)
    have hv : colSq v = colSq m := by
      have hn : 0 ≤ colSq m := Finset.sum_nonneg fun i _ => sq_nonneg (m i)
      simpa [v, r, colSq, Pi.single_apply, ite_pow] using Real.sq_sqrt hn
    obtain ⟨H, hH⟩ := rotate_exists v m hv
    have hm : Measurable (fun x => f x * Real.exp (colDot m x)) := by
      unfold colDot
      fun_prop
    have he := integral_map_of_stronglyMeasurable (μ := gaussian v)
      (rotate_measurable H) hf.stronglyMeasurable
    rw [rotate_shift, hH] at he
    have hz := integral_map_of_stronglyMeasurable (μ := gaussian 0)
      (rotate_measurable H) hm.stronglyMeasurable
    rw [rotate_gaussian] at hz
    rw [he, hz, ← hv, ← hH]
    simp only [rotate_dot]
    exact axial_identity r j (fun x => f (rotate H x))

theorem integrable_exp_dot (m : Fin k → ℝ) :
    Integrable (fun x => Real.exp (colDot m x)) (gaussian 0) := by
  have hi := Integrable.fintype_prod (μ := fun _ : Fin k => gaussianReal 0 1)
    (f := fun i x => Real.exp (m i * x)) (fun i => integrable_exp_mul_gaussianReal (m i))
  simpa only [gaussian, Pi.zero_apply, colDot, Real.exp_sum] using hi

def expPair (m n : Fin k → ℝ) (p : Columns k) :=
  Real.exp (colDot m p.1 + colDot n p.2)

theorem pair_integrable (m n : Fin k → ℝ) :
    Integrable (expPair m n) (columnsLaw 0 0) := by
  unfold expPair
  simpa only [columnsLaw, Real.exp_add] using
    (integrable_exp_dot m).mul_prod (integrable_exp_dot n)

theorem Test.mul_integrable {Ω : Type*} [MeasurableSpace Ω] (τ : Test Ω)
    {P : Measure Ω} {f : Ω → ℝ} (h : Integrable f P) :
    Integrable (fun x => τ.reject x * f x) P := by
  apply h.bdd_mul (c := 1) τ.measurable.aestronglyMeasurable
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (τ.bounds x).1]
    exact (τ.bounds x).2

/-- `sec:dual`. Actual Gaussian likelihood identity for a general bounded
randomized test of both columns, before averaging directions or signs. -/
theorem pair_tilt (m n : Fin k → ℝ) (ψ : Test (Columns k)) :
    (∫ p, ψ.reject p ∂columnsLaw m n) =
      Real.exp (-((colSq m + colSq n) / 2)) *
        ∫ p, ψ.reject p * expPair m n p ∂columnsLaw 0 0 := by
  have hm : Measurable (fun s => ∫ t, ψ.reject (s, t) ∂gaussian n) :=
    ψ.measurable.stronglyMeasurable.integral_prod_right'.measurable
  have hsplit : -((colSq m + colSq n) / 2) = -(colSq m) / 2 + -(colSq n) / 2 := by ring
  unfold columnsLaw
  rw [integral_prod _ (ψ.integrable ((gaussian m).prod (gaussian n))),
    column_tilt m hm,
    integral_prod _ (ψ.mul_integrable (pair_integrable m n)), hsplit, Real.exp_add,
    mul_assoc, ← integral_const_mul (Real.exp (-(colSq n) / 2))]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  have hsec : Measurable (fun t => ψ.reject (s,t)) :=
    ψ.measurable.comp (measurable_const.prodMk measurable_id)
  dsimp only
  rw [column_tilt n hsec, mul_assoc, ← integral_mul_const]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  simp only [expPair, Real.exp_add]
  ring

/-- `eq:experiment`. A change of both columns by the same isometry
preserves power after applying the same transformation to the means. -/
theorem power_rotation (ψ : Test Data) (H : Vec k ≃ₗᵢ[ℝ] Vec k) (m n : Fin k → ℝ) :
    (∫ p, (asTest ψ k).reject p ∂columnsLaw (rotate H m) (rotate H n)) =
      ∫ p, (asTest ψ k).reject p ∂columnsLaw m n := by
  let τ := asTest ψ k
  have he (u v : Fin k → ℝ) :
      (∫ p, τ.reject p ∂columnsLaw u v) =
        ∫ s, ∫ t, τ.reject (s,t) ∂gaussian v ∂gaussian u :=
    integral_prod _ (τ.integrable _)
  change (∫ p, τ.reject p ∂columnsLaw _ _) = ∫ p, τ.reject p ∂columnsLaw _ _
  rw [he, he, ← rotate_shift H m,
    integral_map (rotate_measurable H).aemeasurable
      τ.measurable.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable]
  apply integral_congr_ae
  refine ae_of_all _ fun s => ?_
  have hm : Measurable (fun t => τ.reject (rotate H s, t)) :=
    τ.measurable.comp (measurable_const.prodMk measurable_id)
  dsimp only
  rw [← rotate_shift H n, integral_map (rotate_measurable H).aemeasurable hm.aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ fun t => simultaneous_rotation ψ s t _ (rotate_dot H))

end CLRT
