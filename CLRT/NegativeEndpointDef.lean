module

public import CLRT.BoundaryCosineT

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology

namespace CLRT
open Scale (Quadrant G)

namespace Endpoint

abbrev Point (n : ℕ) := Quadrant × (Fin (n+2) → ℝ)

def law (n : ℕ) (P : ProbabilityMeasure Quadrant) : Measure (Point n) :=
  (P : Measure Quadrant).prod (directions (n+2))

instance (n : ℕ) (P : ProbabilityMeasure Quadrant) : IsProbabilityMeasure (law n P) := by
  unfold law
  infer_instance

def R (x : Quadrant) : ℝ := Real.sqrt ((x.1:ℝ)^2 + (x.2:ℝ)^2)

theorem R_nonneg (x : Quadrant) : 0 ≤ R x := Real.sqrt_nonneg _

theorem R_sq (x : Quadrant) : R x ^ 2 = (x.1:ℝ)^2 + (x.2:ℝ)^2 :=
  Real.sq_sqrt (by positivity)

theorem snd_le_R (x : Quadrant) : (x.2:ℝ) ≤ R x :=
  (sq_le_sq₀ x.2.coe_nonneg (R_nonneg x)).mp (by rw [R_sq]; exact le_add_of_nonneg_left (sq_nonneg _))

def integrand (n : ℕ) (z w : ℂ) (p : Point n) : ℂ :=
  (p.2 0 : ℂ)^2 * Complex.cos (z * ((p.1.2:ℝ):ℂ) * (p.2 0:ℂ)) *
    Complex.exp (w * (R p.1:ℂ) * (p.2 1:ℂ))

end Endpoint

/-- Appendix B.1, `lem:exact`. Complex extension of the spherical
transform in the square roots of the two arguments. -/
def Tcomplex (n : ℕ) (P : ProbabilityMeasure Quadrant) (z w : ℂ) : ℂ :=
  ∫ p, Endpoint.integrand n z w p ∂Endpoint.law n P

namespace Endpoint

theorem cos_bound (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp ‖z‖ := by
  rw [Complex.cos, norm_div, Complex.norm_ofNat]
  have h := (norm_add_le (Complex.exp (z*Complex.I)) (Complex.exp (-z*Complex.I))).trans
    (add_le_add (Complex.norm_exp_le_exp_norm _) (Complex.norm_exp_le_exp_norm _))
  rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, mul_one] at h
  linarith

theorem coord_ae (n : ℕ) (P : ProbabilityMeasure Quadrant) (j : Fin (n+2)) :
    ∀ᵐ p ∂law n P, |p.2 j| ≤ 1 := by
  have h : ∀ᵐ u ∂directions (n+2), |u j| ≤ 1 := by
    filter_upwards [directions_unit j] with u hu
    have hsq : (u j)^2 ≤ 1 := (Finset.single_le_sum (f := fun i => u i ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ j)).trans_eq hu
    nlinarith only [hsq, sq_abs (u j)]
  exact measurePreserving_snd.quasiMeasurePreserving.ae h

theorem coord_norm (w : ℂ) {y t : ℝ} (hy : 0 ≤ y) (ht : |t| ≤ 1) :
    ‖w * (y:ℂ) * (t:ℂ)‖ ≤ ‖w‖ * y := by
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hy, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (by positivity) ht

theorem integrand_bound (n : ℕ) (z w : ℂ) {p : Point n}
    (h₀ : |p.2 0| ≤ 1) (h₁ : |p.2 1| ≤ 1) :
    ‖integrand n z w p‖ ≤ Real.exp ((‖z‖ + ‖w‖) * R p.1) := by
  rw [integrand, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    add_mul, Real.exp_add]
  refine mul_le_mul ?_ ?_ (norm_nonneg _) (Real.exp_pos _).le
  · apply (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) h₀)).trans
    refine (cos_bound _).trans (Real.exp_le_exp.mpr ?_)
    exact (coord_norm z p.1.2.coe_nonneg h₀).trans
      (mul_le_mul_of_nonneg_left (snd_le_R p.1) (norm_nonneg _))
  · exact (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr
      (coord_norm w (R_nonneg _) h₁))

variable {P : ProbabilityMeasure Quadrant} {τ C : ℝ}

theorem G_integrable
    (hi : (∫⁻ x, ENNReal.ofReal (G τ x) ∂(P : Measure Quadrant)) ≤ ENNReal.ofReal C) :
    Integrable (G τ) (P : Measure Quadrant) := by
  have hc : Continuous (G τ) := by unfold G; fun_prop
  exact ⟨hc.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (ae_of_all _ fun _ => (Real.exp_pos _).le)).mpr (hi.trans_lt ENNReal.ofReal_lt_top)⟩

theorem exp_integrable (n : ℕ) (hτ : 0 < τ)
    (hi : (∫⁻ x, ENNReal.ofReal (G τ x) ∂(P : Measure Quadrant)) ≤ ENNReal.ofReal C)
    (d : ℝ) :
    Integrable (fun p => Real.exp (d * R p.1)) (law n P) := by
  apply (((G_integrable hi).comp_fst (directions (n+2))).const_mul
    (Real.exp (d^2 / (2*τ)))).mono' (by unfold R; fun_prop)
  refine ae_of_all _ fun p => ?_
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, G, ← Real.exp_add,
    Real.exp_le_exp, ← R_sq]
  field_simp
  nlinarith only [sq_nonneg (τ*R p.1 - d)]

theorem integrand_integrable (n : ℕ) (hτ : 0 < τ)
    (hi : (∫⁻ x, ENNReal.ofReal (G τ x) ∂(P : Measure Quadrant)) ≤ ENNReal.ofReal C)
    (z w : ℂ) : Integrable (integrand n z w) (law n P) := by
  apply (exp_integrable n hτ hi (‖z‖ + ‖w‖)).mono' (by unfold integrand R; fun_prop)
  filter_upwards [coord_ae n P 0, coord_ae n P 1] with p h₀ h₁
  exact integrand_bound n z w h₀ h₁

end Endpoint

/-- `lem:exact`. At real square roots, the product integral agrees
with the original spherical transform, including on both axes. -/
theorem Tcomplex_real (n : ℕ) {P : ProbabilityMeasure Quadrant} {τ C : ℝ}
    (hτ : 0 < τ)
    (hi : (∫⁻ x, ENNReal.ofReal (G τ x) ∂(P : Measure Quadrant)) ≤ ENNReal.ofReal C)
    (c X : ℝ) :
    Tcomplex n P (Real.sqrt c) (Real.sqrt X) = (Tzero n P c X : ℂ) := by
  have h := Endpoint.integrand_integrable n hτ hi (Real.sqrt c) (Real.sqrt X)
  unfold Tcomplex Endpoint.law
  rw [integral_prod _ h, Tzero, ← integral_complex_ofReal]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp only
  rw [← integral_complex_ofReal]
  simp only [Endpoint.integrand, Endpoint.R, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_cos, Complex.ofReal_exp, mul_comm]

end CLRT
