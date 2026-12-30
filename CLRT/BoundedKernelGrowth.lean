module

public import CLRT.BoundedKernelDef
public import CLRT.SphereLimit

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology

namespace CLRT

private theorem real_square (w : ℝ) : ∃ z : ℂ, z ^ 2 = (w : ℂ) := by
  rcases le_total 0 w with h|h
  · exact ⟨Real.sqrt w, by rw [← Complex.ofReal_pow, Real.sq_sqrt h]⟩
  refine ⟨Complex.I * Real.sqrt (-w), ?_⟩
  rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (neg_nonneg.mpr h)]
  simp

/-- Growth estimate for the real extension used in Appendix B.2
following `eq:taylor-real`, valid also at negative arguments. -/
theorem sphereReal_bound {k : ℕ} (j : Fin k) (w : ℝ) :
    |sphereReal k w| ≤ Real.exp (Real.sqrt |w|) := by
  obtain ⟨z,hz⟩ := real_square w
  have hn : Real.sqrt |w| = ‖z‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hz, norm_pow, Real.sqrt_sq (norm_nonneg z)]
  rw [sphereReal, ← hz, SphereLimit.complexIntegral j, hn]
  apply (Complex.abs_re_le_norm _).trans
  refine (norm_integral_le_of_norm_le_const (C := Real.exp ‖z‖) ?_).trans_eq (by simp)
  filter_upwards [directions_unit j] with u hu
  have he : (u j) ^ 2 ≤ 1 := (Finset.single_le_sum (f := fun i => u i ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ j)).trans_eq hu
  apply (Complex.norm_exp_le_exp_norm _).trans
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.exp_le_exp]
  exact mul_le_of_le_one_right (norm_nonneg z) (by nlinarith [sq_abs (u j)])

private theorem arg_bound {a b x z q D : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hD : 0 ≤ D)
    (hx : |x| ≤ D^2) (hz : |z| ≤ D^2) (hq : |q| ≤ D^2) :
    Real.sqrt |a^2*x + b^2*q + 2*a*b*z| ≤ D*(a+b) := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  calc
    _ ≤ |a^2*x| + |b^2*q| + |2*a*b*z| :=
      (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ = a^2*|x| + b^2*|q| + 2*a*b*|z| := by
      rw [abs_mul, abs_mul, abs_mul (2*a*b), abs_of_nonneg (sq_nonneg a),
        abs_of_nonneg (sq_nonneg b), abs_of_nonneg (by positivity : 0 ≤ 2*a*b)]
    _ ≤ a^2*D^2 + b^2*D^2 + 2*a*b*D^2 :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hx (sq_nonneg a))
        (mul_le_mul_of_nonneg_left hq (sq_nonneg b)))
        (mul_le_mul_of_nonneg_left hz (by positivity))
    _ = _ := by ring

private theorem unit_interval {f : ℝ → ℝ} {M : ℝ}
    (h : ∀ s, 0 ≤ s → s ≤ 1 → |f s| ≤ M) :
    |∫ s in (0 : ℝ)..1, f s| ≤ M := by
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) ?_).trans_eq (by simp)
  intro s hs
  rw [uIoc_of_le zero_le_one] at hs
  rw [Real.norm_eq_abs]
  exact h s hs.1.le hs.2

private theorem weighted_piece {F : ℝ → ℝ}
    (h : ∀ w, |F w| ≤ Real.exp (Real.sqrt |w|)) {a b x z q D : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hD : 0 ≤ D)
    (hx : |x| ≤ D^2) (hz : |z| ≤ D^2) (hq : |q| ≤ D^2) :
    |∫ s : ℝ in 0..1, (1-s) * F (a^2*x + b^2*q + s*(2*a*b*z))| ≤
      Real.exp (D*(a+b)) := by
  apply unit_interval
  intro s h₀ h₁
  have hsz : |s * z| ≤ D^2 := by
    rw [abs_mul, abs_of_nonneg h₀]
    exact (mul_le_of_le_one_left (abs_nonneg z) h₁).trans hz
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr h₁), mul_left_comm s]
  exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ h₀)).trans
    ((h _).trans (Real.exp_le_exp.mpr (arg_bound ha hb hD hx hsz hq)))

private theorem taylor_bound {F₁ F₂ : ℝ → ℝ}
    (h₁ : ∀ w, |F₁ w| ≤ Real.exp (Real.sqrt |w|))
    (h₂ : ∀ w, |F₂ w| ≤ Real.exp (Real.sqrt |w|)) {a b x z q D : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hD : 0 ≤ D)
    (hx : |x| ≤ D^2) (hz : |z| ≤ D^2) (hq : |q| ≤ D^2) :
    |boundaryTaylor F₁ F₂ a b x z q| ≤ (|x| + 4*b^2*z^2)*Real.exp (D*(a+b)) := by
  have hi : |∫ s : ℝ in 0..1, F₁ (b^2*q + s*(a^2*x))| ≤ Real.exp (D*(a+b)) := by
    apply unit_interval
    intro s h₀ h₁s
    have hxs : |s*x| ≤ D^2 := by
      rw [abs_mul, abs_of_nonneg h₀]
      exact (mul_le_of_le_one_left (abs_nonneg x) h₁s).trans hx
    have he := arg_bound ha hb hD hxs (show |(0:ℝ)| ≤ D^2 by simp [sq_nonneg]) hq
    rw [mul_zero, add_zero, ← mul_left_comm s, add_comm] at he
    exact (h₁ _).trans (Real.exp_le_exp.mpr he)
  have hp := weighted_piece h₂ ha hb hD hx hz hq
  have hm := weighted_piece h₂ ha hb hD hx (show |-z| ≤ D^2 by rwa [abs_neg]) hq
  simp only [mul_neg (2*a*b) z] at hm
  unfold boundaryTaylor
  dsimp only
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul (2*b^2*z^2), abs_of_nonneg (show 0 ≤ 2*b^2*z^2 by positivity)]
  apply (add_le_add (mul_le_mul_of_nonneg_left hi (abs_nonneg x))
    (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hp hm))
      (by positivity : 0 ≤ 2*b^2*z^2))).trans
  exact le_of_eq (by ring)

namespace BoundedKernel

/-- The third slot of y is x, the squared length, in `eq:taylor-real`. -/
def raw (n : ℕ) (y : Data) (v : Scale.Quadrant) :=
  boundaryTaylor (fun w => sphereReal (n+2+2) w / (2 * (↑(n+2):ℝ)))
    (fun w => sphereReal (n+2+2+2) w / (2 * (↑(n+2+2):ℝ)) / (2 * (↑(n+2):ℝ)))
    v.1 v.2 y.2 y.1.2 y.1.1

def shape (p : Data) : Data := (p.1, p.2 + p.1.2^2/p.1.1)

theorem shape_cont {p : Data} (hq : 0 < p.1.1) : ContinuousAt shape p := by
  unfold shape
  have hn := hq.ne'
  fun_prop

private theorem cont (k : ℕ) : Continuous (sphereReal (k+2)) :=
  continuous_iff_continuousAt.mpr fun w =>
    (sphereReal_derivative (0 : Fin (k+2)) w).continuousAt

theorem raw_cont (n : ℕ) : Continuous (fun p : Data × Scale.Quadrant => raw n p.1 p.2) := by
  have h₁ := (cont (n+2)).div_const (2 * (↑(n+2):ℝ))
  have h₂ := ((cont (n+2+2)).div_const (2 * (↑(n+2+2):ℝ))).div_const (2 * (↑(n+2):ℝ))
  exact (continuous_boundaryTaylor h₁ h₂).comp
    (show Continuous (fun p : Data × Scale.Quadrant =>
      ((p.2.1:ℝ),(p.2.2:ℝ),p.1.2,p.1.1.2,p.1.1.1)) by fun_prop)

def size (y : Data) := 1 + |y.2| + |y.1.2| + |y.1.1|

/-- Compact observation sets give a common exponential growth bound in
Appendix B.2 after `eq:taylor-real`. -/
theorem raw_bound (n : ℕ) (y : Data) (v : Scale.Quadrant) :
    |raw n y v| ≤ (|y.2| + 4 * (v.2:ℝ)^2 * y.1.2^2) *
      Real.exp (size y * ((v.1:ℝ) + (v.2:ℝ))) := by
  have h : 1 ≤ size y := by
    unfold size
    linarith [abs_nonneg y.2, abs_nonneg y.1.2, abs_nonneg y.1.1]
  have hh : size y ≤ (size y)^2 := by nlinarith
  have h₀ : 1 ≤ 2 * (↑(n+2):ℝ) := by push_cast; linarith [(Nat.cast_nonneg (α := ℝ) n)]
  have h₁ : 1 ≤ 2 * (↑(n+2+2):ℝ) := by push_cast; linarith [(Nat.cast_nonneg (α := ℝ) n)]
  unfold raw
  apply taylor_bound _ _ v.1.coe_nonneg v.2.coe_nonneg (zero_le_one.trans h)
  · exact LE.le.trans (by unfold size; linarith [abs_nonneg y.1.1, abs_nonneg y.1.2]) hh
  · exact LE.le.trans (by unfold size; linarith [abs_nonneg y.2, abs_nonneg y.1.1]) hh
  · exact LE.le.trans (by unfold size; linarith [abs_nonneg y.2, abs_nonneg y.1.2]) hh
  · intro w
    rw [abs_div, abs_of_pos (zero_lt_one.trans_le h₀)]
    exact (div_le_self (abs_nonneg _) h₀).trans (sphereReal_bound (0 : Fin (n+2+2)) _)
  · intro w
    rw [abs_div, abs_div, abs_of_pos (zero_lt_one.trans_le h₀),
      abs_of_pos (zero_lt_one.trans_le h₁)]
    exact (div_le_self (by positivity) h₀).trans
      ((div_le_self (abs_nonneg _) h₁).trans (sphereReal_bound (0 : Fin (n+2+2+2)) _))

private theorem simplify_exp (n : ℕ) (y : Data) (v : Scale.Quadrant) :
    |raw n y v| ≤ (|y.2| + 4*y.1.2^2) *
      Real.exp ((size y + 2) * ((v.1:ℝ)+(v.2:ℝ))) := by
  have hv : (v.2:ℝ) ≤ Real.exp ((v.1:ℝ)+(v.2:ℝ)) := by
    linarith [Real.add_one_le_exp ((v.1:ℝ)+(v.2:ℝ)), v.1.coe_nonneg]
  have hb : (v.2:ℝ)^2 ≤ Real.exp (2*((v.1:ℝ)+(v.2:ℝ))) := by
    rw [two_mul, Real.exp_add, ← sq]
    exact pow_le_pow_left₀ v.2.coe_nonneg hv _
  have h₁ : 1 ≤ Real.exp (2*((v.1:ℝ)+(v.2:ℝ))) :=
    Real.one_le_exp_iff.mpr (by positivity)
  apply (raw_bound n y v).trans
  rw [add_mul (size y), Real.exp_add, mul_comm (Real.exp (size y * _)), ← mul_assoc,
    add_mul |y.2| (4*y.1.2^2), show 4 * (v.2:ℝ)^2 * y.1.2^2 = 4 * y.1.2^2 * (v.2:ℝ)^2 by ring]
  exact mul_le_mul_of_nonneg_right (add_le_add (le_mul_of_one_le_right (abs_nonneg _) h₁)
    (mul_le_mul_of_nonneg_left hb (show 0 ≤ 4 * y.1.2^2 by positivity))) (Real.exp_pos _).le

private theorem complete_square {τ : ℝ} (hτ : 0 < τ) (d a b : ℝ) :
    2 * (d * (a+b)) ≤ 4*d^2/τ + τ * (a^2+b^2)/2 := by
  field_simp
  nlinarith only [sq_nonneg (τ*a - 2*d), sq_nonneg (τ*b - 2*d)]

def majorant (τ : ℝ) (y : Data) :=
  (|y.2| + 4*y.1.2^2)^2 * Real.exp (4*(size y + 2)^2/τ)

theorem majorant_nonneg (τ : ℝ) (y : Data) : 0 ≤ majorant τ y := by
  unfold majorant
  positivity

theorem majorant_cont (τ : ℝ) : Continuous (majorant τ) := by
  unfold majorant size
  fun_prop

/-- A single Gaussian weight dominates the square of every extended
kernel locally in observation space for the convergence in `sec:escape`. -/
theorem raw_sq (n : ℕ) {τ : ℝ} (hτ : 0 < τ) (y : Data) (v : Scale.Quadrant) :
    raw n y v ^ 2 ≤ majorant τ y * Scale.G τ v := by
  have hs := pow_le_pow_left₀ (abs_nonneg _) (simplify_exp n y v) 2
  rw [sq_abs, mul_pow, sq (Real.exp _), ← Real.exp_add, ← two_mul] at hs
  apply hs.trans
  rw [majorant, Scale.G, mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (complete_square hτ _ _ _)) (sq_nonneg _)

end BoundedKernel
end CLRT
