module

public import CLRT.BoxKernelDef
public import CLRT.ComparisonGrowth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A uniform complex bound on the mixture

For the real two-box estimates of Appendix C, the subtracted term in the
mixture cancels the constant term of a Taylor expansion about the null
argument. Averaging the two signs cancels the linear cross term. Both
cancellations precede division by a², so the bound is uniform in a > 0.
-/

@[expose] public section
noncomputable section
open Filter Topology

namespace CLRT.Scale

variable {k : ℕ} {A ε : ℝ} {X Q W : ℂ}

private def boxStep (x : Alt) (X W : ℂ) : ℂ := x.a * X + 2 * x.b * W

private theorem box_decompose (k : ℕ) (x : Alt) (X Q W : ℂ) :
    let y := (x.b:ℂ)^2 * Q
    boxKernel k x X Q W =
      sphereEntire (k+2) y / ((2:ℂ)*k) * X +
      (residual k y x.a (boxStep x X W) + residual k y x.a (boxStep x X (-W))) / 2 := by
  intro y
  have h₁ : (x.a:ℂ)^2 * X + y + 2 * x.a * x.b * W = y + x.a * boxStep x X W := by
    unfold boxStep
    ring
  have h₂ : (x.a:ℂ)^2 * X + y - 2 * x.a * x.b * W = y + x.a * boxStep x X (-W) := by
    unfold boxStep
    ring
  have ha : (x.a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr x.ha.ne'
  simp only [boxKernel]
  rw [h₁,h₂]
  unfold residual boxStep y
  field_simp
  ring


private theorem box_bound (i : Fin k) (x : Alt) {M D : ℝ}
    (hM : 0 ≤ M) (hy : ‖(x.b:ℂ)^2 * Q‖ ≤ M^2)
    (hs : ∀ z : ℂ, ‖z‖ = ‖W‖ →
      ‖(x.b:ℂ)^2 * Q + x.a * boxStep x X z‖ ≤ M^2 ∧ ‖boxStep x X z‖ ≤ D) :
    ‖boxKernel k x X Q W‖ ≤ (‖X‖ + D^2) * Real.exp M := by
  have hr (z : ℂ) (hz : ‖z‖ = ‖W‖) :
      ‖residual k ((x.b:ℂ)^2 * Q) x.a (boxStep x X z)‖ ≤ Real.exp M * D^2 :=
    (residual_norm i hM x.ha hy (hs z hz).1).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hs z hz).2 _) (Real.exp_pos _).le)
  have hf := (div_outer i _).trans (entire_upper (0 : Fin (k+2)) hM hy)
  have he := (norm_add_le _ _).trans (add_le_add (hr W rfl) (hr (-W) (norm_neg W)))
  rw [box_decompose]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_div _ (2:ℂ), Complex.norm_ofNat]
  linarith only [he, mul_le_mul_of_nonneg_right hf (norm_nonneg X)]


private theorem box_arguments (x : Alt) (hε : 0 < ε) (hX : ‖X‖ ≤ (1+ε)*A^2)
    (hQ : ‖Q‖ ≤ (1+ε)*A^2) (hW : ‖W‖ ≤ ε*A^2) :
    ‖(x.b:ℂ)^2 * Q‖ ≤ ((1+ε)*A*radius x)^2 ∧
    ‖(x.b:ℂ)^2 * Q + x.a * boxStep x X W‖ ≤ ((1+ε)*A*radius x)^2 := by
  have hy : ‖(x.b:ℂ)^2 * Q‖ ≤ x.b^2 * ((1+ε)*A^2) := by
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    exact mul_le_mul_of_nonneg_left hQ (sq_nonneg _)
  have hd : ‖boxStep x X W‖ ≤ x.a * ((1+ε)*A^2) + 2*x.b * (ε*A^2) := by
    unfold boxStep
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg x.ha.le, Real.norm_of_nonneg x.hb]
    exact add_le_add (mul_le_mul_of_nonneg_left hX x.ha.le)
      (mul_le_mul_of_nonneg_left hW (mul_nonneg zero_le_two x.hb))
  have hh : x.b^2 * ((1+ε)*A^2) + x.a * (x.a * ((1+ε)*A^2) + 2*x.b * (ε*A^2)) ≤
      ((1+ε)*A*radius x)^2 := by
    rw [mul_pow _ (radius x), show radius x ^ 2 = x.a^2+x.b^2 from Real.sq_sqrt (by positivity)]
    linarith only [mul_nonneg (mul_nonneg hε.le (sq_nonneg A)) (sq_nonneg (x.a-x.b)),
      sq_nonneg (ε*A*x.a),sq_nonneg (ε*A*x.b)]
  constructor
  · have ha := x.ha
    have hb := x.hb
    exact hy.trans ((le_add_of_nonneg_right (by positivity)).trans hh)
  · refine (norm_add_le _ _).trans ((add_le_add hy ?_).trans hh)
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg x.ha.le]
    exact mul_le_mul_of_nonneg_left hd x.ha.le


private theorem box_polynomial (x : Alt) (hA : 18 ≤ A) (hl : ε ≤ 1)
    (hX : ‖X‖ ≤ (1+ε)*A^2) (hW : ‖W‖ ≤ ε*A^2) :
    let P := 1+A+radius x
    ‖boxStep x X W‖ ≤ 4*P^3 ∧ ‖X‖ + (4*P^3)^2 ≤ P^9 := by
  intro P
  have hR := radius_pos x
  have hP : 18 ≤ P := by unfold P; linarith
  have h₀ : 0 ≤ A := by linarith
  have h₁ : A ≤ P := by unfold P; linarith
  have h₂ : 1 ≤ P := by linarith
  have hv : radius x ≤ P := by unfold P; linarith
  have hr : radius x^2 = x.a^2+x.b^2 := Real.sq_sqrt (by positivity)
  have ha := ((sq_le_sq₀ x.ha.le hR.le).mp
    (by rw [hr]; exact le_add_of_nonneg_right (sq_nonneg _))).trans hv
  have hb := ((sq_le_sq₀ x.hb hR.le).mp
    (by rw [hr]; exact le_add_of_nonneg_left (sq_nonneg _))).trans hv
  have hx : ‖X‖ ≤ 2*P^2 := hX.trans (mul_le_mul (by linarith)
    (pow_le_pow_left₀ h₀ h₁ _) (sq_nonneg _) zero_le_two)
  have hw : ‖W‖ ≤ P^2 := hW.trans ((mul_le_of_le_one_left (sq_nonneg _) hl).trans
    (pow_le_pow_left₀ h₀ h₁ _))
  constructor
  · unfold boxStep
    apply (norm_add_le _ _).trans
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg x.ha.le, Real.norm_of_nonneg x.hb]
    have h₃ : x.a * ‖X‖ ≤ P * (2*P^2) := by gcongr
    have h₄ : 2 * x.b * ‖W‖ ≤ 2 * P * P^2 := by gcongr
    linarith only [h₃,h₄]
  · linarith only [hx,pow_le_pow_right₀ h₂ (by decide : 2 ≤ 6),
      mul_le_mul_of_nonneg_right hP (show 0 ≤ P^6 by positivity),
      pow_le_pow_right₀ h₂ (by decide : 7 ≤ 9)]


private theorem box_envelope (i : Fin k) (x : Alt) (hA : 18 ≤ A) (hε : 0 < ε) (hl : ε ≤ 1)
    (hX : ‖X‖ ≤ (1+ε)*A^2) (hQ : ‖Q‖ ≤ (1+ε)*A^2) (hW : ‖W‖ ≤ ε*A^2) :
    ‖boxKernel k x X Q W‖ ≤ envelope 9 0 ε A (radius x) := by
  have hR := radius_pos x
  have h₀ : 0 ≤ A := by linarith
  have hy := (box_arguments x hε hX hQ hW).1
  have hp := (box_polynomial x hA hl hX hW).2
  refine (box_bound i x (by positivity) hy (D := 4 * (1+A+radius x)^3) ?_).trans ?_
  · intro z hz
    have hw := hz.trans_le hW
    exact ⟨(box_arguments x hε hX hQ hw).2, (box_polynomial x hA hl hX hw).1⟩
  · rw [envelope,zero_mul,zero_div,add_zero,
      show (9:ℝ) = ((9:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le


/-- Appendix C, `eq:tiny`. Uniform complex bound for the actual mixture,
including points arbitrarily close to the null in the support of the prior.
The radius is common to all finite priors satisfying `eq:scale`. -/
theorem mixComplex_growth (n : ℕ) {η τ : ℝ} (hη : 0 < η) (hτ : 0 < τ) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ A : ℝ in atTop, ∀ μ : FinitePrior Alt,
      Z τ μ * Real.exp (A^2/(2*τ)) / A^((n+2)+4) ≤ N (0 : Fin (n+2)) A μ →
      ∀ X Q Z : ℂ, ‖X‖ ≤ (1+b)*A^2 → ‖Q‖ ≤ (1+b)*A^2 → ‖Z‖ ≤ b*A^2 →
        ‖mixComplex n μ X Q Z‖ ≤ N (0 : Fin (n+2)) A μ * Real.exp ((η/8)*A^2) := by
  let ε := min 1 (η*τ/24)
  have hε : 0 < ε := by unfold ε; positivity
  have hl : ε ≤ 1 := min_le_left _ _
  have hu : ε ≤ η*τ/24 := min_le_right _ _
  refine ⟨ε,hε,?_⟩
  filter_upwards [absorb_prefactor (n+2) hη τ,eventually_ge_atTop (18:ℝ)] with A hp hA
  intro μ hN X Q W hX hQ hW
  have h₁ : 1 ≤ A := by linarith
  have hn := N_pos (0 : Fin (n+2)) (zero_lt_one.trans_le h₁) μ
  have he := envelope_total (0 : Fin (n+2)) hτ h₁ (show (0:ℝ) ≤ 9 by norm_num)
    le_rfl hl μ hN Finset.univ
  rw [mul_comm, ← div_le_iff₀ hn]
  refine le_trans ?_ (he.trans ?_)
  · apply div_le_div_of_nonneg_right _ hn.le
    unfold mixComplex
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro x _
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (μ.nonneg x)]
    exact mul_le_mul_of_nonneg_left (box_envelope 0 x hA hε hl hX hQ hW) (μ.nonneg x)
  · rw [mul_right_comm _ (Real.exp _)]
    refine (mul_le_mul hp (Real.exp_le_exp.mpr (coefficient_bound hτ hε hl hu A))
      (Real.exp_pos _).le (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    ring

end CLRT.Scale
