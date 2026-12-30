module

public import CLRT.AngularEndpointScalar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform control of the endpoint terms of the angular expansion in `lem:angular`. -/

@[expose] public section
noncomputable section
open Set Metric Finset

namespace CLRT.Kummer

/-- The upper endpoint terms in `iterD_finitePart`, including the
denominator from the hyperbolic cosine expansion. -/
def endpoint (s z : ℂ) (v : ℝ) (f : ℕ → ℂ → ℂ) (j : ℕ) :=
  (∑ i ∈ range j, z^i * (v:ℂ)^(s+i) * Complex.exp (-z*v) *
      iterD (s+i+1) (j-i-1) (f j) v) /
    ((ascPochhammer ℂ j).eval (1/2) * (j.factorial:ℂ))

variable {v R C L K : ℝ} {s : ℂ} {f : ℕ → ℂ → ℂ}

private theorem upper_power (hv : 0 < v) (hs : -1 < s.re) (hs' : s.re < 0) (i : ℕ) :
    ‖(v:ℂ)^(s+i)‖ ≤ (1+v⁻¹)*v^i := by
  rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hv.ne'),
    Complex.cpow_natCast, norm_mul, norm_pow, Complex.norm_of_nonneg hv.le,
    Complex.norm_cpow_eq_rpow_re_of_pos hv]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rcases le_total v 1 with h|h
  · refine (Real.rpow_le_rpow_of_exponent_ge hv h hs.le).trans ?_
    rw [Real.rpow_neg_one]
    exact le_add_of_nonneg_left zero_le_one
  · refine (Real.rpow_le_rpow_of_exponent_le h hs'.le).trans ?_
    rw [Real.rpow_zero]
    exact le_add_of_nonneg_right (by positivity)

private theorem upper_parameter (hs : ‖s+1/2‖ ≤ 1) {i j : ℕ} (hi : i < j) :
    ‖s+i+1‖ ≤ (j:ℝ)+2 := by
  rw [show s+i+1 = (s+1/2) + i + 1/2 by ring]
  refine (norm_add_le _ _).trans ?_
  have h := norm_add_le (s+1/2) (i:ℂ)
  rw [Complex.norm_natCast] at h
  rw [norm_div, norm_one, Complex.norm_ofNat]
  linarith [show (i:ℝ) ≤ j by exact_mod_cast hi.le]

private theorem endpoint_one (hv : 0 < v) (hC : 0 ≤ C) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hs : -1 < s.re) (hs' : s.re < 0) (z : ℂ) (j : ℕ)
    (hd : ∀ i < j, ‖iterD (s+i+1) (j-i-1) (f j) v‖ ≤
      C * L^j * K^j * (j-i-1).factorial) :
    ‖endpoint s z v f j‖ ≤ (C*(1+v⁻¹) * Real.exp (-z.re*v)) *
      (((1/2:ℝ)^j * Real.exp (4*(L*K))) * Real.exp (2*Real.sqrt (4*(L*K)*(v*‖z‖)))) := by
  let P := C*(1+v⁻¹) * Real.exp (-z.re*v)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (endpoint_scalar (mul_nonneg hv.le (norm_nonneg z)) (mul_nonneg hL hK) j)
    (show 0 ≤ P by unfold P; positivity))
  rw [endpoint, norm_div, mul_sum]
  refine (div_le_div_of_nonneg_right (norm_sum_le _ _) (norm_nonneg _)).trans ?_
  rw [Finset.sum_div]
  apply sum_le_sum
  intro i hi
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_exp, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.neg_re]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (upper_power hv hs hs' i) (by positivity))
    (Real.exp_pos _).le) (hd i (mem_range.mp hi)) (norm_nonneg _) (by positivity)).trans_eq ?_
  simp only [mul_pow]
  ring

/-- `lem:angular`. A geometric majorant controls each endpoint term.
The constants are independent of the parameter, frequency and analytic
functions, once the two radii and the growth bounds are fixed. -/
theorem endpoint_geometric (hv : 0 < v) (hR : v < R) (hC : 0 ≤ C) (hL : 0 ≤ L) :
    ∃ M : ℝ, 0 < M ∧ ∀ s z : ℂ, -1 < s.re → s.re < 0 → ‖s+1/2‖ ≤ 1 →
      ∀ f : ℕ → ℂ → ℂ, (∀ j, AnalyticOnNhd ℂ (f j) (closedBall 0 R)) →
      (∀ j, ∀ x ∈ closedBall (0:ℂ) R, ‖f j x‖ ≤ C*L^j) → ∀ j : ℕ,
      ‖endpoint s z v f j‖ ≤ (M/2 * Real.exp (-z.re*v + M*Real.sqrt ‖z‖)) * (1/2:ℝ)^j := by
  obtain ⟨K,hK,hd⟩ := iterD_bound hv hR
  have hK' := zero_le_one.trans hK
  let P := C*(1+v⁻¹)*Real.exp (4*(L*K))
  let Q := 2*Real.sqrt (4*(L*K)*v)
  let M := 1+2*P+Q
  have hP : 0 ≤ P := by unfold P; positivity
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have hM : 0 < M := by unfold M; positivity
  refine ⟨M,hM,?_⟩
  intro s z hs hs' hs'' f hf hb j
  have hi (i : ℕ) (hij : i < j) :
      ‖iterD (s+i+1) (j-i-1) (f j) v‖ ≤ C * L^j * K^j * (j-i-1).factorial :=
    hd j (j-i-1) (by omega) _ (upper_parameter hs'' hij) (f j) _ (by positivity)
      (hf j) (hb j) v (by rw [mem_closedBall, dist_zero_right, Complex.norm_of_nonneg hv.le])
  refine (endpoint_one hv hC hL hK' hs hs' z j hi).trans ?_
  calc
    _ = (P * Real.exp (-z.re*v + Q*Real.sqrt ‖z‖)) * (1/2:ℝ)^j := by
      rw [← mul_assoc (4*(L*K)) v, Real.sqrt_mul (show 0 ≤ 4*(L*K)*v by positivity),
        Real.exp_add]
      unfold P Q
      rw [← mul_assoc 2]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul (show P ≤ M/2 by unfold M; linarith) _ (Real.exp_pos _).le (by positivity)
      exact Real.exp_le_exp.mpr (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (show Q ≤ M by unfold M; linarith) (Real.sqrt_nonneg _)))

/-- `lem:angular`. The endpoint series converges absolutely. Its
exponential decay loses at most a square-root term in the exponent. -/
theorem endpoint_bound (hv : 0 < v) (hR : v < R) (hC : 0 ≤ C) (hL : 0 ≤ L) :
    ∃ M : ℝ, 0 < M ∧ ∀ s z : ℂ, -1 < s.re → s.re < 0 → ‖s+1/2‖ ≤ 1 →
      ∀ f : ℕ → ℂ → ℂ, (∀ j, AnalyticOnNhd ℂ (f j) (closedBall 0 R)) →
      (∀ j, ∀ x ∈ closedBall (0:ℂ) R, ‖f j x‖ ≤ C*L^j) →
      Summable (endpoint s z v f) ∧
        (∑' j, ‖endpoint s z v f j‖) ≤ M * Real.exp (-z.re*v + M*Real.sqrt ‖z‖) := by
  obtain ⟨M,hM,h⟩ := endpoint_geometric hv hR hC hL
  refine ⟨M,hM,?_⟩
  intro s z hs hs' hs'' f hf hb
  have hi := h s z hs hs' hs'' f hf hb
  have hg := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left (M/2 * Real.exp (-z.re*v + M*Real.sqrt ‖z‖))
  have hu := Summable.of_norm_bounded hg hi
  refine ⟨hu, (hu.norm.tsum_le_tsum hi hg).trans_eq ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)]
  ring

end CLRT.Kummer
