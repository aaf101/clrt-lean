module

public import CLRT.KummerSeriesDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# Coefficients of the angular kernel

The rising factorial identity in `lem:angular` holds even at exceptional
parameters where either side vanishes. Binomial majorants allow a
uniform geometric margin after rescaling.
-/

@[expose] public section
noncomputable section
open Set
namespace CLRT.Kummer

/-- `lem:angular`. The generalized binomial factor with n = m + j. -/
def binom (s : ℂ) (m j : ℕ) : ℂ :=
  (ascPochhammer ℂ j).eval (s + m + 1/2) / (j.factorial : ℂ)

private theorem rise_add (x : ℂ) (i j : ℕ) :
    (ascPochhammer ℂ i).eval x * (ascPochhammer ℂ j).eval (x + i) =
      (ascPochhammer ℂ (i+j)).eval x := by
  rw [← ascPochhammer_mul, Polynomial.eval_mul, Polynomial.eval_comp]
  simp

private theorem reflected (x : ℂ) (i : ℕ) :
    (ascPochhammer ℂ i).eval (1-x) = (-1)^i * (ascPochhammer ℂ i).eval (x-i) := by
  rw [show 1-x = -(x-1) by ring, ascPochhammer_eval_neg_eq_descPochhammer,
    descPochhammer_eval_eq_ascPochhammer, show x-1-i+1 = x-i by ring]

/-- `lem:angular`. Algebraic identity after Kummer transformation
and extraction of order j in the normalized argument. -/
theorem pochhammer_identity (p : ℂ) (i j : ℕ) :
    (ascPochhammer ℂ i).eval (1/2-p-j) * (ascPochhammer ℂ j).eval (p+1/2-i) =
      (ascPochhammer ℂ j).eval (p+1/2) * (ascPochhammer ℂ i).eval (1/2-p) := by
  rw [show 1/2-p-j = 1-(p+1/2+j) by ring, show 1/2-p = 1-(p+1/2) by ring,
    reflected, reflected, show p+1/2+j-i = p+1/2-i+j by ring]
  have he := rise_add (p+1/2-i) i j
  rw [sub_add_cancel, add_comm i j, ← rise_add] at he
  rw [mul_assoc, mul_comm _ ((ascPochhammer ℂ j).eval (p+1/2-i)), ← he]
  ring

private theorem base_choose (m j : ℕ) :
    ‖(ascPochhammer ℂ j).eval ((m:ℂ)+1)‖ / (j.factorial:ℝ) = (m+j).choose j := by
  have he := Nat.cast_choose_eq_descPochhammer_div ℂ (m+j) j
  rw [descPochhammer_eval_eq_ascPochhammer, Nat.cast_add, add_sub_cancel_right] at he
  simpa only [norm_div,Complex.norm_natCast] using (congrArg norm he.symm)

private theorem binom_compare (s : ℂ) {T : ℝ} (hT : 1 ≤ T) (n m j : ℕ)
    (hlo : ∀ i : ℕ, ‖s + m + 1/2 + i‖ ≤ T * ‖(m:ℂ)+1+i‖)
    (hhi : ∀ i ≥ n, ‖s + m + 1/2 + (i:ℕ)‖ ≤ ‖(m:ℂ)+1+i‖) :
    ‖binom s m j‖ ≤ T^n * ↑((m+j).choose j) := by
  have h : ‖(ascPochhammer ℂ j).eval (s + m + 1/2)‖ ≤
      T^(min j n) * ‖(ascPochhammer ℂ j).eval ((m:ℂ)+1)‖ := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, norm_mul, norm_mul]
      rcases lt_or_ge j n with hj|hj
      · rw [min_eq_left hj.le] at ih
        rw [min_eq_left hj]
        refine (mul_le_mul ih (hlo j) (norm_nonneg _) (by positivity)).trans_eq ?_
        rw [pow_succ]
        ring
      · rw [min_eq_right hj] at ih
        rw [min_eq_right (hj.trans (Nat.le_succ _)),← mul_assoc]
        exact mul_le_mul ih (hhi j hj) (norm_nonneg _) (by positivity)
  rw [binom, norm_div, Complex.norm_natCast, ← base_choose, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hT (min_le_right _ _))
      (norm_nonneg _))) (by positivity)

private theorem norm_index (m i : ℕ) : ‖(m:ℂ)+1+i‖ = (m:ℝ)+1+i := by
  simpa using Complex.norm_of_nonneg (show 0 ≤ (m:ℝ)+1+i by positivity)

private theorem factor_triangle (s : ℂ) (m i : ℕ) :
    ‖s+m+1/2+i‖ ≤ ‖s+1/2‖ + (m:ℝ) + i := by
  rw [show s+m+1/2+i = s+1/2+m+i by ring]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
  · rw [Complex.norm_natCast]
  · rw [Complex.norm_natCast]

/-- `lem:angular`. On a disk containing the real parameter range,
the majorant has constant one. -/
theorem binom_unit {s : ℂ} (hs : ‖s+1/2‖ ≤ 1) (m j : ℕ) :
    ‖binom s m j‖ ≤ ↑((m+j).choose j) := by
  have h (i : ℕ) : ‖s+m+1/2+i‖ ≤ ‖(m:ℂ)+1+i‖ := by
    rw [norm_index]
    linarith only [factor_triangle s m i,hs]
  simpa only [pow_zero,one_mul] using binom_compare s le_rfl 0 m j
    (fun i => by simpa only [one_mul] using h i) (fun i _ => h i)

private theorem factor_tail {s : ℂ} {m i : ℕ} (hs : s.re ≤ 0)
    (hi : ‖s+1/2‖^2 ≤ (i:ℝ)) :
    ‖s+m+1/2+i‖ ≤ ‖(m:ℂ)+1+i‖ := by
  rw [norm_index, ← sq_le_sq₀ (norm_nonneg _) (by positivity)]
  rw [show s+m+1/2+i = s+1/2+m+i by ring]
  have hs' : (s+1/2).re ≤ 1/2 := by simpa using hs
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_im, Complex.add_re,
    Complex.natCast_re, Complex.natCast_im, add_zero] at hi ⊢
  simp only [Complex.add_re] at hs'
  linarith only [hi, mul_le_mul_of_nonneg_right hs' (show 0 ≤ (m:ℝ)+i by positivity),
    Nat.cast_nonneg (α := ℝ) m]

/-- `lem:angular`. On any bounded subset of the stated vertical strip
only finitely many factors require a bound larger than one. -/
theorem binom_bound (S : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {s : ℂ}, s.re ∈ Icc (-1:ℝ) 0 → ‖s‖ ≤ S →
      ∀ m j : ℕ, ‖binom s m j‖ ≤ C * ↑((m+j).choose j) := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((|S|+1)^2)
  refine ⟨(|S|+1)^n,by positivity,?_⟩
  intro s hs hS m j
  have hb : ‖s+1/2‖ ≤ |S|+1 := by
    refine (norm_add_le _ _).trans (add_le_add (hS.trans (le_abs_self _)) ?_)
    rw [norm_div, norm_one, Complex.norm_ofNat]
    norm_num
  apply binom_compare s (le_add_of_nonneg_left (abs_nonneg _))
  · intro i
    rw [norm_index]
    linarith only [factor_triangle s m i, hb,
      mul_nonneg (abs_nonneg S) (show 0 ≤ (m:ℝ)+i by positivity)]
  · intro i hi
    exact factor_tail hs.2 ((pow_le_pow_left₀ (norm_nonneg _) hb 2).trans
      (hn.le.trans (Nat.cast_le.mpr hi)))

end CLRT.Kummer
