module
public import CLRT.KummerMellinConstant
import all CLRT.KummerSigns
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! The integrated series in the real Mellin integral of `sec:logproof`. -/
@[expose] public section
noncomputable section
open Set Filter Topology Real MeasureTheory
namespace CLRT.Kummer.Mellin
variable {s x : ℝ}

private theorem recurrence (hs : s ∈ Ioo (-1:ℝ) 0) (x : ℝ) (j : ℕ) :
    Gamma (s+j) * ((4*x)^j / ((2*j).factorial:ℝ)) =
      Gamma s * ((coeff s j).re * x^j) := by
  induction j with
  | zero => simp [coeff_zero]
  | succ j ih =>
    have hn : s + j ≠ 0 := by
      cases j with
      | zero => simpa using hs.2.ne
      | succ j => push_cast; linarith [hs.1,Nat.cast_nonneg (α := ℝ) j]
    rw [real_rec, Nat.cast_succ, ← add_assoc, Gamma_add_one hn,
      show 2*(j+1)=2*j+1+1 by omega, Nat.factorial_succ, Nat.factorial_succ, pow_succ,
      pow_succ]
    push_cast
    calc
      _ = (Gamma (s+j) * ((4*x)^j / ((2*j).factorial:ℝ))) *
          ((s+j)*x/((j+1)*(j+1/2:ℝ))) := by
        field_simp
        ring
      _ = _ := by rw [ih]; ring

private def term (s x : ℝ) (j : ℕ) (t : ℝ) :=
  exp (-t)*t^(s+(j:ℝ)-1)*((4*x)^j / ((2*j).factorial:ℝ))

private theorem term_sum {t : ℝ} (ht : 0 < t) (hx : 0 < x) :
    HasSum (fun j => term s x (j+1) t)
      (exp (-t)*t^(s-1) * (cosh (2 * √(x*t)) - 1)) := by
  have h := (hasSum_nat_add_iff' 1).mpr (Real.hasSum_cosh (2 * √(x*t)))
  simp only [Finset.sum_range_one, mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h
  refine (h.mul_left (exp (-t)*t^(s-1))).congr_fun ?_
  intro j
  unfold term
  rw [pow_mul,mul_pow _ _ 2,Real.sq_sqrt (mul_pos hx ht).le,
    show (2:ℝ)^2*(x*t)=4*x*t by ring, mul_pow (4*x) t, show s+((j+1:ℕ):ℝ)-1 =
      s-1+((j+1:ℕ):ℝ) by ring, Real.rpow_add ht, Real.rpow_natCast]
  ring


private theorem integrated_terms (hs : s ∈ Ioo (-1:ℝ) 0) (hx : 0 < x) :
    IntegrableOn (fun t => exp (-t)*t^(s-1) * (cosh (2 * √(x*t)) - 1)) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), exp (-t)*t^(s-1) * (cosh (2 * √(x*t)) - 1)) =
      Gamma s * ((M s x).re - 1) := by
  have hp (j : ℕ) : 0 < s + ((j+1:ℕ):ℝ) := by
    push_cast
    linarith [hs.1,Nat.cast_nonneg (α := ℝ) j]
  have hi (j : ℕ) : Integrable (term s x (j+1)) (volume.restrict (Ioi 0)) :=
    (GammaIntegral_convergent (hp j)).mul_const _
  have hb (j : ℕ) : (∫ t in Ioi (0:ℝ), term s x (j+1) t) =
      Gamma (s+(↑(j+1:ℕ))) * ((4*x)^(j+1) / ((2*(j+1)).factorial:ℝ)) := by
    unfold term
    rw [integral_mul_const, ← Gamma_eq_integral (hp j)]
  have hd (j : ℕ) : 0 < ∫ t in Ioi (0:ℝ), term s x (j+1) t := by
    rw [hb]
    have := Gamma_pos_of_pos (hp j)
    positivity
  have h := (hasSum_nat_add_iff' 1).mpr (real_series s x)
  simp only [Finset.sum_range_one,coeff_zero,Complex.one_re,pow_zero,mul_one] at h
  have he : HasSum (fun j => ∫ t in Ioi (0:ℝ), term s x (j+1) t)
      (Gamma s * ((M s x).re - 1)) := by
    refine (h.mul_left (Gamma s)).congr_fun fun j => ?_
    rw [hb,recurrence hs]
  have hs' := hasSum_integral_of_summable_integral_norm hi (he.summable.congr (by
    intro j
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have : 0<t := ht
    exact (Real.norm_of_nonneg (show 0 ≤ term s x (j+1) t by unfold term; positivity)).symm))
  have hpos : 0 < Gamma s * ((M s x).re - 1) := by
    rw [← he.tsum_eq]
    exact lt_of_lt_of_le (hd 0) (he.summable.le_tsum 0 fun j _ => (hd j).le)
  have heq : (∫ t in Ioi (0:ℝ), exp (-t)*t^(s-1) * (cosh (2 * √(x*t)) - 1)) =
      Gamma s * ((M s x).re - 1) := by
    rw [he.unique hs']
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (term_sum ht hx).tsum_eq.symm
  refine ⟨?_,heq⟩
  unfold IntegrableOn
  by_contra hni
  exact hpos.ne' (heq.symm.trans (integral_undef hni))


/-- Real kernel before multiplication by the Mellin weight. -/
def shape (x t : ℝ) := exp (-t) * cosh (2 * √(x*t)) - 1

/-- Real Mellin identity in the strip between the first two poles, with absolute convergence. -/
theorem integral (hs : s ∈ Ioo (-1:ℝ) 0) (hx : 0 < x) :
    IntegrableOn (fun t => shape x t * t^(s-1)) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), shape x t * t^(s-1)) = Gamma s * (M s x).re := by
  obtain ⟨ha,ha'⟩ := constant hs
  obtain ⟨hb,hb'⟩ := integrated_terms hs hx
  rw [show (fun t => shape x t * t^(s-1)) =
      (fun t => (exp (-t)-1)*t^(s-1) + exp (-t)*t^(s-1) * (cosh (2 * √(x*t)) - 1))
      by ext; unfold shape; ring]
  refine ⟨ha.add hb, ?_⟩
  rw [integral_add ha hb,ha',hb']
  ring

end CLRT.Kummer.Mellin
