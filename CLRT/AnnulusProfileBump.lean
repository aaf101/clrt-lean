module

public import CLRT.AnnulusHullBumpDefs
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Flat endpoint bounds on the bump in `sec:rapid`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff
namespace CLRT.Annulus
open Real

variable {C x y a b B : ℝ} {ν J : ℕ} {U : ℝ → ℝ}

private def D (x : ℝ) := (x-1)*(2-x)

private theorem D_pos (hx : x ∈ Ioo (1:ℝ) 2) : 0 < D x :=
  mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)

private theorem D_smooth : ContDiff ℝ ∞ D := by unfold D; fun_prop

theorem bump_formula (hx : x ∈ Ioo (1:ℝ) 2) :
    bump x = exp (-((x-1)*(2-x))⁻¹) := by
  have ha := sub_pos.mpr hx.1
  have hb := sub_pos.mpr hx.2
  rw [bump,expNegInvGlue,expNegInvGlue,ite_eq_right ha.not_ge,ite_eq_right hb.not_ge,← exp_add]
  congr 1
  field_simp
  ring

private theorem bump_deriv (hx : x ∈ Ioo (1:ℝ) 2) :
    deriv bump x * D x ^ 2 = bump x * deriv D x := by
  have h := D_pos hx
  have he : bump =ᶠ[𝓝 x] fun y => exp (-(D y)⁻¹) :=
    (isOpen_Ioo.eventually_mem hx).mono fun y hy => bump_formula hy
  have hd := (contDiff_infty_iff_deriv.mp D_smooth).1 x
  have ht := ((hd.hasDerivAt.inv h.ne').neg.exp).deriv
  simp only [Pi.neg_apply,Pi.inv_apply] at ht
  rw [he.deriv_eq,ht,he.eq_of_nhds]
  field_simp


private theorem smooth_iter (n : ℕ) : ContDiff ℝ ∞ (iteratedDeriv n bump) := by
  induction n with
  | zero => simpa using bump_smooth
  | succ n ih => rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.mp ih).2

private theorem ratio_step {f g : ℝ → ℝ} {j : ℕ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : ∀ t ∈ Ioo (1:ℝ) 2, f t * D t ^ (j+1) = g t * bump t) (hx : x ∈ Ioo (1:ℝ) 2) :
    deriv f x * D x ^ (j+2+1) =
      (deriv g x * D x^2 + g x * deriv D x -
        ((j:ℝ)+1) * g x * D x * deriv D x) * bump x := by
  have he : (fun t => f t * D t ^ (j+1)) =ᶠ[𝓝 x] (fun t => g t * bump t) :=
    (isOpen_Ioo.eventually_mem hx).mono h
  have ha := ((contDiff_infty_iff_deriv.mp hf).1 x).hasDerivAt
  have hb := ((contDiff_infty_iff_deriv.mp hg).1 x).hasDerivAt
  have hc := ((contDiff_infty_iff_deriv.mp D_smooth).1 x).hasDerivAt
  have hd := ((contDiff_infty_iff_deriv.mp bump_smooth).1 x).hasDerivAt
  have hy := he.deriv_eq
  rw [(ha.fun_mul (hc.fun_pow (j+1))).deriv,(hb.fun_mul hd).deriv] at hy
  simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ] at hy ⊢
  have hh := h x hx
  rw [pow_succ] at hh
  linarith only [congrArg (fun t => t * D x^2) hy,
    congrArg (fun t => t * ((j:ℝ)+1) * D x * deriv D x) hh,
    congrArg (fun t => t * g x) (bump_deriv hx)]


private theorem ratio_form (n : ℕ) :
    ∃ (j : ℕ) (g : ℝ → ℝ), ContDiff ℝ ∞ g ∧
      ∀ t ∈ Ioo (1:ℝ) 2, iteratedDeriv n bump t * D t ^ (j+1) = g t * bump t := by
  induction n with
  | zero => exact ⟨0,D,D_smooth,fun _ _ => by simp [mul_comm]⟩
  | succ n ih =>
    obtain ⟨j,g,hg,h⟩ := ih
    rw [iteratedDeriv_succ]
    refine ⟨j+2,_,?_,fun _ hx => ratio_step (smooth_iter n) hg h hx⟩
    have := D_smooth
    have := (contDiff_infty_iff_deriv.mp D_smooth).2
    have := (contDiff_infty_iff_deriv.mp hg).2
    fun_prop (disch := assumption)

theorem bump_ratio (n : ℕ) : ∃ K : ℝ, 0 < K ∧ ∃ j : ℕ, ∀ x ∈ Ioo (1:ℝ) 2,
    |iteratedDeriv n bump x| * ((x-1)*(2-x))^j ≤ K * bump x := by
  obtain ⟨j,g,hg,h⟩ := ratio_form n
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (1:ℝ)) (b := 2)).exists_bound_of_continuousOn
    hg.continuous.continuousOn
  refine ⟨max B 1,lt_max_of_lt_right zero_lt_one,j+1,fun x hx => ?_⟩
  have he := congrArg abs (h x hx)
  simp only [abs_mul,abs_of_pos (pow_pos (D_pos hx) _),abs_of_pos (bump_pos hx)] at he
  exact he.trans_le (mul_le_mul_of_nonneg_right
    ((show |g x| ≤ B from hB x (Ioo_subset_Icc_self hx)).trans (le_max_left _ _))
      (bump_nonneg x))

/-- The concrete smooth weight used in Appendix F.2, `sec:rapid`. -/
theorem regular_bump : RegularBump bump :=
  ⟨bump_smooth,fun _ hx => Ioo_subset_Icc_self (Classical.byContradiction fun h => hx (bump_zero h)),
    bump_ratio⟩

end CLRT.Annulus

