module

public import CLRT.AnnulusProfileTaper
public import CLRT.AnnulusWeights
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integrated losses from clipping ordinary and critical profiles in `sec:rapid`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff
namespace CLRT.Annulus
open Real

variable {C x y a b B : ℝ} {ν J : ℕ} {U : ℝ → ℝ}

variable {A : ℕ → ℝ → ℝ}

private theorem clipping_scalar {K : ℝ} {m M N j : ℕ} (hK : 0 < K) (hB : 1 ≤ B)
    (hj : M*(m+1)+N ≤ 2*(j+1)) :
    K/(B^2)^(j+1) * (2*B^M)^m * (2*B^M) ≤ (K * 2^(m+1))/B^N := by
  have h₀ : 0 < B := by linarith
  rw [mul_assoc,← pow_succ,mul_pow,← pow_mul,← pow_mul,div_mul_eq_mul_div,
    ← mul_assoc,div_le_div_iff₀ (by positivity) (by positivity),mul_assoc,← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB hj) (by positivity)


private theorem clipping_cost {f : ℝ → ℝ → ℝ} {M : ℕ}
    (hs : ∀ B ≥ (1:ℝ), ∀ r > 2*B^M, f B r = 0)
    (hc : ∀ j : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ B ≥ (1:ℝ), ∀ r : ℝ, max (-f B r) 0 ≤ K/(B^2)^(j+1))
    (m N : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ B ≥ (1:ℝ), |∫ r in Ioi (0:ℝ), max (-f B r) 0 * r^m| ≤ K/B^N := by
  let j := M*(m+1)+N
  obtain ⟨K,hK,h⟩ := hc j
  refine ⟨K*2^(m+1),by positivity,fun B hB => ?_⟩
  have h₀ : 0 < 2*B^M := by positivity
  have hz : ∀ r ∈ Ioi (0:ℝ) \ Ioc 0 (2*B^M), max (-f B r) 0 * r^m = 0 := by
    intro r hr
    simp [hs B hB r (lt_of_not_ge fun h => hr.2 ⟨hr.1,h⟩)]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    Ioc_subset_Ioi_self hz,← intervalIntegral.integral_of_le h₀.le,← Real.norm_eq_abs]
  have hh : ∀ r ∈ uIoc (0:ℝ) (2*B^M),
      ‖max (-f B r) 0 * r^m‖ ≤ K/(B^2)^(j+1) * (2*B^M)^m := by
    rw [uIoc_of_le h₀.le]
    intro r hr
    have hr₀ := hr.1
    rw [Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (pow_nonneg hr₀.le _))]
    exact mul_le_mul (h B hB r) (pow_le_pow_left₀ hr₀.le hr.2 m) (by positivity) (by positivity)
  apply (intervalIntegral.norm_integral_le_of_norm_le_const hh).trans
  rw [sub_zero,abs_of_pos h₀]
  exact clipping_scalar hK hB (by unfold j; omega)


def tapered (J M : ℕ) (A : ℕ → ℝ → ℝ) (B r : ℝ) :=
  taper (B^M) r * assembled J A B (r/B)

theorem tapered_zero (J M : ℕ) (A : ℕ → ℝ → ℝ) (hB : 0 < B) (hx : 2*B^M ≤ x) :
    tapered J M A B x = 0 := by rw [tapered,taper_eq_zero (by positivity) hx,zero_mul]

theorem clipping_scale (ht : x ∈ Icc (0:ℝ) 1) (y : ℝ) : max (-(x*y)) 0 ≤ max (-y) 0 := by
  refine max_le ?_ (le_max_right _ _)
  rw [← mul_neg]
  exact (mul_le_mul_of_nonneg_left (le_max_left _ _) ht.1).trans
    (mul_le_of_le_one_left (le_max_right _ _) ht.2)

/-- In `sec:rapid` the clipping cost, with any radial volume power, is negligible
even for a truncation radius growing as any fixed power of B. -/
theorem clipped_integral (hP : ∀ x, 0 ≤ A 0 x) (h : ∀ i < J, Relative (A 0) (A (i+1)))
    (M m N : ℕ) : ∃ K : ℝ, 0 < K ∧ ∀ B ≥ (1:ℝ),
    |∫ r in Ioi (0:ℝ), max (-tapered J M A B r) 0 * r^m| ≤ K/B^N := by
  apply clipping_cost (M := M) _ _ m N
  · exact fun B hB r hr => tapered_zero _ _ _ (zero_lt_one.trans_le hB) hr.le
  intro j
  obtain ⟨K,hK,hh⟩ := clip_bound hP h j
  exact ⟨K,hK,fun B hB r => (clipping_scale (taper_range (B^M) r) _).trans (hh _ hB (r/B))⟩


theorem assembled_continuous (h : ∀ i ≤ J, Continuous (A i)) (B : ℝ) :
    Continuous (fun r => assembled J A B (r/B)) :=
  continuous_finsetSum _ fun i hi => continuous_const.mul
    ((h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).comp (continuous_id.div_const _))

theorem positive_radial {f : ℝ → ℝ} (hc : Continuous f) {R : ℝ} (hs : ∀ r > R, f r = 0) :
    RadialWeight (fun x => max (f x) 0) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := 0) (b := R)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨(hc.max continuous_const).measurable,fun x _ => le_max_right _ _,
    ⟨max C 0,fun x hx => ?_⟩,R,fun r hr => by simp [hs r hr]⟩
  rcases le_or_gt x R with hl|hl
  · exact max_le_max ((le_abs_self _).trans (by simpa using hC x ⟨hx,hl⟩)) le_rfl
  · simp [hs x hl]

theorem tapered_radial (h : ∀ i ≤ J, Continuous (A i)) (M : ℕ) (hB : 0 < B) :
    RadialWeight (fun r => max (tapered J M A B r) 0) :=
  positive_radial ((taper_smooth _).continuous.mul (assembled_continuous h B))
    (R := 2*B^M) fun _ hr => tapered_zero J M A hB hr.le


theorem assembled_zero (h : ∀ i ≤ J, RegularBump (A i)) (hB : 0 < B) (hx : 2*B ≤ x) :
    assembled J A B (x/B) = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  rw [(h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).outside
    (fun hu => ((le_div_iff₀ hB).mpr hx).not_gt hu.2),mul_zero]

theorem assembled_radial (h : ∀ i ≤ J, RegularBump (A i)) (hB : 0 < B) :
    RadialWeight (fun r => max (assembled J A B (r/B)) 0) :=
  positive_radial (assembled_continuous (fun i hi => (h i hi).smooth.continuous) _)
    (R := 2*B) fun _ hr => assembled_zero h hB hr.le

theorem bump_clip_integral {p : ℝ} (hp : 0 < p) (hP : ∀ x, A 0 x = p * bump x)
    (h : ∀ i ≤ J, RegularBump (A i)) (m N : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ B ≥ (1:ℝ),
    |∫ r in Ioi (0:ℝ), max (-assembled J A B (r/B)) 0 * r^m| ≤ K/B^N := by
  apply clipping_cost (M := 1) (f := fun B r => assembled J A B (r/B)) _ _ m N
  · intro B hB r hr
    rw [pow_one] at hr
    exact assembled_zero h (zero_lt_one.trans_le hB) hr.le
  intro j
  obtain ⟨K,hK,hh⟩ := bump_clip (J := J) hp hP (fun i hi => h _ hi) j
  exact ⟨K,hK,fun B hB r => hh _ hB (r/B)⟩

end CLRT.Annulus

