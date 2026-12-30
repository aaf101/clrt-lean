module

public import CLRT.KummerGrowthM
public import CLRT.SingularityPositiveDef
public import Mathlib.Analysis.RCLike.Sqrt
import CLRT.SectorContourDefs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform Taylor estimates on the shrinking disks of `eq:Kummerbound`. -/

@[expose] public section
noncomputable section
open Filter Metric
namespace CLRT.Kummer

variable {S T a R : ℝ} {s l c w z : ℂ}

private theorem sqrt_re_lower (hz : a ≤ z.re) : Real.sqrt a ≤ (Complex.sqrt z).re := by
  rw [Complex.sqrt,Complex.cpow_inv_two_re]
  exact Real.sqrt_le_sqrt (by linarith only [Complex.re_le_norm z,hz])

/-- `eq:Kummerbound`. Two-sided estimates at the original argument, with the
positive principal square root of a right-half-plane argument. -/
theorem growth_argument (S T : ℝ) (hS : 0 ≤ S) (hT : 0 ≤ T) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ m : ℕ in atTop, ∀ (s z : ℂ), ‖s‖ ≤ S → ‖z‖ ≤ T^2 → a ≤ z.re →
      Real.exp (-(T^2/2)) / 8 * Real.exp (2 * Real.sqrt m * (Complex.sqrt z).re) ≤
        ‖M (s+m) z‖ ∧
      ‖M (s+m) z‖ ≤ 2 * Real.exp (T^2/2) * Real.exp (2 * Real.sqrt m * (Complex.sqrt z).re) := by
  filter_upwards [growth_M S T hS hT (Real.sqrt_pos.mpr ha)] with m hm
  intro s z hs hz hr
  have ht : ‖Complex.sqrt z‖ ≤ T := by
    apply le_of_sq_le_sq _ hT
    rw [← norm_pow,Sector.sqrt_sq]
    exact hz
  simpa only [Sector.sqrt_sq] using hm s _ hs ht (sqrt_re_lower hr)

/-- `eq:Kummerbound`. A right-half-plane base point controls the variation of
the principal square root by factorization of a difference of squares. -/
theorem sqrt_dist (ha : 0 < a) (hw : a ≤ w.re) (z : ℂ) :
    ‖Complex.sqrt z - Complex.sqrt w‖ ≤ ‖z - w‖ / Real.sqrt a := by
  have hn : 0 ≤ (Complex.sqrt z).re := by
    rw [Complex.sqrt,Complex.cpow_inv_two_re]
    exact Real.sqrt_nonneg _
  have hl : Real.sqrt a ≤ ‖Complex.sqrt z + Complex.sqrt w‖ := by
    apply le_trans _ (Complex.re_le_norm _)
    rw [Complex.add_re]
    exact (sqrt_re_lower hw).trans (le_add_of_nonneg_left hn)
  rw [le_div_iff₀ (Real.sqrt_pos.mpr ha),mul_comm]
  apply le_trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _))
  rw [← norm_mul,← sq_sub_sq,Sector.sqrt_sq,Sector.sqrt_sq]

private theorem argument_le (hS : 0 ≤ S) (hl : ‖l‖ ≤ S) (hz : ‖z‖ ≤ S+1) :
    ‖l*z/2‖ ≤ (S+1)^2 := by
  rw [norm_div,norm_mul,Complex.norm_two]
  apply (div_le_self (by positivity) (by norm_num : (1:ℝ) ≤ 2)).trans
  rw [sq]
  exact mul_le_mul (hl.trans (le_add_of_nonneg_right zero_le_one)) hz (norm_nonneg _)
    (by positivity)

private theorem argument_change (hR : 0 < R) (hl : ‖l‖ ≤ S)
    (hz : z ∈ closedBall c (1/R)) : ‖l*z/2 - l*c/2‖ ≤ S/(2*R) := by
  rw [mem_closedBall,dist_eq_norm] at hz
  rw [← sub_div,← mul_sub,norm_div,norm_mul,Complex.norm_two]
  have h := mul_le_mul hl hz (norm_nonneg _) ((norm_nonneg _).trans hl)
  exact (div_le_div_of_nonneg_right h (by norm_num)).trans_eq (by field_simp)

private theorem disk_geometry (ha : 0 < a) (hR : 1 ≤ R) (hlarge : S/a ≤ R)
    (hl : ‖l‖ ≤ S) (hc : ‖c‖ ≤ S) (hr : a ≤ (l*c/2).re)
    (hz : z ∈ closedBall c (1/R)) : ‖z‖ ≤ S+1 ∧ a/2 ≤ (l*z/2).re := by
  have hp := zero_lt_one.trans_le hR
  have hd := argument_change hp hl hz
  rw [mem_closedBall,dist_eq_norm] at hz
  constructor
  · linarith only [norm_sub_norm_le z c,hz,hc,one_div_le_one_div_of_le zero_lt_one hR]
  · have he : S/(2*R) ≤ a/2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [(div_le_iff₀ ha).mp hlarge]
    rw [norm_sub_rev] at hd
    have h := (Complex.re_le_norm _).trans (hd.trans he)
    rw [Complex.sub_re] at h
    linarith only [hr,h]

private theorem exp_change (ha : 0 < a) (hR : 0 < R) (hw : a ≤ w.re)
    (hz : ‖z-w‖ ≤ S/(2*R)) :
    Real.exp (2*R*(Complex.sqrt z).re) ≤
      Real.exp (S / Real.sqrt a) * Real.exp (2*R*(Complex.sqrt w).re) := by
  have hs := (Complex.re_le_norm _).trans ((sqrt_dist ha hw z).trans
    (div_le_div_of_nonneg_right hz (Real.sqrt_nonneg _)))
  rw [Complex.sub_re] at hs
  have he := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2*R)
  rw [show 2*R*(S/(2*R)/Real.sqrt a) = S/Real.sqrt a by field_simp] at he
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [he]

/-- `eq:Kummerbound`. A perturbation of c on the full closed disk of radius
one over √m changes the Kummer function by at most a bounded factor. -/
theorem growth_M_disk (S : ℝ) (hS : 0 ≤ S) {a : ℝ} (ha : 0 < a) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ m : ℕ in atTop, ∀ (s l c : ℂ),
      ‖s‖ ≤ S → ‖l‖ ≤ S → ‖c‖ ≤ S → a ≤ (l*c/2).re →
      ∀ z ∈ closedBall c (1 / Real.sqrt m),
        ‖M (s+m) (l*z/2)‖ ≤ B * ‖M (s+m) (l*c/2)‖ := by
  let L := Real.exp (-((S+1)^2/2)) / 8
  let U := 2 * Real.exp ((S+1)^2/2)
  let A := Real.exp (S / Real.sqrt a)
  have hp : 0 < L := by unfold L; positivity
  have hu : 0 ≤ U := by unfold U; positivity
  have hroot : Tendsto (fun m : ℕ => Real.sqrt m) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨max 1 (U*A/L),le_max_left _ _,?_⟩
  filter_upwards [growth_argument S (S+1) hS (by positivity) (half_pos ha),
    hroot.eventually (eventually_ge_atTop 1),hroot.eventually (eventually_ge_atTop (S/a))]
    with m hm hR hlarge
  intro s l c hs hl hc hr z hz
  have hR₀ := zero_lt_one.trans_le hR
  obtain ⟨h₁,h₂⟩ := disk_geometry ha hR hlarge hl hc hr hz
  have h₃ := (hm s _ hs (argument_le hS hl h₁) h₂).2
  have h₄ := (hm s _ hs (argument_le hS hl (hc.trans (le_add_of_nonneg_right zero_le_one)))
    ((half_le_self ha.le).trans hr)).1
  have h₅ := exp_change ha hR₀ hr (argument_change hR₀ hl hz)
  refine (h₃.trans (mul_le_mul_of_nonneg_left h₅ hu)).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have hA : 0 ≤ A := (Real.exp_pos _).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₄ (by positivity))
  change U * (A * _) ≤ U*A/L * (L * _)
  rw [← mul_assoc (U*A/L),div_mul_cancel₀ _ hp.ne',mul_assoc U A]

/-- `eq:Kummerbound`. The normalized Taylor coefficients in c obey the
uniform Cauchy bound at every order for all sufficiently large m. -/
theorem coefficient_growth (S : ℝ) (hS : 0 ≤ S) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop, ∀ (s l c : ℂ),
      ‖s‖ ≤ S → ‖l‖ ≤ S → ‖c‖ ≤ S → a ≤ (l*c/2).re → ∀ j : ℕ,
      ‖iteratedDeriv j (fun z => M (s+m) (l*z/2)) c / (j.factorial:ℂ)‖ ≤
        C * (C*Real.sqrt m)^j * ‖M (s+m) (l*c/2)‖ := by
  obtain ⟨C,hC,hg⟩ := growth_M_disk S hS ha
  have hp := zero_lt_one.trans_le hC
  refine ⟨C,hp,?_⟩
  filter_upwards [hg,eventually_gt_atTop (0:ℕ)] with m hm hm₀
  intro s l c hs hl hc hr j
  have hh : AnalyticOnNhd ℂ (fun z => M (s+m) (l*z/2)) (closedBall c (1/Real.sqrt m)) :=
    fun _ _ => analytic_M analyticAt_const
      ((analyticAt_const.mul analyticAt_id).div analyticAt_const two_ne_zero)
  have he := Singularity.coeff_bound (by positivity) hh (hm s l c hs hl hc hr) j
  refine he.trans ?_
  rw [one_div,inv_pow,div_inv_eq_mul,mul_right_comm]
  have hroot : Real.sqrt m ≤ C * Real.sqrt m :=
    le_mul_of_one_le_left (Real.sqrt_nonneg _) hC
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hroot j) hp.le)
    (norm_nonneg _)

end CLRT.Kummer
