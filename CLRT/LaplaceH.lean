module

public import CLRT.LaplaceCDF
public import CLRT.LaplaceReal
import CLRT.SingularityIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The analytic beta average in `lem:cal`

The integer m is taken to be ν, so both beta parameters are ν/2.
We compute the two Taylor coefficients needed for calibration.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
namespace CLRT.Laplace

def weight (p u : ℝ) : ℂ := ↑(u^(p-1)*(1-u)^(p-1))

private theorem weight_int {p : ℝ} (hp : 0 < p) :
    IntegrableOn (weight p) (Ioo (0:ℝ) 1) :=
  (beta_integrable hp hp).ofReal

def average (p : ℝ) (c r : ℂ) := ∫ u in Ioo (0:ℝ) 1, weight p u * kernel c r u

private theorem average_regular {p : ℝ} (hp : 0 < p) :
    Regular Complex.slitPlane (ball 0 1) (average p) :=
  regular_average (f := kernel) Complex.isOpen_slitPlane isOpen_ball (weight_int hp)
    kernel_continuous (fun _ hu => kernel_regular hu)

private theorem average_zero {p : ℝ} (hp : 0 < p) (c : ℂ) :
    average p c 0 = ↑(Real.Gamma p * Real.Gamma p / Real.Gamma (p+p)) * G c := by
  simp_rw [average,kernel_zero,integral_mul_const,weight,integral_complex_ofReal,beta_mass hp hp]


private theorem weighted_deriv {a : ℝ → ℂ} (ha : IntegrableOn a (Ioo (0:ℝ) 1))
    {f : ℂ → ℝ → ℂ} (hc : ContinuousOn (Function.uncurry f)
      (ball 0 1 ×ˢ Icc (0:ℝ) 1))
    (hd : ∀ u ∈ Icc (0:ℝ) 1, AnalyticOnNhd ℂ (fun z => f z u) (ball 0 1)) :
    deriv (fun z => ∫ u in Ioo (0:ℝ) 1, a u * f z u) 0 =
      ∫ u in Ioo (0:ℝ) 1, a u * deriv (fun z => f z u) 0 := by
  classical
  let I := Ioo (0:ℝ) 1
  let D := ball (0:ℂ) 1
  let F := fun u z => if u ∈ I ∧ z ∈ D then a u * f z u else 0
  have hm (z : ℂ) : AEStronglyMeasurable (fun u => F u z) (volume.restrict I) := by
    by_cases hz : z ∈ D
    · have hi : ContinuousOn (f z) I := hc.comp (continuousOn_const.prodMk continuousOn_id)
        (fun _ ht => ⟨hz,Ioo_subset_Icc_self ht⟩)
      refine (ha.aestronglyMeasurable.mul (hi.aestronglyMeasurable measurableSet_Ioo)).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact (ite_eq_left ⟨ht,hz⟩).symm
    · simp only [F,hz,and_false,↓reduceIte]
      exact aestronglyMeasurable_const
  have he (u : ℝ) (hu : u ∈ I) : EqOn (F u) (fun z => a u * f z u) D :=
    fun _ hz => ite_eq_left ⟨hu,hz⟩
  have hs : closedBall (0:ℂ) (1/2) ⊆ D := closedBall_subset_ball (by norm_num)
  have hF (u : ℝ) : AnalyticOnNhd ℂ (F u) (closedBall 0 (1/2)) := by
    by_cases hu : u ∈ I
    · exact (((analyticOnNhd_const.mul (hd _ (Ioo_subset_Icc_self hu))).congr
        isOpen_ball (he u hu).symm)).mono hs
    · simp only [F,hu,false_and,↓reduceIte]
      exact analyticOnNhd_const
  obtain ⟨B,hB⟩ := ((isCompact_closedBall _ _).prod isCompact_Icc).exists_bound_of_continuousOn
    (hc.mono (Set.prod_mono hs (Subset.rfl)))
  have hb (u : ℝ) (z : ℂ) (hz : z ∈ closedBall (0:ℂ) (1/2)) : ‖F u z‖ ≤ ‖a u‖ * |B| := by
    by_cases hu : u ∈ I
    · rw [he u hu (hs hz),norm_mul]
      exact mul_le_mul_of_nonneg_left ((hB (z,u) ⟨hz,Ioo_subset_Icc_self hu⟩).trans
        (le_abs_self _)) (norm_nonneg _)
    · simp only [F,hu,false_and,↓reduceIte,norm_zero]
      positivity
  have h := (Singularity.coeff_integral F hm (by norm_num : (0:ℝ)<1/2) hF
    (ha.norm.mul_const |B|) hb 1).2
  simp only [Singularity.coeff,iteratedDeriv_one,Nat.factorial_one,Nat.cast_one,div_one] at h
  have e : (fun z => ∫ u in I, F u z) =ᶠ[𝓝 (0:ℂ)] (fun z => ∫ u in I, a u * f z u) := by
    filter_upwards [ball_mem_nhds (0:ℂ) zero_lt_one] with z hz
    exact setIntegral_congr_fun measurableSet_Ioo fun u hu => he u hu hz
  rw [← e.deriv_eq,← h]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  have he' := (he u hu).eventuallyEq_of_mem (ball_mem_nhds (0:ℂ) zero_lt_one)
  exact he'.deriv_eq.trans (deriv_const_mul _ ((hd u (Ioo_subset_Icc_self hu) _
    (mem_ball_self zero_lt_one)).differentiableAt))


private theorem average_deriv {p c : ℝ} (hp : 0 < p) (hc : 0 < c) :
    deriv (average p c) 0 =
      ↑(p/(p+p) * (Real.Gamma p * Real.Gamma p / Real.Gamma (p+p))) *
      (-(c:ℂ)*deriv G c) := by
  have hs := Complex.ofReal_mem_slitPlane.mpr hc
  rw [← beta_moment hp hp,← integral_complex_ofReal,
    ← integral_mul_const]
  refine (weighted_deriv (weight_int hp) (f := kernel c)
    (kernel_continuous.comp (f := fun x : ℂ × ℝ => (((c:ℂ),x.1),x.2)) (by fun_prop)
      (fun _ h => ⟨⟨hs,h.1⟩,h.2⟩))
    (fun u hu => (kernel_regular hu).right _ hs)).trans ?_
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  dsimp only
  rw [kernel_deriv hc (Ioo_subset_Icc_self hu),← mul_assoc,Complex.ofReal_mul]
  rfl


/-- `lem:cal`. The analytic beta average after beta normalization. -/
def factor (n : ℕ) (c r : ℂ) :=
  let p := ((n:ℝ)+1)/2
  (1/↑(Real.Gamma p * Real.Gamma p):ℂ) * average p c r

/-- `lem:cal`. The time kernel H with m = ν = n+1. -/
def H (n : ℕ) (c r : ℂ) := r^n * factor n c r

private theorem factor_regular (n : ℕ) :
    Regular Complex.slitPlane (ball 0 1) (factor n) := by
  let p := ((n:ℝ)+1)/2
  let C := (1/↑(Real.Gamma p * Real.Gamma p):ℂ)
  have hk : Regular Complex.slitPlane (ball 0 1) (fun _ _ => C) :=
    ⟨Complex.isOpen_slitPlane,isOpen_ball,continuousOn_const,fun _ _ => analyticOnNhd_const,
      fun _ _ => analyticOnNhd_const⟩
  exact hk.mul (average_regular (by unfold p; positivity : 0 < p))

theorem H_regular (n : ℕ) : Regular Complex.slitPlane (ball 0 1) (H n) := by
  have hk : Regular Complex.slitPlane (ball 0 1) (fun _ z => z^n) :=
    ⟨Complex.isOpen_slitPlane,isOpen_ball,continuous_snd.continuousOn.pow _,
      fun _ _ => analyticOnNhd_const,fun _ _ => analyticOnNhd_id.pow _⟩
  exact hk.mul (factor_regular n)

theorem H_real (n : ℕ) {c r : ℝ} (hc : 0 < c) (hr : r < 1) :
    H n c r = ↑(realH n c r) := by
  simp only [H,factor,average,realH,Complex.ofReal_mul,Complex.ofReal_div,
    Complex.ofReal_pow,← integral_complex_ofReal]
  rw [← mul_assoc,← mul_div_assoc,mul_one]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  dsimp only
  rw [weight,Complex.ofReal_mul,kernel_real hc hr (Ioo_subset_Icc_self hu)]


theorem factor_analytic (n : ℕ) {c : ℂ} (hc : c ∈ Complex.slitPlane) :
    AnalyticAt ℂ (factor n c) 0 :=
  (factor_regular n).right c hc _ (mem_ball_self zero_lt_one)

theorem factor_lead (n : ℕ) (c : ℂ) :
    (n.factorial:ℂ) * factor n c 0 = G c := by
  let p := ((n:ℝ)+1)/2
  have hp : 0 < p := by unfold p; positivity
  have hg := Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hp).ne'
  have hn : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  change _ * ((1/↑(Real.Gamma p * Real.Gamma p):ℂ) * average p c 0) = _
  simp only [average_zero hp,show p+p = (n:ℝ)+1 by unfold p; ring,
    Real.Gamma_nat_eq_factorial,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_natCast]
  field_simp

theorem factor_first (n : ℕ) {c : ℝ} (hc : 0 < c) :
    ((n+1).factorial:ℂ) * deriv (factor n c) 0 =
      -(((n:ℂ)+1)/2) * c * deriv G c := by
  let p := ((n:ℝ)+1)/2
  have hp : 0 < p := by unfold p; positivity
  have hg := Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hp).ne'
  have hn : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hm : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hd := ((average_regular hp).right _ (Complex.ofReal_mem_slitPlane.mpr hc) _
    (mem_ball_self zero_lt_one)).differentiableAt
  change _ * deriv (fun r => (1/↑(Real.Gamma p * Real.Gamma p):ℂ) * average p c r) 0 = _
  rw [deriv_const_mul _ hd,average_deriv hp hc,show p+p = (n:ℝ)+1 by unfold p; ring,
    Real.Gamma_nat_eq_factorial,Nat.factorial_succ]
  push_cast
  rw [show (p:ℂ) = ((n:ℂ)+1)/2 by unfold p; push_cast; rfl]
  field_simp

end CLRT.Laplace
