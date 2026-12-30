module

public import CLRT.KummerGrowthUniformDomain
import CLRT.SectorContourDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Estimates for the finite initial indices of `eq:Kummerbound`. -/

@[expose] public section
noncomputable section
open Set Metric
namespace CLRT.Kummer

variable {S a : ℝ} {N m : ℕ} {s l c : ℂ}

/-- `eq:Kummerbound`. The three inequalities at a given index and parameter triple. -/
structure GrowthEstimates (s l c : ℂ) (m : ℕ) (C : ℝ) : Prop where
  lower : Real.exp (2*Real.sqrt m*(Complex.sqrt (l*c/2)).re) / C ≤ ‖M (s+m) (l*c/2)‖
  upper : ‖M (s+m) (l*c/2)‖ ≤ C * Real.exp (2*Real.sqrt m*(Complex.sqrt (l*c/2)).re)
  taylor : ∀ j : ℕ, ‖iteratedDeriv j (fun z => M (s+m) (l*z/2)) c / (j.factorial:ℂ)‖ ≤
    C * (C*Real.sqrt m)^j * ‖M (s+m) (l*c/2)‖

theorem GrowthEstimates.mono {C B : ℝ} (h : GrowthEstimates s l c m C)
    (hC : 0 < C) (hb : C ≤ B) : GrowthEstimates s l c m B := by
  have hp := hC.trans_le hb
  refine ⟨(div_le_div_of_nonneg_left (Real.exp_pos _).le hC hb).trans h.lower,
    h.upper.trans (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le),?_⟩
  intro j
  apply (h.taylor j).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul hb
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg _)) _)
    (by positivity) hp.le) (norm_nonneg _)

theorem argument_norm (hS : 0 ≤ S) (hl : ‖l‖ ≤ S) (hc : ‖c‖ ≤ S+1) :
    ‖l*c/2‖ ≤ (S+1)^2 := by
  rw [norm_div,norm_mul,Complex.norm_two,sq]
  exact (div_le_self (by positivity) (by norm_num : (1:ℝ) ≤ 2)).trans
    (mul_le_mul (hl.trans (le_add_of_nonneg_right zero_le_one)) hc (norm_nonneg _) (by positivity))

private theorem compact_M (S : ℝ) (N : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (s l c : ℂ) (m : ℕ), m ≤ N → ‖s‖ ≤ S → ‖l‖ ≤ S → ‖c‖ ≤ S →
      ∀ z ∈ closedBall c 1, ‖M (s+m) (l*z/2)‖ ≤ K := by
  have hc := (isCompact_closedBall (0:ℂ) (S+N)).prod
    (isCompact_closedBall (0:ℂ) ((S+1)^2))
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn continuous_M.continuousOn
  refine ⟨max 1 B,le_max_left _ _,?_⟩
  intro s l c m hm hs hl hc z hz
  apply le_trans _ (le_max_right _ _)
  apply hB (s+m,l*z/2)
  simp only [mem_prod,mem_closedBall,dist_zero_right]
  constructor
  · apply (norm_add_le _ _).trans
    rw [Complex.norm_natCast]
    exact add_le_add hs (by exact_mod_cast hm)
  · rw [mem_closedBall,dist_eq_norm] at hz
    exact argument_norm ((norm_nonneg _).trans hs) hl
      (by linarith only [norm_sub_norm_le z c,hz,hc])

private theorem exponential_range (hS : 0 ≤ S) (hl : ‖l‖ ≤ S) (hc : ‖c‖ ≤ S) (hm : m ≤ N) :
    Real.exp (2*Real.sqrt m*(Complex.sqrt (l*c/2)).re) ∈
      Icc 1 (Real.exp (2*Real.sqrt N*(S+1))) := by
  have hr : 0 ≤ (Complex.sqrt (l*c/2)).re := by
    rw [Complex.sqrt,Complex.cpow_inv_two_re]
    exact Real.sqrt_nonneg _
  have ht : ‖Complex.sqrt (l*c/2)‖ ≤ S+1 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [← norm_pow,Sector.sqrt_sq]
    exact argument_norm hS hl (hc.trans (le_add_of_nonneg_right zero_le_one))
  refine ⟨Real.one_le_exp_iff.mpr (by positivity),Real.exp_le_exp.mpr ?_⟩
  exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hm))
    (by norm_num)) ((Complex.re_le_norm _).trans ht) hr (by positivity)

/-- `eq:Kummerbound`. On the common open domain the first N−1 kernels are
bounded above on unit disks and bounded away from zero at their centers. -/
theorem growth_finite (S a : ℝ) (N : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (s l c : ℂ), (s,l,c) ∈ growthDomain S a N →
      ∀ m ∈ Ico 1 N, GrowthEstimates s l c m C := by
  obtain ⟨K,hK,hb⟩ := compact_M S N
  let E := Real.exp (2*Real.sqrt N*(S+1))
  let C := max (2*E) (2*K)
  have hk : 2*K ≤ C := le_max_right _ _
  have he : 2*E ≤ C := le_max_left _ _
  have hc₁ : 1 ≤ C := by linarith only [hK,hk]
  have hp := zero_lt_one.trans_le hc₁
  refine ⟨C,hc₁,?_⟩
  intro s l c h m hm
  obtain ⟨hs,hl,hc,_,hd⟩ := h
  have hM : 1/2 ≤ ‖M (s+m) (l*c/2)‖ := (hd m hm).le
  have hu := hb s l c m hm.2.le hs.le hl.le hc.le
  have h₀ : Real.exp (2*Real.sqrt m*(Complex.sqrt (l*c/2)).re) ∈ Icc 1 E :=
    exponential_range ((norm_nonneg s).trans hs.le) hl.le hc.le hm.2.le
  constructor
  · rw [div_le_iff₀ hp]
    linarith only [he,h₀.2,mul_le_mul_of_nonneg_right hM hp.le]
  · exact (hu c (mem_closedBall_self zero_le_one)).trans
      ((show K ≤ C by linarith only [hk,hK]).trans (le_mul_of_one_le_right hp.le h₀.1))
  · intro j
    have ha : AnalyticOnNhd ℂ (fun z => M (s+m) (l*z/2)) (closedBall c 1) :=
      fun _ _ => analytic_M analyticAt_const
        ((analyticAt_const.mul analyticAt_id).div analyticAt_const two_ne_zero)
    have hCauchy := Singularity.coeff_bound zero_lt_one ha hu j
    rw [one_pow,div_one] at hCauchy
    have hm' : 1 ≤ Real.sqrt m := Real.le_sqrt_of_sq_le (by
      rw [one_pow]
      exact_mod_cast hm.1)
    have hlarge : C ≤ C * (C*Real.sqrt m)^j :=
      le_mul_of_one_le_right hp.le (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hc₁ hm'))
    exact hCauchy.trans ((show K ≤ C * ‖M (s+m) (l*c/2)‖ by
      linarith only [hk,mul_le_mul_of_nonneg_left hM hp.le]).trans
      (mul_le_mul_of_nonneg_right hlarge (norm_nonneg _)))

end CLRT.Kummer
