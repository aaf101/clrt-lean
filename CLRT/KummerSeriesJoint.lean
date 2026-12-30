module

public import CLRT.KummerSeries
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Joint analyticity of the Kummer function

For a fixed radius R beyond the argument, put the coefficients times
R^j in the space of absolutely summable sequences. The powers of x/R
define a continuous linear functional there. Both maps are analytic
by the one-variable Weierstrass theorem, and evaluation is bilinear.
-/

@[expose] public section
noncomputable section

open Metric Filter Topology
namespace CLRT.Kummer

private abbrev V := lp (fun _ : ℕ => ℂ) 1

private def basis (j : ℕ) : V := lp.single 1 j 1
private def proj (j : ℕ) : V →L[ℂ] ℂ := lp.evalCLM ℂ _ 1 j

private theorem norm_basis (j : ℕ) : ‖basis j‖ = 1 := by
  rw [basis,lp.norm_single zero_lt_one,norm_one]

private theorem norm_proj (j : ℕ) : ‖proj j‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  exact lp.norm_apply_le_norm one_ne_zero v j

private def seqTerm (R s : ℂ) (j : ℕ) : V := (coeff s j * R^j) • basis j
private def linTerm (R x : ℂ) (j : ℕ) : V →L[ℂ] ℂ := ((x/R)^j) • proj j

private theorem seqBound (R : ℂ) {S : ℝ} {s : ℂ} (hs : ‖s‖ ≤ S) (j : ℕ) :
    ‖seqTerm R s j‖ ≤ ((1+2*S)*‖R‖)^j / j.factorial := by
  rw [seqTerm,norm_smul,norm_basis,mul_one]
  exact term_bound hs le_rfl j

private theorem linBound {R x : ℂ} {A : ℝ} (hx : ‖x/R‖ ≤ A) (j : ℕ) :
    ‖linTerm R x j‖ ≤ A^j := by
  rw [linTerm,norm_smul,norm_pow]
  exact (mul_le_of_le_one_right (by positivity) (norm_proj j)).trans
    (pow_le_pow_left₀ (norm_nonneg _) hx j)

private theorem seqAnalytic (R s : ℂ) :
    AnalyticAt ℂ (fun t => ∑' j, seqTerm R t j) s := by
  have hd (j : ℕ) : Differentiable ℂ (fun t => seqTerm R t j) := by
    have hc : Differentiable ℂ (fun t => coeff t j) :=
      (ascPochhammer ℂ j).differentiable.div_const _
    exact (hc.mul_const _).smul_const _
  have h := Complex.differentiableOn_tsum_of_summable_norm
    (F := fun j t => seqTerm R t j) (Real.summable_pow_div_factorial ((1+2*(‖s‖+1))*‖R‖))
    (fun j => (hd j).differentiableOn) (isOpen_lt continuous_norm continuous_const)
    (fun j _ hw => seqBound R (le_of_lt hw) j)
  exact h.analyticOnNhd (isOpen_lt continuous_norm continuous_const) s (lt_add_one _)

private theorem linAnalytic {R x : ℂ} (hx : ‖x/R‖ < 1) :
    AnalyticAt ℂ (fun y => ∑' j, linTerm R y j) x := by
  obtain ⟨A,hA,hA'⟩ := exists_between hx
  have hd (j : ℕ) : Differentiable ℂ (fun y => linTerm R y j) := by
    have h : Differentiable ℂ (fun y : ℂ => y/R) := by fun_prop
    exact (h.pow j).smul_const _
  have ho : IsOpen {y : ℂ | ‖y/R‖ < A} :=
    isOpen_lt (continuous_id'.div_const _).norm continuous_const
  have h := Complex.differentiableOn_tsum_of_summable_norm
    (F := fun j t => linTerm R t j)
    (summable_geometric_of_lt_one ((norm_nonneg _).trans hA.le) hA')
    (fun j => (hd j).differentiableOn) ho (fun j _ hw => linBound (le_of_lt hw) j)
  exact h.analyticOnNhd ho x hA

private theorem evalSeq (R s : ℂ) (i : ℕ) :
    proj i (∑' j, seqTerm R s j) = coeff s i * R^i := by
  have h : Summable (seqTerm R s) :=
    Summable.of_norm_bounded (Real.summable_pow_div_factorial _) (seqBound R le_rfl)
  rw [(proj i).map_tsum h,tsum_eq_single i]
  · rw [seqTerm,map_smul]
    have he : proj i (basis i) = 1 := lp.single_apply_self (E := fun _ : ℕ => ℂ) 1 i (1:ℂ)
    rw [he,smul_eq_mul,mul_one]
  · intro j hj
    rw [seqTerm,map_smul]
    have he : proj i (basis j) = 0 := lp.single_apply_ne (E := fun _ : ℕ => ℂ) 1 j (1:ℂ) hj.symm
    rw [he,smul_zero]

private theorem evalPair (s : ℂ) {R x : ℂ} (hR : R ≠ 0) (hx : ‖x/R‖ < 1) :
    (∑' j, linTerm R x j) (∑' i, seqTerm R s i) = M s x := by
  let v := ∑' i, seqTerm R s i
  let L := ContinuousLinearMap.apply ℂ ℂ v
  have h : Summable (linTerm R x) := Summable.of_norm_bounded
    (summable_geometric_of_lt_one (norm_nonneg _) hx) (linBound le_rfl)
  change L (∑' j, linTerm R x j) = _
  rw [L.map_tsum h,M]
  apply tsum_congr
  intro j
  change ((x/R)^j) • proj j (∑' i, seqTerm R s i) = _
  rw [evalSeq,smul_eq_mul,div_pow]
  field_simp

/-- `lem:angular`. Joint complex analyticity of the Kummer function,
including at terminating parameters. -/
theorem joint_analytic (p : ℂ × ℂ) : AnalyticAt ℂ (Function.uncurry M) p := by
  let R : ℂ := ↑(‖p.2‖ + 1)
  have hr : ‖R‖ = ‖p.2‖ + 1 := Complex.norm_of_nonneg (by positivity)
  have hR : R ≠ 0 := norm_pos_iff.mp (hr.trans_gt (by positivity))
  have hx : ‖p.2/R‖ < 1 := by
    rw [norm_div,hr,div_lt_one (by positivity)]
    exact lt_add_one _
  have a := (seqAnalytic R p.1).comp (analyticAt_fst (𝕜 := ℂ) (p := p))
  have b := (linAnalytic hx).comp (analyticAt_snd (𝕜 := ℂ) (p := p))
  let L : V →L[ℂ] (V →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ
  have h := (L.analyticAt_bilinear _).comp₂ a b
  apply h.congr
  have ht : Continuous (fun q : ℂ × ℂ => ‖q.2/R‖) := (continuous_snd.div_const _).norm
  filter_upwards [(ht.tendsto p).eventually (gt_mem_nhds hx)] with q hq
  exact evalPair q.1 hR hq

end CLRT.Kummer
