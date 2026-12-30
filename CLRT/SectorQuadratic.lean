module

public import CLRT.SectorAmplitude
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp


/-! Quantitative estimates for the endpoint factors on a compact set. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Metric Set Real
open scoped ComplexConjugate
namespace CLRT.Sector

private def box (K : ℝ) :=
  closedBall (0:ℂ) (1/4) ×ˢ closedBall (0:ℂ) K

private def nearG (n : ℕ) (p : ℂ × ℂ) :=
  Complex.sqrt (1-p.1) ^ (n+1) * g n (p.2^2*(1-p.1))

private def farG (n : ℕ) (p : ℂ × ℂ) :=
  g n (p.2^2*p.1) / Complex.sqrt (1-p.1)

private theorem arg_slit {K : ℝ} {p : ℂ × ℂ} (h : p ∈ box K) :
    1 - p.1 ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  left
  rw [Complex.sub_re,Complex.one_re,sub_pos]
  exact (Complex.re_le_norm _).trans_lt ((mem_closedBall_zero_iff.mp h.1).trans_lt (by norm_num))

private theorem sqrt_smooth {K : ℝ} {p : ℂ × ℂ} (h : p ∈ box K) :
    ContDiffAt ℝ 1 (fun x : ℂ × ℂ => Complex.sqrt (1-x.1)) p := by
  have ha := Complex.differentiableOn_sqrt.analyticOnNhd Complex.isOpen_slitPlane _ (arg_slit h)
  exact (ha.contDiffAt.restrict_scalars ℝ).comp p
    (show ContDiffAt ℝ 1 (fun x : ℂ × ℂ => 1-x.1) p by fun_prop)

private theorem near_smooth (n : ℕ) (K : ℝ) : ContDiffOn ℝ 1 (nearG n) (box K) := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  have hg : ContDiffAt ℝ 1 (g n) (p.2^2*(1-p.1)) :=
    (g_analytic n _).contDiffAt.restrict_scalars ℝ
  have ht := hg.comp p (show ContDiffAt ℝ 1 (fun x : ℂ × ℂ => x.2^2*(1-x.1)) p by fun_prop)
  exact ((sqrt_smooth hp).pow (n+1)).mul ht

private theorem far_smooth (n : ℕ) (K : ℝ) : ContDiffOn ℝ 1 (farG n) (box K) := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  have hg : ContDiffAt ℝ 1 (g n) (p.2^2*p.1) := (g_analytic n _).contDiffAt.restrict_scalars ℝ
  have hn : Complex.sqrt (1-p.1) ≠ 0 := by
    intro he
    apply Complex.slitPlane_ne_zero (arg_slit hp)
    rw [← sqrt_sq (1-p.1),he]; norm_num
  have ht := hg.comp p (show ContDiffAt ℝ 1 (fun x : ℂ × ℂ => x.2^2*x.1) p by fun_prop)
  unfold farG
  simp only [div_eq_mul_inv]
  exact ht.mul ((sqrt_smooth hp).inv hn)

private theorem limit_slope {K : ℝ} {G : ℂ × ℂ → ℂ}
    (hG : ContDiffOn ℝ 1 G (box K)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ parameters K, ∀ t ∈ Icc (0:ℝ) (1/2),
      ‖G ((p.1*(t:ℂ))^2,p.2) - G (0,p.2)‖ ≤ C*t^2 := by
  obtain ⟨C,hC⟩ := hG.exists_lipschitzOnWith one_ne_zero
    ((convex_closedBall _ _).prod (convex_closedBall _ _))
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  refine ⟨C,C.coe_nonneg,?_⟩
  intro p hp t ht
  have he : ‖(p.1*(t:ℂ))^2‖ = t^2 := by
    rw [norm_pow,norm_mul,mem_sphere_zero_iff_norm.mp hp.1,one_mul,Complex.norm_real,
        Real.norm_of_nonneg ht.1]
  have hx : ((p.1*(t:ℂ))^2,p.2) ∈ box K :=
    ⟨mem_closedBall_zero_iff.mpr (by rw [he]; nlinarith [ht.1,ht.2]),hp.2⟩
  have hz : ((0:ℂ),p.2) ∈ box K := ⟨mem_closedBall_self (by norm_num),hp.2⟩
  have h := hC.norm_sub_le hx hz
  simpa only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_zero,sub_self,norm_zero,he,
    max_eq_left (sq_nonneg t)] using h

def Quadratic (K : ℝ) (F : ℝ × ℂ × ℂ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ parameters K, ∀ t ∈ Icc (0:ℝ) (1/2),
    ‖F (t,p) - F (0,p)‖ ≤ C*t^2

theorem near_quadratic (n : ℕ) (K : ℝ) : Quadratic K (nearAmplitude n) := by
  obtain ⟨C,hC,he⟩ := limit_slope (near_smooth n K)
  refine ⟨C,hC,fun p hp t ht => ?_⟩
  simpa only [nearG,nearAmplitude,Complex.ofReal_zero,mul_zero,zero_pow (by decide : 2 ≠ 0)]
    using he p hp t ht

theorem far_quadratic (n : ℕ) (K : ℝ) : Quadratic K (farAmplitude n) := by
  obtain ⟨C,hC,he⟩ := limit_slope (far_smooth n K)
  refine ⟨C,hC,fun p hp t ht => ?_⟩
  simpa only [farG,farAmplitude,Complex.ofReal_zero,mul_zero,zero_pow (by decide : 2 ≠ 0)]
    using he p hp t ht

end CLRT.Sector
