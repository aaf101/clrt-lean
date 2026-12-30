module

public import CLRT.CriticalLossGeometry
public import CLRT.CriticalLossLag
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology CLRT.Volterra
namespace CLRT.ABC
variable {U : Set ℂ} {s F : ℂ → ℂ} {w : ℂ → ℕ → ℝ → ℂ}
  {ν ε D v t q ξ c d p : ℝ}

variable {n k i : ℕ} {α x η σ R : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}
  {ψ : Test (Columns (n+2))} {z : ℂ}

open FirstOrder

private theorem factor_gap (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (ψ : Test (Columns (n+2))) (i : ℕ) (p : LossBase (n+2)) (hx : x ∈ Icc (0:ℝ) 1) :
    ‖(lossFactor n hα ψ i (p.1,x,p.2) : ℂ) - (lossFactor n hα ψ i (p.1,0,p.2) : ℂ)‖ ≤
      x * ((1+knownCritical n α 0) * (1+colSq p.1.1+colSq p.1.2)^2) := by
  obtain ⟨he,hb⟩ := lossFactor_mem n hα ψ i (p.1,0,p.2) ⟨le_rfl,zero_le_one⟩
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  apply le_trans _ (mul_le_mul_of_nonneg_left hb hx.1)
  by_cases hi : i = 1
  · rw [show lossFactor n hα ψ i (p.1,x,p.2) = lossFactor n hα ψ i (p.1,0,p.2) by
      simp [lossFactor,hi],sub_self,abs_zero]
    exact mul_nonneg hx.1 he
  · rw [show lossFactor n hα ψ i (p.1,x,p.2) - lossFactor n hα ψ i (p.1,0,p.2) =
        -(x*lossFactor n hα ψ i (p.1,0,p.2)) by simp [lossFactor,hi]; ring,
      abs_neg,abs_of_nonneg (mul_nonneg hx.1 he)]

private theorem phase_gap (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (i : ℕ)
    (hσ : σ ∈ Icc (-1:ℝ) 1) (p : LossBase (n+2)) (ht : p.2.1 ∈ Icc (0:ℝ) 1)
    (hr : p.2.2 ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) :
    x + (x+6*|lossPhase n α i σ (p.1,x,p.2)-colSq p.1.2/2|) ≤
      14 * (1+knownCritical n α 0) * (1+colSq p.1.1+colSq p.1.2) * Real.sqrt x := by
  have hq : 0 ≤ colSq p.1.2 := by unfold colSq; positivity
  have hX : 0 ≤ colSq p.1.1 := by unfold colSq; positivity
  have hc := (critical_positive n hα 0).le
  have ha := lossPhase_approx n hα i hσ (p.1,x,p.2) hx ht hr
  dsimp only at ha
  have hx' : x ≤ Real.sqrt x :=
    Real.le_sqrt_of_sq_le (by nlinarith [hx.1,hx.2])
  have he : 2 + 12*(colSq p.1.2+colSq p.1.1+knownCritical n α 0) ≤
      14 * (1+knownCritical n α 0) * (1+colSq p.1.1+colSq p.1.2) := by
    nlinarith [mul_nonneg hc hq,mul_nonneg hc hX]
  linarith only [hx',ha,mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg x)]

/-- The loss difference is of order square root of the angle, with explicit
polynomial and exponential dependence on the data in `sec:logproof`. -/
theorem critical_loss_bound (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (ψ : Test (Columns (n+2))) (i : ℕ) (hσ : σ ∈ Icc (-1:ℝ) 1)
    (h : CriticalBranch U s) (hw : Solution U F s w 1 D ν ε)
    (hd : D ∈ Ioo (0:ℝ) 1) (hν : 0 < ν) (hv : v ∈ Ioc (0:ℝ) 1)
    (he : v*(1+Real.exp ε)<1) :
    let f := lossAngle n hα ψ (fun z => Ji s w ν D z i) i σ
    ∃ K : ℝ, 0 < K ∧ ∀ z ∈ U, D < z.re → 1/2 ≤ z.re → ‖z‖ ≤ 2 →
      ∀ p : LossBase (n+2), p.2.1 ∈ Icc (0:ℝ) 1 → p.2.2 ∈ Icc (0:ℝ) 1 →
      ∀ x ∈ Icc (0:ℝ) v,
        let P := lossPhase n α i σ (p.1,x,p.2)
        let E := K * (1+colSq p.1.1+colSq p.1.2)^3
        ‖f p z x‖ ≤ E * Real.exp (z.re*P) ∧
        ‖f p z x - f p z 0‖ ≤ E * Real.sqrt x * Real.exp (z.re * max P (colSq p.1.2/2)) := by
  obtain ⟨K,hK,hk⟩ := critical_Ji_bound h hw hd hν hv.1 he i
  have hc := (critical_positive n hα 0).le
  intro f
  refine ⟨14*(1+knownCritical n α 0)^2*K,by positivity,?_⟩
  intro z hz hr hu hn p ht hh x hx P E
  have hq : 0 ≤ colSq p.1.2 := by unfold colSq; positivity
  have hX : 0 ≤ colSq p.1.1 := by unfold colSq; positivity
  have hx₁ : x ∈ Icc (0:ℝ) 1 := ⟨hx.1,hx.2.trans hv.2⟩
  have hp := (lossPhase_mem n hα i hσ (p.1,x,p.2) hx₁ ht hh).1
  obtain ⟨ha,hb⟩ := hk z hz hr hu hn P (colSq p.1.2/2) hp (by positivity) x hx
  let B := (1+knownCritical n α 0) * (1+colSq p.1.1+colSq p.1.2)^2
  have hf (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
      ‖(lossFactor n hα ψ i (p.1,y,p.2) : ℂ)‖ ≤ B := by
    obtain ⟨hf',hg'⟩ := lossFactor_mem n hα ψ i (p.1,y,p.2) hy
    rw [Complex.norm_real,Real.norm_of_nonneg hf']
    exact hg'
  dsimp only [f,lossAngle]
  constructor
  · rw [norm_mul]
    refine (mul_le_mul (hf x hx₁) ha (norm_nonneg _) (by unfold B; positivity)).trans ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    have he' : (1:ℝ) ≤ 14*(1+knownCritical n α 0)*(1+colSq p.1.1+colSq p.1.2) :=
      by nlinarith [mul_nonneg hc hX,mul_nonneg hc hq]
    refine (le_mul_of_one_le_right (show 0 ≤ B*K by unfold B; positivity) he').trans_eq ?_
    unfold B E
    ring
  · rw [lossPhase_zero]
    have ha' := ha.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (le_max_left P (colSq p.1.2/2))
        (show 0 ≤ z.re by linarith))) hK.le)
    refine (loss_mul_diff (factor_gap n hα ψ i p hx₁) ha' (hf 0 ⟨le_rfl,zero_le_one⟩) hb).trans ?_
    have hΔ := phase_gap n hα i hσ p ht hh hx₁
    have h' := mul_le_mul_of_nonneg_left hΔ
      (show 0 ≤ B*K*Real.exp (z.re*max P (colSq p.1.2/2)) by unfold B; positivity)
    unfold B E P at *
    linarith only [h']

end CLRT.ABC

