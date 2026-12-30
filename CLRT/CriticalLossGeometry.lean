module

public import CLRT.CriticalLossDefs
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

/-- Lower phase bound for the retained loss kernels of `eq:ABC`. -/
theorem lossPhase_lower (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (i : ℕ)
    (hσ : σ ∈ Icc (-1:ℝ) 1) (hR : knownCritical n α 0 ≤ R)
    (hv : Real.sqrt v ≤ 1/256) (p : LossBase (n+2))
    (hP : R ≤ colSq p.1.2/2) (hX : colSq p.1.1 ≤ 16*colSq p.1.2)
    (ht : p.2.1 ∈ Icc (0:ℝ) 1) (hr : p.2.2 ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) v) :
    colSq p.1.2/4 ≤ lossPhase n α i σ (p.1,x,p.2) := by
  have hq : 0 ≤ colSq p.1.2 := by unfold colSq; positivity
  have hx' := (Real.sqrt_le_sqrt hx.2).trans hv
  have hx₁ : x ≤ 1 := by
    nlinarith [Real.sq_sqrt hx.1,Real.sqrt_nonneg x]
  have ha := (abs_le.mp (lossPhase_approx n hα i hσ (p.1,x,p.2) ⟨hx.1,hx₁⟩ ht hr)).1
  have he : 0 ≤ colSq p.1.2 + colSq p.1.1 + knownCritical n α 0 := by
    have := critical_positive n hα 0
    unfold colSq
    positivity
  have h := mul_le_mul_of_nonneg_right hx' he
  dsimp only at ha
  linarith only [ha,h,hR,hP,hX,hq]

private theorem exp_loss_kept {u X P : ℝ} (hq : 0 ≤ q) (hX : 0 ≤ X)
    (hη : η ∈ Ioc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) (1+η/8))
    (hx : x ∈ Icc (0:ℝ) (Real.exp (-η*(q/2)))) (hP : P ≤ q/2 + 36*q*Real.sqrt x) :
    x^((1:ℝ)/4)*Real.exp (u*P) ≤ Real.exp (288/η) * Real.exp ((1-η/8)*(X+q)/2) := by
  have hm : q * Real.sqrt x ≤ 4/η := by
    have h := Real.sqrt_le_sqrt hx.2
    rw [← Real.exp_half,show -η*(q/2)/2 = -(η*q/4) by ring, Real.exp_neg] at h
    refine (mul_le_mul_of_nonneg_left h hq).trans ?_
    rw [← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hη.1]
    linarith [Real.add_one_le_exp (η*q/4)]
  have hu' : u*P ≤ (1+η/8)*(q/2) + 288/η := by
    have ha : u ≤ 2 := by linarith [hu.2,hη.2]
    have he : 0 ≤ q * Real.sqrt x := by positivity
    linarith only [mul_le_mul_of_nonneg_left hP hu.1, mul_le_mul_of_nonneg_right hu.2 hq,
      mul_le_mul_of_nonneg_right ha he,hm, show 288/η = 72*(4/η) by ring]
  refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx.1 hx.2
    (by norm_num : (0:ℝ) ≤ 1/4)) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_mul,← Real.exp_add,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith only [hu',mul_nonneg (by linarith [hη.2] : 0 ≤ 1-η/8) hX]

/-- Exponential margin outside the retained data in `sec:logproof`. -/
theorem loss_exp_out {u X P : ℝ} (hq : 0 ≤ q) (hX : 0 ≤ X) (hc : 0 ≤ c)
    (hR : c ≤ R) (hη : η ∈ Ioc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) (1+η/8))
    (h : ¬ (R ≤ q/2 ∧ X ≤ 16*q)) (hP : P ≤ q/2+(q+X+c)/128) :
    Real.exp (u*P) ≤ Real.exp (2*R+c+288/η) * Real.exp ((1-η/8)*(X+q)/2) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hu' : u ≤ 2 := by linarith [hu.2,hη.2]
  have hb := mul_le_mul hP hu' hu.1 (by positivity)
  have h₁ := mul_le_mul_of_nonneg_right (show 7/8 ≤ 1-η/8 by linarith [hη.2]) (add_nonneg hX hq)
  have h₂ : 0 ≤ 288/η := div_nonneg (by norm_num) hη.1.le
  by_cases h' : R ≤ q/2
  · linarith [lt_of_not_ge (fun hh => h ⟨h',hh⟩)]
  · linarith

theorem loss_exp_le {u : ℝ} (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (i : ℕ)
    (hσ : σ ∈ Icc (-1:ℝ) 1) (hη : η ∈ Ioc (0:ℝ) 1)
    (hR : knownCritical n α 0 ≤ R) (hv : Real.sqrt v ≤ 1/256)
    (hu : u ∈ Icc (0:ℝ) (1+η/8)) (p : LossBase (n+2))
    (ht : p.2.1 ∈ Icc (0:ℝ) 1) (hr : p.2.2 ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Icc (0:ℝ) v) (hcut : x ≤ lossCut v η R p) :
    x^((1:ℝ)/4) * Real.exp (u * max (lossPhase n α i σ (p.1,x,p.2)) (colSq p.1.2/2)) ≤
      Real.exp (2*R+knownCritical n α 0+288/η) *
        Real.exp ((1-η/8)*(colSq p.1.1+colSq p.1.2)/2) := by
  have hq : 0 ≤ colSq p.1.2 := by unfold colSq; positivity
  have hX : 0 ≤ colSq p.1.1 := by unfold colSq; positivity
  have hc := (critical_positive n hα 0).le
  have hx' := (Real.sqrt_le_sqrt hx.2).trans hv
  have hx₁ : x ≤ 1 := by
    nlinarith [Real.sq_sqrt hx.1,Real.sqrt_nonneg x]
  have ha := (abs_le.mp (lossPhase_approx n hα i hσ (p.1,x,p.2) ⟨hx.1,hx₁⟩ ht hr)).2
  dsimp only at ha
  unfold lossCut at hcut
  split at hcut
  · rename_i h
    refine (exp_loss_kept hq hX hη hu ⟨hx.1,hcut⟩ ?_).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le)
    have hE : colSq p.1.2+colSq p.1.1+knownCritical n α 0 ≤ 18*colSq p.1.2 :=
      by linarith [h.1,h.2]
    exact max_le (by linarith [mul_le_mul_of_nonneg_right hE (Real.sqrt_nonneg x)])
      (le_add_of_nonneg_right (by positivity))
  · rename_i h
    refine (mul_le_of_le_one_left (Real.exp_pos _).le
      (Real.rpow_le_one hx.1 hx₁ (by norm_num : (0:ℝ) ≤ 1/4))).trans
      (loss_exp_out hq hX hc hR hη hu h ?_)
    refine max_le ?_ (le_add_of_nonneg_right (by positivity))
    linarith [mul_le_mul_of_nonneg_right hx'
      (show 0 ≤ colSq p.1.2+colSq p.1.1+knownCritical n α 0 by positivity)]

end CLRT.ABC

