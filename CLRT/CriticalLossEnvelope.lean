module

public import CLRT.CriticalLossMeasurable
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

/-- The uncentered left limit and the two discarded terms in `sec:rapid`.
On the latter terms the integrable bound is uniform in a complex neighborhood of one. -/
structure LossBounds (f : LossBase k → ℂ → ℝ → ℂ) (s : ℂ → ℂ)
    (v η R K : ℝ) (z : ℂ) : Prop where
  base : ∀ p, p.2.1 ∈ Icc (0:ℝ) 1 → p.2.2 ∈ Icc (0:ℝ) 1 →
    ‖f p z 0‖ ≤ lossEnvelope K z.re p
  left : ∀ p, p.2.1 ∈ Icc (0:ℝ) 1 → p.2.2 ∈ Icc (0:ℝ) 1 →
    ∀ x ∈ Ioc (0:ℝ) v, ‖lossDiff s f z (p,x)‖ ≤ lossEnvelope K z.re p * x^(-(7:ℝ)/8)
  outer : ∀ p, p.2.1 ∈ Icc (0:ℝ) 1 → p.2.2 ∈ Icc (0:ℝ) 1 →
    ¬ (R ≤ colSq p.1.2/2 ∧ colSq p.1.1 ≤ 16*colSq p.1.2) →
    ‖(v:ℂ)^(s z+1)*f p z 0‖ ≤ lossEnvelope (v⁻¹*K) (1-η/8) p
  small : ∀ p, p.2.1 ∈ Icc (0:ℝ) 1 → p.2.2 ∈ Icc (0:ℝ) 1 →
    ∀ x ∈ Ioc (0:ℝ) (lossCut v η R p),
      ‖lossDiff s f z (p,x)‖ ≤ lossEnvelope K (1-η/8) p * x^(-(7:ℝ)/8)

private theorem exponent_saving (hη : η ∈ Ioc (0:ℝ) 1)
    (hz : LossNear U s η z) (hc : 0 ≤ c) (hR : c ≤ R) (X q P : ℝ)
    (hp : P ≤ (X+q+c)/2) :
    Real.exp (z.re*P) ≤ Real.exp (2*R+c+288/η) * Real.exp (z.re*(X+q)/2) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hu : 0 ≤ z.re := by linarith [hz.2.1]
  have ha : z.re ≤ 2 := by linarith [hz.2.2.1,hη.2]
  linarith [mul_le_mul_of_nonneg_left hp hu, mul_le_mul_of_nonneg_right ha hc,
    div_nonneg (by norm_num : (0:ℝ) ≤ 288) hη.1.le]

private theorem centered_bound {H L B : ℝ} {f : LossBase k → ℂ → ℝ → ℂ}
    {p : LossBase k} (hz : LossNear U s η z) (hx : x ∈ Ioc (0:ℝ) 1)
    (hK : 0 ≤ H)
    (h : ‖f p z x - f p z 0‖ ≤ H * Real.sqrt x * Real.exp L)
    (he : x^((1:ℝ)/4) * Real.exp L ≤ B) :
    ‖lossDiff s f z (p,x)‖ ≤ H*B*x^(-(7:ℝ)/8) := by
  have hp : x^(s z).re * Real.sqrt x ≤ x^(-(7:ℝ)/8) * x^((1:ℝ)/4) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add hx.1,← Real.rpow_add hx.1]
    exact Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2 (by linarith [hz.2.2.2.2])
  unfold lossDiff
  dsimp only
  rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hx.1]
  refine (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hx.1.le _)).trans ?_
  calc
    _ = H * (x^(s z).re * Real.sqrt x) * Real.exp L := by ring
    _ ≤ H * (x^(-(7:ℝ)/8) * x^((1:ℝ)/4)) * Real.exp L :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hK) (Real.exp_pos _).le
    _ = H * (x^((1:ℝ)/4) * Real.exp L) * x^(-(7:ℝ)/8) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hK)
      (Real.rpow_nonneg hx.1.le _)

theorem critical_loss_envelope (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (ψ : Test (Columns (n+2))) (i : ℕ) (hσ : σ ∈ Icc (-1:ℝ) 1)
    (h : CriticalBranch U s) (hw : Solution U F s w 1 D ν ε)
    (hd : D ∈ Ioo (0:ℝ) 1) (hν : 0 < ν) (hv : 0 < v) (he : v*(1+Real.exp ε)<1)
    (hη : η ∈ Ioc (0:ℝ) 1) (hR : knownCritical n α 0 ≤ R)
    (hv' : Real.sqrt v ≤ 1/256) (hcut : Real.exp (-η*R) ≤ v) (hr : ∀ z ∈ U, D < z.re) :
    ∃ K : ℝ, 0 < K ∧ ∀ z, LossNear U s η z →
      LossBounds (lossAngle n hα ψ (fun z => Ji s w ν D z i) i σ) s v η R K z := by
  have hv₁ : v ≤ 1 := by nlinarith [Real.sq_sqrt hv.le,Real.sqrt_nonneg v]
  obtain ⟨K,hK,hk⟩ := critical_loss_bound n hα ψ i hσ h hw hd hν ⟨hv,hv₁⟩ he
  have hc := (critical_positive n hα 0).le
  refine ⟨K*Real.exp (2*R+knownCritical n α 0+288/η),by positivity,?_⟩
  intro z hz
  have hu : z.re ∈ Icc (0:ℝ) (1+η/8) := ⟨by linarith [hz.2.1],hz.2.2.1⟩
  have hb := hk z hz.1 (hr z hz.1) hz.2.1 hz.2.2.2.1
  have hq (p : LossBase (n+2)) : 0 ≤ colSq p.1.2 := by unfold colSq; positivity
  have hX (p : LossBase (n+2)) : 0 ≤ colSq p.1.1 := by unfold colSq; positivity
  have h₀ (p : LossBase (n+2)) (ht : p.2.1 ∈ Icc (0:ℝ) 1) (ha : p.2.2 ∈ Icc (0:ℝ) 1) :=
    (hb p ht ha 0 ⟨le_rfl,hv.le⟩).1
  constructor
  · intro p ht ha
    have h' := h₀ p ht ha
    rw [lossPhase_zero] at h'
    have hs := exponent_saving hη hz hc hR (colSq p.1.1) (colSq p.1.2) (colSq p.1.2/2)
      (by linarith [hX p])
    refine h'.trans ((mul_le_mul_of_nonneg_left hs (by unfold colSq; positivity)).trans_eq ?_)
    unfold lossEnvelope
    ring
  · intro p ht ha x hx
    have hx' : x ∈ Ioc (0:ℝ) 1 := ⟨hx.1,hx.2.trans hv₁⟩
    have hp := (lossPhase_mem n hα i hσ (p.1,x,p.2) (Ioc_subset_Icc_self hx') ht ha).2
    have hs := exponent_saving hη hz hc hR (colSq p.1.1) (colSq p.1.2) _
      (max_le hp (show colSq p.1.2/2 ≤ _ by linarith [hX p]))
    have ht' := (mul_le_of_le_one_left (Real.exp_pos _).le
      (Real.rpow_le_one hx.1.le hx'.2 (by norm_num : (0:ℝ) ≤ 1/4))).trans hs
    refine (centered_bound hz hx' (by unfold colSq; positivity)
      (hb p ht ha x (Ioc_subset_Icc_self hx)).2 ht').trans_eq ?_
    unfold lossEnvelope
    ring
  · intro p ht ha hp
    have h' := h₀ p ht ha
    rw [lossPhase_zero] at h'
    have hs := loss_exp_out (hq p) (hX p) hc hR hη hu hp
      (le_add_of_nonneg_right (by have := hq p; have := hX p; positivity))
    have hvz : ‖(v:ℂ)^(s z+1)‖ ≤ v⁻¹ := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hv,← Real.rpow_neg_one,Complex.add_re,
        Complex.one_re]
      exact Real.rpow_le_rpow_of_exponent_ge hv hv₁ (by linarith [hz.2.2.2.2])
    rw [norm_mul]
    refine (mul_le_mul hvz (h'.trans (mul_le_mul_of_nonneg_left hs
      (by unfold colSq; positivity))) (norm_nonneg _) (by positivity)).trans_eq ?_
    unfold lossEnvelope
    ring
  · intro p ht ha x hx
    have hx' : x ∈ Icc (0:ℝ) v := ⟨hx.1.le,hx.2.trans (lossCut_mem hv hη.1 hcut p).2⟩
    have hs := loss_exp_le n hα i hσ hη hR hv' hu p ht ha hx' hx.2
    refine (centered_bound hz ⟨hx.1,hx'.2.trans hv₁⟩ (by unfold colSq; positivity)
      (hb p ht ha x hx').2 hs).trans_eq ?_
    unfold lossEnvelope
    ring

end CLRT.ABC

