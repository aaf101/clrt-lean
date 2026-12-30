module

public import CLRT.BoundaryBoxes
public import CLRT.BoundedKernel
public import CLRT.BoundaryCosineLimit

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology

namespace CLRT
open Scale

variable {τ C ξ α : ℝ} {P : ProbabilityMeasure Quadrant} {μ : ℕ → FinitePrior Alt}

private theorem mix_limit (n : ℕ) (hτ : 0 < τ) (hb : ∀ j, Z τ (μ j) ≤ C)
    (hl : Tendsto (prior ∘ μ) atTop (𝓝 P))
    (hi : (∫⁻ x, ENNReal.ofReal (G τ x) ∂(P : Measure Quadrant)) ≤ ENNReal.ofReal C)
    {p : Data} (hq : 0 < p.1.1) (hd : 0 < p.2) :
    Tendsto (fun y : ℕ × Data => mixAt n (μ y.1) y.2)
      (atTop ×ˢ 𝓝 p) (𝓝 (∫ x, extKernel n p x ∂(P : Measure Quadrant))) :=
  local_mixture n μ hq hd (extKernel_joint n hτ hb hl hi hq)

/-- Appendix B.2, `sec:escape`. Constancy on the allowed part of the
CLRT boundary follows from the actual dual objective and a bounded limit. -/
theorem rim_constant (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (hξ : 0 ≤ ξ) (hτ : 0 < τ) (hb : ∀ j, Z τ (μ j) ≤ C)
    (hl : Tendsto (prior ∘ μ) atTop (𝓝 P))
    (hi : (∫⁻ x, ENNReal.ofReal (G τ x) ∂(P : Measure Quadrant)) ≤ ENNReal.ofReal C)
    (hzero : Tendsto (fun j => dualRatio n hα ξ τ (μ j)) atTop (𝓝 0))
    {q r v : ℝ} (hr : r^2 < q-ξ) (hr₀ : 0 ≤ r) (hv : v^2 < q-ξ) (hv₀ : 0 ≤ v) :
    let c := knownCritical n α q
    (∫ x, extKernel n (rim q c r) x ∂(P : Measure Quadrant)) =
      ∫ x, extKernel n (rim q c v) x ∂(P : Measure Quadrant) := by
  intro c
  have hc := critical_positive n hα q
  have hq : 0 < q := by nlinarith
  have hr' := mix_limit n hτ hb hl hi (p := rim q c r) hq (rim_d hc (by linarith))
  have hv' := mix_limit n hτ hb hl hi (p := rim q c v) hq (rim_d hc (by linarith))
  exact le_antisymm (rim_order n hα hξ hr hr₀ hv hv₀ hb hzero hr' hv')
    (rim_order n hα hξ hv hv₀ hr hr₀ hb hzero hv' hr')

private theorem kernel_rim (n : ℕ) (q c r : ℝ) (x : Quadrant) :
    extKernel n (rim q c r) x =
      boundaryB (n+2) x.1 x.2 (q+c-r^2) (Real.sqrt c*r) q := by
  change boundaryB (n+2) x.1 x.2 (xx (rim q c r)) (Real.sqrt c*r) q = _
  rw [rim_xx]

/-- Appendix B.2. Every bounded limit of a vanishing sequence satisfies
the identity excluded by `lem:exact` on the whole interval q > ξ. -/
theorem Tzero_of_vanishing (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (hξ : 0 ≤ ξ) (hτ : 0 < τ) (hb : ∀ j, Z τ (μ j) ≤ C)
    (hl : Tendsto (prior ∘ μ) atTop (𝓝 P))
    (hi : (∫⁻ x, ENNReal.ofReal (G τ x) ∂(P : Measure Quadrant)) ≤ ENNReal.ofReal C)
    (hzero : Tendsto (fun j => dualRatio n hα ξ τ (μ j)) atTop (𝓝 0))
    {q : ℝ} (hq : ξ < q) :
    Tzero n P (knownCritical n α q) (q + knownCritical n α q) = 0 := by
  let c := knownCritical n α q
  apply Tzero_of_boundary n hτ hi hξ hq (critical_positive n hα q)
  intro r hr₀ hr
  have he := rim_constant n hα hξ hτ hb hl hi hzero hr hr₀.le
    (v := 0) (by simpa using sub_pos.mpr hq) le_rfl
  have hd : (∫ x, extKernel n (rim q c r) x - extKernel n (rim q c 0) x
      ∂(P : Measure Quadrant)) = 0 := by
    rw [integral_sub (extKernel_integrable n hτ hi _) (extKernel_integrable n hτ hi _)]
    exact sub_eq_zero.mpr he
  simpa only [kernel_rim, mul_zero, zero_pow (by decide : 2 ≠ 0), sub_zero] using hd

/-- The probability-measure case of `lem:exact`. In the bounded
subsequence argument only this case and only tail intervals are needed. -/
def ExactForProbabilities (n : ℕ) (α : ℝ) : Prop :=
  ∀ (P : ProbabilityMeasure Quadrant) ⦃τ C : ℝ⦄,
    0 < τ → (∫⁻ x, ENNReal.ofReal (G τ x) ∂(P : Measure Quadrant)) ≤ ENNReal.ofReal C →
    ∀ ⦃a b : ℝ⦄, 0 ≤ a → a < b → ∃ q ∈ Ioo a b,
      Tzero n P (knownCritical n α q) (q + knownCritical n α q) ≠ 0

/-- The escape assertion of Appendix B.2, `sec:escape`, given the
continuation lemma from Appendix B.1. No compactness, kernel convergence,
balance, or angular representation hypotheses remain. -/
theorem escape_of_exact (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (hξ : 0 ≤ ξ) (hτ : 0 < τ) (he : ExactForProbabilities n α)
    (hzero : Tendsto (fun j => dualRatio n hα ξ τ (μ j)) atTop (𝓝 0)) :
    Escapes τ μ := by
  by_contra h
  obtain ⟨B,P',j,_,hj,hb,hl,hi⟩ := nonescape_limit hτ h
  obtain ⟨q,hq,hne⟩ := he P' hτ hi hξ (lt_add_one ξ)
  exact hne (Tzero_of_vanishing n hα hξ hτ (μ := μ ∘ j) hb hl hi
    (hzero.comp hj.tendsto_atTop) hq.1)

end CLRT
