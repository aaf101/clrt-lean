module

public import CLRT.SectorReduction
public import CLRT.AngularReduction
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
namespace CLRT.Scale

/-- The contradiction hypothesis at the scales selected in Appendix B.3.
All the properties are for the *same* sequence of finite priors. -/
structure Vanishing (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (ξ τ : ℝ)
    (μ : ℕ → FinitePrior Alt) (A : ℕ → ℝ) : Prop where
  escapes : Escapes τ μ
  ratio : Tendsto (fun j => dualRatio n hα ξ τ (μ j)) atTop (𝓝 0)
  growth : Tendsto A atTop atTop
  positive : ∀ j, 0 < A j
  scale : ∀ j, Z τ (μ j) * Real.exp (A j ^ 2 / (2*τ)) / A j ^ ((n+2)+4) ≤
    N (0 : Fin (n+2)) (A j) (μ j)

variable {n : ℕ} {α : ℝ} {hα : α ∈ Ioo (0:ℝ) 1} {ξ τ : ℝ}
  {μ : ℕ → FinitePrior Alt} {A : ℕ → ℝ}

theorem Vanishing.subseq (h : Vanishing n hα ξ τ μ A) {p : ℕ → ℕ} (hp : StrictMono p) :
    Vanishing n hα ξ τ (μ ∘ p) (A ∘ p) :=
  ⟨fun L => (h.escapes L).comp hp.tendsto_atTop,h.ratio.comp hp.tendsto_atTop,
    h.growth.comp hp.tendsto_atTop,fun j => h.positive (p j),fun j => h.scale (p j)⟩

/-- `lem:positive`. Given the sector remainder, failure of the desired
strict lower bound is equivalent to vanishing at the selected scales. -/
theorem dual_iff_no_vanishing (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (hξ : 0 ≤ ξ) (hτ : 0 < τ) (hs : Sector.Estimate n) :
    DualBound n hα ξ τ ↔ ¬ ∃ μ A, Vanishing n hα ξ τ μ A := by
  constructor
  · rintro hd ⟨μ,A,h⟩
    exact (dual_iff_no_sequence n hα ξ τ).mp hd ⟨μ,h.ratio⟩
  · intro he
    rw [Sector.dual_iff_growing n hα hξ hτ hs]
    intro μ hg hv
    have hx := hg.1
    obtain ⟨_,A,ha,hN,_⟩ := hg
    obtain ⟨p,hp,h⟩ := extraction_of_frequently_atTop
      (((ha.eventually (eventually_gt_atTop 0)).and hN).frequently)
    exact he ⟨μ ∘ p,A ∘ p,fun L => (hx L).comp hp.tendsto_atTop,hv.comp hp.tendsto_atTop,
      ha.comp hp.tendsto_atTop,fun j => (h j).1,fun j => (h j).2⟩


/-- `eq:tiny`, restricted to the real interval needed in Appendix D.
The critical value C is indexed by X = q+c, hence its argument is
A²(1−w). The two signs of the square root give the same integrand. -/
def Tiny (n : ℕ) (C : ℝ → ℝ) (μ : ℕ → FinitePrior Alt) (A : ℕ → ℝ) : Prop :=
  ∃ r δ : ℝ, 0 < r ∧ 0 < δ ∧ ∀ᶠ j in atTop, ∀ w ∈ Icc (0:ℝ) r,
    let c := C (A j ^ 2 * (1-w))
    ∀ z : ℝ, z^2 = w*c →
      ‖Tavg (0 : Fin (n+2)) (A j) (μ j) w c z‖ ≤ Real.exp (-δ * A j ^ 2)

theorem Tiny.subseq {C : ℝ → ℝ} (h : Tiny n C μ A) {p : ℕ → ℕ} (hp : StrictMono p) :
    Tiny n C (μ ∘ p) (A ∘ p) := by
  obtain ⟨r,δ,hr,hd,hb⟩ := h
  exact ⟨r,δ,hr,hd,hp.tendsto_atTop.eventually hb⟩

theorem Tavg_neg {k : ℕ} (i : Fin k) (a : ℝ) (ρ : FinitePrior Alt) (w c z : ℂ) :
    Tavg i a ρ w c (-z) = Tavg i a ρ w c z := by
  unfold Tavg
  apply Finset.sum_congr rfl
  intro x _
  simp only [J,comparison,neg_neg]
  rw [add_comm (sphereEntire k _) (sphereEntire k _)]

end CLRT.Scale
