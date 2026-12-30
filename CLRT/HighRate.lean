module

public import CLRT.HighRateAverage
public import CLRT.HighRateArc

/-! Assembly of the invariant and average rates in `thm:rates` (ii). -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
namespace CLRT.High
open Rates FirstOrder

variable {n : ℕ} {α : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}

/-- Discussion of `thm:rates`. The fraction bound is uniform in the
competitor and both means on the sphere. -/
theorem Fisher.fraction (hf : Fisher n hα) :
    ∃ K : ℝ, 0 < K ∧ ∀ C ψ, feasible C n hα ψ → ∀ R : ℝ, 1 ≤ R →
      ∀ a b : ℝ, a^2+b^2 = R^2 → ∀ ε : ℝ, 0 < ε →
        (directions (n+2)).real {u | ε/R^2 ≤
          gain (columnsLaw (a • u) (b • u)) ψ (clrtLevel n hα).1} ≤ K/(ε*R^2) := by
  obtain ⟨K,hK,hb⟩ := hf.I_upper
  refine ⟨K,hK,?_⟩
  intro C ψ hψ R hr a b he ε hε
  have hi (χ : Test (Columns (n+2))) :
      Integrable (fun v => ∫ y, χ.reject y ∂columnsLaw (a • v) (b • v)) (directions (n+2)) := by
    have h := (integrable_const (1:ℝ)).sub (missAt_int χ (a,b))
    simpa only [Pi.sub_def,missAt,sub_sub_cancel] using h
  let φ := (clrtLevel n hα).1
  refine direction_fraction (g := fun u => gain (columnsLaw (a • u) (b • u)) ψ φ)
    ((hi ψ).sub (hi φ)) ((directions_unit 0).mono (fun u hu => feasible_nonneg hψ a b u hu))
    hε (zero_lt_one.trans_le hr) ?_
  obtain ⟨u,hu⟩ := (directions_unit (0 : Fin (n+2))).exists
  obtain ⟨ha,hin,_⟩ := symmetrize hψ
  have h := RotationAverage.average_power (asTest (knownRule n hα) (n+2)) a b u hu
  rw [RotationAverage.average_fixed] at h
  unfold gain φ
  rw [integral_sub (hi ψ) (hi _),← RotationAverage.average_power ψ a b u hu]
  change _ - (∫ v, (∫ y, (asTest (knownRule n hα) (n+2)).reject y
    ∂columnsLaw (a • v) (b • v)) ∂directions (n+2)) ≤ _
  rw [← h]
  exact (le_I ha hin he hu).trans (hb C R hr)

/-- The common witness and the two optimal power gains in `thm:rates` (ii),
together with the corresponding length comparison in `cor:setsrate`.
The arc supremum ranges over tests of the full pair of columns. -/
structure RatesAt (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test Data) (d : ℝ) : Prop where
  witness : Witness n hα ψ d
  rule : ∀ C, Arc.Rule C n hα (asTest ψ (n+2))
  pointwise : ∃ K : ℝ, 0 < K ∧ ∀ C : Coordinates, ∀ R : ℝ, 4 ≤ R →
    ∀ u : Fin (n+2) → ℝ, colSq u = 1 →
      let b := Real.sqrt (R^2-1)
      let g := gain (columnsLaw ((1:ℝ) • u) (b • u)) (asTest ψ (n+2)) (clrtLevel n hα).1
      d/R^4 ≤ g ∧ g ≤ I C n hα R ∧ I C n hα R ≤ K/R^4
  average : ∀ C : Coordinates, ∀ w : ℝ → ℝ, Measurable w → (∀ β, 0 ≤ w β) →
    (∫ β, w β) = 1 → ContinuousAt w C.β₀ → 0 < w C.β₀ →
    ∃ c M : ℝ, 0 < c ∧ 0 < M ∧ ∀ᶠ R : ℝ in atTop,
      let g := fixedWAP C w (asTest ψ (n+2)) R - fixedWAP C w (clrtLevel n hα).1 R
      c/R^5 ≤ g ∧ g ≤ A C n hα w R ∧ A C n hα w R ≤ M/R^5
  arc : ∀ C : Coordinates, ∃ M : ℝ, 0 < M ∧ ∀ᶠ R : ℝ in atTop,
    ∀ u : Fin (n+2) → ℝ, colSq u = 1 → ∀ v : ℝ × ℝ, v.1^2+v.2^2 = 1 →
      let g := Arc.reduction (clrtLevel n hα).1 (asTest ψ (n+2)) R u v
      d/R^5 ≤ g ∧ g ≤ Arc.best C n hα Arc.reduction R u v ∧
        Arc.best C n hα Arc.reduction R u v ≤ M/R^5
  relative : ∀ C : Coordinates, ∀ u : Fin (n+2) → ℝ, colSq u = 1 →
    ∀ v : ℝ × ℝ, v.1^2+v.2^2 = 1 →
      ∃ c M : ℝ, 0 < c ∧ 0 < M ∧ ∀ᶠ R : ℝ in atTop,
        Arc.best C n hα Arc.reduction R u v / Arc.expected (clrtLevel n hα).1 R u v ∈
          Icc (c/R^4) (M/R^4)

/-- Given `eq:fisher` for the constant weight and `eq:reserve`,
one test attains all three lower rates above the threshold. -/
theorem rates_of_inputs (hf : Fisher n hα) (hr : Reserve n hα) :
    ∃ ψ d, RatesAt n hα ψ d := by
  obtain ⟨ψ,d,h⟩ := hr.witness
  refine ⟨ψ,d,h,h.rule,?_,?_,h.arc_rate hf,fun C _ hu _ hv => h.relative_rate hf C hu hv⟩
  · obtain ⟨K,hK,hb⟩ := hf.I_upper
    refine ⟨K,hK,?_⟩
    intro C R hr u hu
    obtain ⟨h₁,h₂⟩ := h.I_lower C hr hu
    exact ⟨h₁,h₂,hb C R (le_trans (by norm_num) hr)⟩
  · intro C w hw hn hi hc hp
    obtain ⟨c,hc',hl⟩ := h.A_lower C hw hn hi hc hp
    obtain ⟨M,hM,hu⟩ := hf.A_upper C hw hn hi hc
    exact ⟨c,M,hc',hM,(hl.and hu).mono fun _ hz => ⟨hz.1.1,hz.1.2,hz.2⟩⟩

end CLRT.High
