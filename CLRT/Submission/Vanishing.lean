module

public import CLRT.ExtendedTV
public import CLRT.TheoremOne
import Mathlib.Tactic.Linarith

/-!
# Power gains at arbitrarily weak first stages

The comparison in `sec:dual` precedes the exponential rescaling. Both infima
below exclude the zero first stage, so a tie at a null point alone does
not suffice. The argument works for every pair of randomized tests
satisfying the weak risk ordering, in particular for any dominator of the CLRT.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
namespace CLRT.Submission

/-- `sec:main`, `sec:dual`. At a fixed false coefficient the unscaled power
gain tends to zero uniformly over both the benchmark and its weak improvements.
Here v denotes the transformed first stage in `eq:experiment`. -/
theorem uniform_gain_at_zero (C : Coordinates) (k : ℕ) {β ε : ℝ}
    (hβ : β ≠ C.β₀) (hε : 0 < ε) :
    let P := structuralLaw C k
    ∀ᶠ v in 𝓝 (0 : Fin k → ℝ), ∀ ψ φ : Test (Columns k),
      WeaklyImproves P (fun p => p.1 = C.β₀) ψ φ →
      power P ψ (β,v) - power P φ (β,v) ∈ Ico (0:ℝ) ε := by
  intro P
  filter_upwards [(Extended.total_variation C k β).eventually
    (gt_mem_nhds (half_pos hε))] with v hv
  intro ψ φ hw
  have he : power P ψ (β,0) = power P φ (β,0) :=
    weaklyImproves_tie _ _ hw (θ₀ := (C.β₀,0)) rfl hβ (by simp [P,structuralLaw])
  have hd (τ : Test (Columns k)) : |power P τ (β,v) - power P τ (β,0)| < ε/2 := by
    simp only [power,P,structuralLaw,smul_zero]
    exact (Extended.power_difference _ _ τ).trans_lt hv
  refine ⟨sub_nonneg.mpr (((weaklyImproves_iff _ _ _ _).mp hw).2 (β,v) hβ),?_⟩
  linarith only [he, (abs_lt.mp (hd ψ)).2, (abs_lt.mp (hd φ)).1]

private theorem infima {X : Type*} [MeasurableSpace X] {n : ℕ}
    (P : ℝ × (Fin (n+1) → ℝ) → Measure X) {β β₀ : ℝ}
    {ψ φ : Test X} (hβ : β ≠ β₀) (hw : WeaklyImproves P (fun p => p.1 = β₀) ψ φ)
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ v in 𝓝 (0 : Fin (n+1) → ℝ),
      power P ψ (β,v) - power P φ (β,v) ∈ Ico (0:ℝ) ε) :
    let g := fun b v => power P ψ (b,v) - power P φ (b,v)
    sInf {x | ∃ v ≠ 0, x = g β v} = 0 ∧
    sInf {x | ∃ b ≠ β₀, ∃ v ≠ 0, x = g b v} = 0 := by
  intro g
  let S := {x | ∃ v ≠ 0, x = g β v}
  let A := {x | ∃ b ≠ β₀, ∃ v ≠ 0, x = g b v}
  have hSA : S ⊆ A := fun _ h => ⟨β,hβ,h⟩
  have ha : 0 ∈ lowerBounds A := by
    rintro _ ⟨b,hb,v,_,rfl⟩
    exact sub_nonneg.mpr (((weaklyImproves_iff _ _ _ _).mp hw).2 (b,v) hb)
  have hs : 0 ∈ lowerBounds S := fun _ h => ha (hSA h)
  obtain ⟨w,hw'⟩ := exists_ne (0 : Fin (n+1) → ℝ)
  have hn : S.Nonempty := ⟨_,w,hw',rfl⟩
  have hz : sInf S ≤ 0 := by
    apply le_of_forall_pos_lt_add
    intro ε hε
    obtain ⟨v,hv,h⟩ := ((show ∀ᶠ v in 𝓝[≠] (0 : Fin (n+1) → ℝ), v ≠ 0 from
      self_mem_nhdsWithin).and ((hu ε hε).filter_mono nhdsWithin_le_nhds)).exists
    rw [zero_add]
    exact (csInf_le ⟨_,hs⟩ ⟨v,hv,rfl⟩).trans_lt h.2
  exact ⟨le_antisymm hz (le_csInf hn fun _ h => hs h),
    le_antisymm ((csInf_le_csInf ⟨_,ha⟩ hn hSA).trans hz)
      (le_csInf (hn.mono hSA) fun _ h => ha h)⟩

/-- `sec:dual`. The infimum of the unscaled gain is zero even at each
fixed false coefficient, with only nonzero first stages allowed. The
second equality takes the infimum over all identified alternatives. -/
theorem identified_gain_infimum (C : Coordinates) (n : ℕ) {β : ℝ} (hβ : β ≠ C.β₀)
    {ψ φ : Test (Columns (n+1))}
    (hw : WeaklyImproves (structuralLaw C (n+1)) (fun p => p.1 = C.β₀) ψ φ) :
    let P := structuralLaw C (n+1)
    let g := fun b v => power P ψ (b,v) - power P φ (b,v)
    sInf {x | ∃ v ≠ 0, x = g β v} = 0 ∧
    sInf {x | ∃ b ≠ C.β₀, ∃ v ≠ 0, x = g b v} = 0 :=
  infima _ hβ hw fun _ hε => (uniform_gain_at_zero C _ hβ hε).mono fun _ h => h ψ φ hw

open Raw

/-- `sec:main`, `sec:dual` on the original sample. The same neighborhood
of π = 0 works for every pair of tests, including tests using the residuals. -/
theorem uniform_gain_on_sample {k l : ℕ} (Ω : Cov) (hΩ : Ω.PosDef)
    (Z : Matrix (Fin (k+l)) (Fin k) ℝ) (hz : Function.Injective Z.mulVec)
    {β β₀ ε : ℝ} (hβ : β ≠ β₀) (hε : 0 < ε) :
    let P := samplingLaw Ω Z
    ∀ᶠ π in 𝓝 (0 : Fin k → ℝ), ∀ ψ φ : Test (Columns (k+l)),
      WeaklyImproves P (fun p => p.1 = β₀) ψ φ →
      power P ψ (β,π) - power P φ (β,π) ∈ Ico (0:ℝ) ε := by
  obtain ⟨C,rfl,hc⟩ := whitening Ω hΩ β₀
  rw [samplingLaw_eq Ω hΩ C hc Z]
  obtain ⟨H,hH⟩ := row_rotation Z hz
  let e := designEquiv Z hz
  have hr := reduction C Z e H hH
  have ht : Tendsto e (𝓝 0) (𝓝 0) := by
    have h : Continuous e := e.toLinearMap.continuous_of_finiteDimensional
    simpa only [map_zero] using h.tendsto 0
  filter_upwards [ht.eventually (uniform_gain_at_zero C k hβ hε)] with π hπ
  intro ψ φ hw
  let null := fun p : ℝ × (Fin k → ℝ) => p.1 = C.β₀
  rw [← hr.power_average ψ (β,π),← hr.power_average φ (β,π)]
  apply hπ
  intro p
  obtain ⟨y,rfl⟩ := hr.onto p
  exact (hr.risk_average null ψ y).le.trans ((hw y).trans (hr.risk_average null φ y).ge)

/-- `sec:dual` for all randomized tests of the original sample. Neither
infimum includes the unidentified case π = 0. -/
theorem identified_gain_infimum_on_sample {n l : ℕ} (Ω : Cov) (hΩ : Ω.PosDef)
    (Z : Matrix (Fin ((n+1)+l)) (Fin (n+1)) ℝ) (hz : Function.Injective Z.mulVec)
    {β β₀ : ℝ} (hβ : β ≠ β₀) {ψ φ : Test (Columns ((n+1)+l))}
    (hw : WeaklyImproves (samplingLaw Ω Z) (fun p => p.1 = β₀) ψ φ) :
    let P := samplingLaw Ω Z
    let g := fun b π => power P ψ (b,π) - power P φ (b,π)
    sInf {x | ∃ π ≠ 0, x = g β π} = 0 ∧
    sInf {x | ∃ b ≠ β₀, ∃ π ≠ 0, x = g b π} = 0 :=
  infima _ hβ hw fun _ hε =>
    (uniform_gain_on_sample Ω hΩ Z hz hβ hε).mono fun _ h => h ψ φ hw

end CLRT.Submission
