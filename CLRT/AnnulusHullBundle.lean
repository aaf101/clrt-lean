module

public import CLRT.AnnulusHullSlope
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Summing radial mixtures in Appendix F, `sec:rapid`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace CLRT.Annulus
open Finset (range)
variable {J : ℕ}

open MeasureTheory Real Rates FirstOrder
open Conditional (gaussian)
variable {n : ℕ} {B : ℝ} {S : Finset ℝ} {f : ℝ → ℕ → ℝ → ℝ}
  {U : ℕ → ℝ → ℝ} {g : ℝ → ℝ}

/-- The finite mixture of `sec:rapid`, F.4, before averaging over Gaussian
increments in the second column. Use g=0 when no quadratic term is needed. -/
def bundle (J : ℕ) (S : Finset ℝ) (f : ℝ → ℕ → ℝ → ℝ) (B : ℝ) (g : ℝ → ℝ)
    (p : Columns (n+2)) :=
  (∑ a ∈ S, tilted a (fun r => clipped J (f a) B (r/B)) p) + quadratic g p

theorem Profiles.bundle_average (h : Profiles J S f U) (hB : 1 ≤ B)
    (hg : RadialWeight g) (p : Columns (n+2)) :
    average (bundle J S f B g) p =
    (∑ a ∈ S, average (tilted a (fun r => clipped J (f a) B (r/B))) p) +
    average (quadratic g) p := by
  let W := fun a r => clipped J (f a) B (r/B)
  have hi (a : ℝ) (ha : a ∈ S) :
      Integrable (fun Z => tilted a (W a) (p.1,p.2+Z)) (gaussian 0) :=
    Integrable.of_bound (((tilted_symmetric (h.radial a ha hB).meas a).meas.comp
      (measurable_const.prodMk (measurable_const.add measurable_id))).aestronglyMeasurable)
      _ (ae_of_all _ fun Z => (tilted_sliced a (h.radial a ha hB) p.1).choose_spec (p.2+Z))
  have hg' : Integrable (fun Z => quadratic g (p.1,p.2+Z)) (gaussian 0) :=
    Integrable.of_bound (((quadratic_symmetric hg.meas).meas.comp
      (measurable_const.prodMk (measurable_const.add measurable_id))).aestronglyMeasurable)
      _ (ae_of_all _ fun Z => (quadratic_sliced hg p.1).choose_spec (p.2+Z))
  unfold average bundle
  rw [integral_add (integrable_finsetSum _ hi) hg',integral_finsetSum _ hi]


theorem Profiles.reduced_bundle (h : Profiles J S f U) (hB : 1 ≤ B)
    (hg : RadialWeight g) (n : ℕ) (t y d : ℝ) :
    reduced (n:=n) (bundle J S f B g) t y d =
    (∑ a ∈ S, reduced (n:=n) (tilted a (fun r => clipped J (f a) B (r/B))) t y d) +
    reduced (n:=n) (quadratic g) t y d :=
  h.bundle_average hB hg _

theorem Profiles.bundle_symmetric (h : Profiles J S f U) (hB : 1 ≤ B)
    (hg : RadialWeight g) (n : ℕ) : SymmetricKernel (bundle (n:=n) J S f B g) := by
  let W := fun a r => clipped J (f a) B (r/B)
  have hm (a : ℝ) (ha : a ∈ S) :
      SymmetricKernel (tilted (k:=n+2) a (W a)) := tilted_symmetric (h.radial a ha hB).meas a
  have hq := quadratic_symmetric (k:=n+2) hg.meas
  refine ⟨(Finset.measurable_sum _ fun a ha => (hm a ha).meas).add hq.meas,?_,?_⟩
  · intro A T
    exact congrArg₂ (·+·) (Finset.sum_congr rfl (fun a ha => (hm a ha).neg A T)) (hq.neg A T)
  intro H A T
  exact congrArg₂ (·+·) (Finset.sum_congr rfl (fun a ha => (hm a ha).orth H A T)) (hq.orth H A T)

theorem Profiles.bundle_monotone (h : Profiles J S f U) (hB : 1 ≤ B)
    (hg : RadialWeight g) (n : ℕ) (t : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    MonotoneOn (fun y => reduced (n:=n) (bundle J S f B g) t y d) (Ici 0) := by
  intro y hy r hr hyr
  dsimp only
  rw [h.reduced_bundle hB hg,h.reduced_bundle hB hg]
  exact add_le_add (Finset.sum_le_sum fun a ha =>
    monotone_L (n:=n) (h.radial a ha hB) a t d hy hr hyr)
    (monotone_Q (n:=n) hg t hd hy hr hyr)


/-- `sec:rapid`, F.4. One selected shift supplies a common lower slope,
and all remaining terms are nondecreasing. -/
theorem Profiles.central_gap (h : Profiles J S f U) (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ B : ℝ in atTop, ∀ g : ℝ → ℝ, RadialWeight g →
      ∀ t ∈ Icc (5*B/4) (7*B/4), ∀ y r d : ℝ, 0 ≤ y → y ≤ r → 0 ≤ d →
        c*(r-y) ≤ reduced (n:=n) (bundle J S f B g) t r d -
          reduced (n:=n) (bundle J S f B g) t y d := by
  obtain ⟨a,ha⟩ := h.nonempty
  obtain ⟨c,hc,h₁⟩ := h.shift_gap a ha n
  refine ⟨c,hc,?_⟩
  filter_upwards [h₁,eventually_ge_atTop (1:ℝ)] with B hgap hB g hg t ht y r d hy hyr hd
  rw [h.reduced_bundle hB hg,h.reduced_bundle hB hg,add_sub_add_comm,← Finset.sum_sub_distrib]
  apply le_add_of_le_of_nonneg _ (sub_nonneg.mpr
    (monotone_Q (n:=n) hg t hd hy (hy.trans hyr) hyr))
  exact (hgap t ht y r d hy hyr).trans (Finset.single_le_sum (fun b hb => sub_nonneg.mpr
    (monotone_L (n:=n) (h.radial b hb hB) b t d hy (hy.trans hyr) hyr)) ha)

theorem Profiles.bundle_gain (h : Profiles J S f U) (hB : 1 ≤ B) (hg : RadialWeight g)
    {C : Coordinates} {α : ℝ} {hα : α ∈ Ioo (0:ℝ) 1} {ψ : Test (Columns (n+2))}
    (hψ : feasible C n hα ψ) :
    NonnegativeGain ψ (clrtLevel n hα).1 (average (bundle J S f B g)) := by
  let W := fun a r => clipped J (f a) B (r/B)
  let φ := (clrtLevel n hα).1
  let H := fun a p => delta ψ φ p * average (tilted a (W a)) p
  let Q := fun p => delta ψ φ p * average (quadratic g) p
  have hw (a : ℝ) (ha : a ∈ S) := weighted_comparisons hψ (h.radial a ha hB) hg a
  have hi (a : ℝ) (ha : a ∈ S) : Integrable (H a) (reference (n+2)) := (hw a ha).1.1
  obtain ⟨b,hb⟩ := h.nonempty
  have hq : Integrable Q (reference (n+2)) := (hw b hb).2.1
  have he : (fun p => delta ψ φ p * average (bundle J S f B g) p) =
      (fun p => (∑ a ∈ S, H a p) + Q p) := by
    ext p
    rw [h.bundle_average hB hg,mul_add,Finset.mul_sum]
  change Integrable (fun p => delta ψ φ p * average (bundle J S f B g) p) _ ∧
    0 ≤ ∫ p, delta ψ φ p * average (bundle J S f B g) p ∂reference (n+2)
  rw [he,integral_add (integrable_finsetSum _ hi) hq,integral_finsetSum _ hi]
  exact ⟨(integrable_finsetSum _ hi).add hq,
    add_nonneg (Finset.sum_nonneg fun a ha => (hw a ha).1.2) (hw b hb).2.2⟩

end CLRT.Annulus
