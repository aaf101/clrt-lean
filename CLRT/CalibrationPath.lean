module

public import CLRT.TransformAnalytic
public import CLRT.NegativeEndpoint
public import CLRT.RimLimit

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
namespace CLRT
open Scale

/-- The square-root pair on the positive branch of `lem:exact`. -/
def rootPair (n : ℕ) (α q : ℝ) : ℂ × ℂ :=
  (Real.sqrt (knownCritical n α q), Real.sqrt (q + knownCritical n α q))

theorem rootPair_continuous (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) :
    Continuous (rootPair n α) := by
  have hc := critical_continuous n hα
  unfold rootPair
  fun_prop

theorem rootPair_recovers (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    {q : ℝ} (hq : 0 ≤ q) :
    ((rootPair n α q).2.re)^2 - ((rootPair n α q).1.re)^2 = q := by
  have hc := (critical_positive n hα q).le
  simp only [rootPair, Complex.ofReal_re, Real.sq_sqrt (add_nonneg hq hc),
    Real.sq_sqrt hc, add_sub_cancel_right]

/-- `lem:exact`. An interval of calibrated zeros propagates to
every point of a connected regular continuation of that interval. -/
theorem zeros_on_branch (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    {P : ProbabilityMeasure Quadrant} {τ C : ℝ} (hτ : 0 < τ)
    (hi : (∫⁻ x, ENNReal.ofReal (G τ x) ∂(P : Measure Quadrant)) ≤ ENNReal.ofReal C)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (he : ∀ q ∈ Ioo a b, Tzero n P (knownCritical n α q) (q + knownCritical n α q) = 0)
    {S : Set (ℂ × ℂ)} (hs : IsPreconnected S) (hg : LocalGraphs S)
    (hm : MapsTo (rootPair n α) (Ioo a b) S) :
    ∀ y ∈ S, Tcomplex n P y.1 y.2 = 0 := by
  classical
  obtain ⟨q,hq⟩ := nonempty_Ioo.mpr hab
  let p : S := ⟨rootPair n α q,hm hq⟩
  let f (x : ℝ) : S := if h : x ∈ Ioo a b then ⟨rootPair n α x,hm h⟩ else p
  have hsub : ∀ᶠ x in 𝓝[≠] q, x ∈ Ioo a b :=
    mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hq)
  have hf (x : ℝ) (hx : x ∈ Ioo a b) : (f x).val = rootPair n α x := by
    simp only [f, dite_eq_left hx]
  have ht : Tendsto f (𝓝[≠] q) (𝓝[≠] p) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · apply tendsto_subtype_rng.mpr
      exact (((rootPair_continuous n hα).tendsto q).mono_left nhdsWithin_le_nhds).congr'
        (hsub.mono fun x hx => (hf x hx).symm)
    filter_upwards [hsub, eventually_mem_nhdsWithin] with x hx hne
    intro h
    have hz : rootPair n α x = rootPair n α q := (hf x hx).symm.trans (congrArg Subtype.val h)
    exact hne ((rootPair_recovers n hα (ha.trans hx.1.le)).symm.trans
      (by rw [hz,rootPair_recovers n hα (ha.trans hq.1.le)]))
  apply Tcomplex_continue n hτ hi hs hg p
  apply ht.frequently
  apply Eventually.frequently
  filter_upwards [hsub] with x hx
  rw [hf x hx]
  simp only [rootPair, Tcomplex_real n hτ hi, he x hx, Complex.ofReal_zero]

/-- The geometric continuation step of `lem:exact`, expressed in
square-root coordinates. It concerns the calibration alone. A different
connected graph is allowed for each endpoint. -/
def CalibrationPath (n : ℕ) (α : ℝ) : Prop :=
  ∃ (r : ℕ → ℝ) (w : ℕ → ℂ), Tendsto r atTop atTop ∧
    Tendsto (fun j => ‖w j‖) atTop (𝓝 0) ∧
    Tendsto (fun j => r j * ‖w j‖) atTop (𝓝 0) ∧
    ∀ j, ∃ S : Set (ℂ × ℂ), IsPreconnected S ∧ LocalGraphs S ∧
      MapsTo (rootPair n α) (Ioi 0) S ∧ (r j * Complex.I, w j) ∈ S

/-- Appendix B.1, `lem:exact`. Identity propagation and the endpoint
contradiction given the regular calibration paths. -/
theorem exact_of_calibrationPath (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (hc : CalibrationPath n α) : ExactForProbabilities n α := by
  intro P τ C hτ hi a b ha hab
  by_contra! he
  obtain ⟨r,w,hr,hw,hrw,h⟩ := hc
  refine no_negative_zeros n hτ hi ⟨r,w,hr,hw,hrw,?_⟩
  intro j
  obtain ⟨S,hs,hg,hm,hj⟩ := h j
  have ht : MapsTo (rootPair n α) (Ioo a b) S :=
    fun _ hq => hm (ha.trans_lt hq.1)
  exact zeros_on_branch n hα hτ hi ha hab he hs hg ht _ hj

/-- `lem:positive`. After calibration continuation only the escaping
case needs to be ruled out. The growing scales and exponential
concentration are supplied by the conclusion of Appendix B.3. -/
theorem dual_iff_growing_of_path (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    {ξ τ : ℝ} (hξ : 0 ≤ ξ) (hτ : 0 < τ) (hc : CalibrationPath n α) :
    DualBound n hα ξ τ ↔
      ∀ μ, GrowingScale (0 : Fin (n+2)) τ μ →
        ¬ Tendsto (fun j => dualRatio n hα ξ τ (μ j)) atTop (𝓝 0) := by
  rw [dual_iff_no_limits n hα ξ hτ]
  have he := exact_of_calibrationPath n hα hc
  apply and_iff_right_of_imp
  rintro _ μ ⟨C,P,_,hb,hl,hi⟩ hv
  obtain ⟨q,hq,hne⟩ := he P hτ hi hξ (lt_add_one ξ)
  exact hne (Tzero_of_vanishing n hα hξ hτ hb hl hi hv hq.1)

end CLRT
