module

public import CLRT.ABCLagScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform boundedness and eventual positivity after rescaling in `eq:ABC`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
namespace CLRT.ABC.Lag

variable {X : Type*} [TopologicalSpace X] {K U : Set X} {D P : ℝ}
  {B R : X × ℝ → ℂ} {ω : X → ℂ}

/-- The same integrable envelope bounds the rescaled kernel over
the complete compact set, including all angular arguments. -/
theorem Data.upper (h : Data K D ω B R) :
    ∃ M : ℝ, 0 < M ∧ ∀ P : ℝ, 0 < P → ∀ x ∈ K,
      ‖core D P (ω x) (fun t => B (x,t)) (fun t => R (x,t))‖ ≤ M := by
  rcases K.eq_empty_or_nonempty with h₀ | h₀
  · subst K
    exact ⟨1,zero_lt_one,fun _ _ _ hx => False.elim hx⟩
  obtain ⟨b,hb,hu⟩ := h.envelope h₀
  refine ⟨max 1 (∫ t in Ioi (0:ℝ), b t),zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro P hP x hx
  rw [core_eq h.length hP]
  refine (norm_integral_le_of_norm_le hb ?_).trans (le_max_right _ _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact hu P hP x hx t ht

/-- Compactness upgrades positivity of the leading real integrals to
a common strictly positive lower bound on the normalized amplitudes. -/
theorem Data.lower [FirstCountableTopology X] (h : Data K D ω B R)
    (hU : IsCompact U) (hi : U ⊆ K)
    (hp : ∀ x ∈ U, 0 < (B (x,0)).re ∧ (ω x).im = 0 ∧ (R (x,0)).im = 0) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ P : ℝ in atTop, ∀ x ∈ U,
      b ≤ (core D P (ω x) (fun t => B (x,t)) (fun t => R (x,t))).re := by
  by_contra! he
  have hb (j : ℕ) : ∃ P : ℝ, j ≤ P ∧ ∃ x ∈ U,
      (core D P (ω x) (fun t => B (x,t)) (fun t => R (x,t))).re < 1/((j:ℝ)+1) := by
    obtain ⟨P,hp',hP⟩ := ((he (1/((j:ℝ)+1)) (by positivity)).and_eventually
      (eventually_ge_atTop (j:ℝ))).exists
    exact ⟨P,hP,hp'⟩
  choose P hP x hx ht using hb
  have hP' : Tendsto P atTop atTop := tendsto_atTop_mono hP tendsto_natCast_atTop_atTop
  obtain ⟨y,hy,φ,hφ,hl⟩ := hU.tendsto_subseq hx
  have h₁ := h.limit (fun j => hi (hx (φ j))) (hi hy) hl (hP'.comp hφ.tendsto_atTop)
  have h₂ := leading_pos (h.exponent_pos y (hi hy))
    (h.rate_pos (y,0) ⟨hi hy,left_mem_Icc.mpr h.length.le⟩)
    (hp y hy).1 (hp y hy).2.1 (hp y hy).2.2
  have h₃ : Tendsto (fun j => 1 / ((φ j:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop))
  exact h₂.not_ge (le_of_tendsto_of_tendsto' (Complex.continuous_re.continuousAt.tendsto.comp h₁)
    h₃ (fun j => (ht (φ j)).le))

theorem Data.leading_continuous [FirstCountableTopology X] (h : Data K D ω B R) :
    ContinuousOn (fun x => leading (ω x) (B (x,0)) (R (x,0))) K := by
  rcases K.eq_empty_or_nonempty with h₀ | h₀
  · subst K
    exact continuousOn_empty _
  obtain ⟨b,hb,hu⟩ := h.envelope h₀
  have h₁ : MapsTo (fun x => (x,(0:ℝ))) K (K ×ˢ Icc 0 D) :=
    fun _ hx => ⟨hx,left_mem_Icc.mpr h.length.le⟩
  unfold leading
  refine continuousOn_of_dominated (bound := b) ?_ ?_ hb ?_
  · intro x hx
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · intro x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have h₀ : Tendsto (fun P : ℝ => t/P) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hi : Tendsto (fun P : ℝ => (x,t/P)) atTop (𝓝[K ×ˢ Icc 0 D] (x,0)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds h₀,?_⟩
      filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (t/D)] with P hP hP'
      exact scaled_mem hx hP ht ((div_le_iff₀ h.length).mp hP')
    have hB := (h.coeff (x,0) (h₁ hx)).tendsto.comp hi
    have hR := (h.rate (x,0) (h₁ hx)).tendsto.comp hi
    refine le_of_tendsto (((hB.const_mul ((t:ℂ)^(ω x-1))).mul
      (Complex.continuous_exp.continuousAt.tendsto.comp (hR.mul_const (t:ℂ)).neg)).norm) ?_
    filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (t/D)] with P hP hP'
    have hh := hu P hP x hx t ht
    rw [truncated,indicator_of_mem (show t ∈ Iic (P*D) from (div_le_iff₀ h.length).mp hP')] at hh
    exact hh
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hc : ContinuousOn (fun x => (x,(0:ℝ))) K := continuousOn_id.prodMk continuousOn_const
    exact ((continuousOn_const.cpow (h.exponent.sub continuousOn_const)
      (fun _ _ => Complex.ofReal_mem_slitPlane.mpr ht)).mul (h.coeff.comp hc h₁)).mul
      (Complex.continuous_exp.comp_continuousOn (((h.rate.comp hc h₁).mul continuousOn_const).neg))

/-- Uniform leading integral for both lag kernels in `eq:ABC`. -/
theorem Data.uniform [FirstCountableTopology X] (h : Data K D ω B R) {ε : ℝ}
    (he : 0 < ε) :
    ∀ᶠ P : ℝ in atTop, ∀ x ∈ K, ‖core D P (ω x) (fun t => B (x,t)) (fun t => R (x,t)) -
      leading (ω x) (B (x,0)) (R (x,0))‖ ≤ ε := by
  by_contra! hn
  have hb (j : ℕ) : ∃ P : ℝ, j ≤ P ∧ ∃ x ∈ K,
      ε < ‖core D P (ω x) (fun t => B (x,t)) (fun t => R (x,t)) -
        leading (ω x) (B (x,0)) (R (x,0))‖ := by
    obtain ⟨P,hp,hP⟩ := (hn.and_eventually (eventually_ge_atTop (j:ℝ))).exists
    exact ⟨P,hP,hp⟩
  choose P hP x hx ht using hb
  have hP' : Tendsto P atTop atTop := tendsto_atTop_mono hP tendsto_natCast_atTop_atTop
  obtain ⟨y,hy,φ,hφ,hl⟩ := h.compact.tendsto_subseq hx
  have h₁ := h.limit (fun j => hx (φ j)) hy hl (hP'.comp hφ.tendsto_atTop)
  have h₂ := (h.leading_continuous y hy).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hl,Eventually.of_forall fun j => hx (φ j)⟩)
  have h₃ := (h₁.sub h₂).norm
  rw [sub_self,norm_zero] at h₃
  obtain ⟨j,hj⟩ := (h₃.eventually (gt_mem_nhds he)).exists
  exact (ht (φ j)).not_ge hj.le

end CLRT.ABC.Lag
