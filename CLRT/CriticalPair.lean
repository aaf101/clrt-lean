module

public import CLRT.CriticalSecant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuing the boundary and interior together

In the alternative proof of `sec:rapid`, the interior term vanishes to
first order at one. The boundary term has no such factor. We subtract
the boundary identity at one before dividing through by the increment.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric CLRT.Singularity
namespace CLRT.Critical

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {F : X → ℂ → ℂ} {G : Y → ℂ → ℂ}
    {R : ℂ → ℂ} {x r b M : ℝ}

private theorem inl_meas : MeasurableEmbedding (Sum.inl : X → X ⊕ Y) :=
  ⟨Sum.inl_injective,measurable_inl,fun _ h => h.inl_image⟩

private theorem inr_meas : MeasurableEmbedding (Sum.inr : Y → X ⊕ Y) :=
  ⟨Sum.inr_injective,measurable_inr,fun _ h => h.inr_image⟩

private theorem pair (hr : 0 < r) (hb : 0 < b) (hM : 0 < M)
    (hf : ∀ p, ∃ h P, Control (F p) h P x r b M)
    (hg : ∀ p, ∃ h P, Control (G p) h P x r b M)
    (ha : AnalyticAt ℂ R (x:ℂ))
    (he : ∀ᶠ t : ℝ in 𝓝[<] x, Integrable (fun p => F p t) μ ∧
      Integrable (fun p => G p t) ν ∧ (∫ p, F p t ∂μ) + (∫ p, G p t ∂ν) = R t) :
    ∀ᶠ z in 𝓝 (x:ℂ), Integrable (fun p => F p z) μ ∧ Integrable (fun p => G p z) ν := by
  let H : X ⊕ Y → ℂ → ℂ := Sum.elim F G
  let m : Measure (X ⊕ Y) := μ.map Sum.inl + ν.map Sum.inr
  have hi (z : ℂ) : Integrable (fun p => H p z) m ↔
      Integrable (fun p => F p z) μ ∧ Integrable (fun p => G p z) ν := by
    unfold m
    rw [integrable_add_measure,
      inl_meas.integrable_map_iff,inr_meas.integrable_map_iff]
    rfl
  have hd (p : X ⊕ Y) : ∃ h P, Control (H p) h P x r b M := by
    cases p with
    | inl p => exact hf p
    | inr p => exact hg p
  have hh : ∀ᶠ t : ℝ in 𝓝[<] x, Integrable (fun p => H p t) m ∧
      (∫ p, H p t ∂m) = R t := by
    filter_upwards [he] with t ht
    have hi' := (hi t).mpr ⟨ht.1,ht.2.1⟩
    refine ⟨hi',?_⟩
    obtain ⟨h₁,h₂⟩ := integrable_add_measure.mp hi'
    rw [integral_add_measure h₁ h₂,inl_meas.integral_map,inr_meas.integral_map]
    exact ht.2.2
  have han (p : X ⊕ Y) : AnalyticOnNhd ℂ (H p) (closedBall (x:ℂ) r) := by
    obtain ⟨_,_,h⟩ := hd p
    exact h.analytic
  have hm := measurable_extension hr han (μ := m)
    (hh.mono (fun _ h => h.1.aestronglyMeasurable))
  exact (restricted_continuation hr hb hM hm hd ha hh).mono (fun z hz => (hi z).mp hz.1)

private theorem secant_eq {z : ℂ} (hz : z ≠ x)
    (hf : Integrable (fun p => F p z) μ) (hx : Integrable (fun p => F p x) μ)
    (he : (∫ p, F p z ∂μ) + (z-x) * (∫ p, G p z ∂ν) = R z)
    (he' : (∫ p, F p x ∂μ) = R x) :
    (∫ p, dslope (F p) x z ∂μ) + (∫ p, G p z ∂ν) = dslope R x z := by
  simp_rw [dslope_of_ne _ hz,slope_def_field]
  rw [integral_div,integral_sub hf hx,← he,← he']
  field_simp
  ring

private theorem recover {z : ℂ} (hi : Integrable (fun p => dslope (F p) x z) μ)
    (hx : Integrable (fun p => F p x) μ) : Integrable (fun p => F p z) μ := by
  refine ((hi.const_mul (z-x)).add hx).congr (ae_of_all _ fun p => ?_)
  dsimp only [Pi.add_apply]
  rw [← smul_eq_mul,sub_smul_dslope,sub_add_cancel]

/-- The continuation principle with a single linear zero, for the
threshold case of `sec:rapid`. The endpoint identity is essential. -/
theorem continue_secant [SFinite μ] (hr : 0 < r) (hb : 0 < b) (hM : 0 < M)
    (hf : ∀ p, AnalyticOnNhd ℂ (F p) (closedBall (x:ℂ) r))
    (hd : ∀ p, ∃ h P, Control (along F x p) h P x r b M)
    (hg : ∀ p, ∃ h P, Control (G p) h P x r b M)
    (ha : AnalyticAt ℂ R (x:ℂ))
    (hx : Integrable (fun p => F p x) μ)
    (he' : (∫ p, F p x ∂μ) = R x)
    (he : ∀ᶠ t : ℝ in 𝓝[<] x, Integrable (fun p => F p t) μ ∧
      Integrable (fun p => G p t) ν ∧
        (∫ p, F p t ∂μ) + ((t:ℂ)-x) * (∫ p, G p t ∂ν) = R t) :
    ∀ᶠ z in 𝓝 (x:ℂ), Integrable (fun p => F p z) μ ∧ Integrable (fun p => G p z) ν := by
  have hp := along_integrable hr hf (he.mono (fun _ h => h.1)) hx (by
    intro p t ht
    obtain ⟨_,_,h⟩ := hd p
    exact h.real_pos _ (closedBall_subset_closedBall (half_lt_self hr).le ht))
  have hi : ∀ᶠ z in 𝓝 (x:ℂ), Integrable (fun p => along F x p z) (μ.prod segmentLaw) ∧
      Integrable (fun p => G p z) ν := by
    apply pair hr hb hM hd hg (ha.dslope x)
    filter_upwards [he,hp,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      ((Complex.continuous_ofReal.tendsto x) (closedBall_mem_nhds _ hr))] with t ht ht' hs hw
    refine ⟨ht',ht.2.1,?_⟩
    rw [(secant_of_along hf hw ht').2]
    exact secant_eq (Complex.ofReal_injective.ne (show t < x from hs).ne) ht.1 hx ht.2.2 he'
  filter_upwards [hi,closedBall_mem_nhds _ hr] with z hz hz'
  exact ⟨recover (secant_of_along hf hz' hz.1).1 hx,hz.2⟩

private theorem shrink {f h : ℂ → ℂ} {P r' b' M' : ℝ}
    (hc : Control f h P x r b M) (hr : r' ≤ r) (hb : b' ≤ b) (hM : M ≤ M') :
    Control f h P x r' b' M' := by
  have hh := hc.shift (y := x) (d := r') (by simpa using hr)
  exact {hh with bound := fun z hz => (hh.bound z hz).trans hM
                 slope := fun t ht => hb.trans (hh.slope t ht)}

def Extends (x r b M δ P₀ : ℝ) : Prop :=
  ∀ {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (m : Measure A) [SFinite m] (n : Measure B)
    (U : A → Term) (V : B → Term) (g : ℂ → ℂ),
    (∀ p, (U p).Regular x r b M δ P₀) →
    (∀ p, (V p).Regular x r b M δ P₀) →
    AnalyticAt ℂ g (x:ℂ) →
    Integrable (fun p => (U p).kernel x) m →
    (∫ p, (U p).kernel x ∂m) = g x →
    (∀ᶠ t : ℝ in 𝓝[<] x, Integrable (fun p => (U p).kernel t) m ∧
      Integrable (fun p => (V p).kernel t) n ∧
        (∫ p, (U p).kernel t ∂m) + ((t:ℂ)-x) * (∫ p, (V p).kernel t ∂n) = g t) →
    ∀ᶠ z in 𝓝 (x:ℂ), Integrable (fun p => (U p).kernel z) m ∧
      Integrable (fun p => (V p).kernel z) n

/-- Choose the small angular exponent and the lower radial cutoff before
the measures, so one choice works for the two sides of the identity. -/
theorem extends_at_endpoint (hr : r ∈ Ioo (0:ℝ) (1/2)) (hb : 0 < b) (hM : 0 < M) :
    ∃ δ P₀ : ℝ, 0 < δ ∧ 0 < P₀ ∧ ∀ x ∈ Icc (1:ℝ) 2, Extends x r b M δ P₀ := by
  obtain ⟨δ₁,P₁,d₁,b₁,M₁,hδ₁,hP₁,hd₁,hb₁,hM₁,h₁⟩ := kernel_control hr hb hM
  obtain ⟨δ₂,P₂,d₂,b₂,M₂,hδ₂,hP₂,hd₂,hb₂,hM₂,h₂⟩ := derivative_control hr hb hM
  have hP := hP₁.trans_le (le_max_left P₁ P₂)
  refine ⟨min δ₁ δ₂,max P₁ P₂,lt_min hδ₁ hδ₂,hP,?_⟩
  intro x hx A B _ _ m _ n U V g hu hv
  have h₃ (T : Term) (ht : T.Regular x r b M (min δ₁ δ₂) (max P₁ P₂)) :=
    h₁ x hx T {ht with large := (le_max_left _ _).trans ht.large,
                        log_bound := ht.log_bound.trans (mul_le_mul_of_nonneg_right
                          (min_le_left _ _) (hP.le.trans ht.large))}
  apply continue_secant (F := fun p => (U p).kernel) (G := fun p => (V p).kernel)
    (lt_min hd₁ hd₂) (lt_min hb₁ hb₂) (hM₁.trans_le (le_max_left M₁ M₂))
  · intro p
    obtain ⟨_,hc⟩ := h₃ (U p) (hu p)
    exact hc.analytic.mono (closedBall_subset_closedBall (min_le_left _ _))
  · rintro ⟨p,u⟩
    have ht := hu p
    obtain ⟨h,hc⟩ := h₂ x hx (U p)
      {ht with large := (le_max_right _ _).trans ht.large
               log_bound := ht.log_bound.trans (mul_le_mul_of_nonneg_right
                 (min_le_right _ _) (hP.le.trans ht.large))} u u.2
    exact ⟨h,_,shrink hc (min_le_right _ _) (min_le_right _ _) (le_max_right _ _)⟩
  · intro p
    obtain ⟨h,hc⟩ := h₃ (V p) (hv p)
    exact ⟨h,_,shrink hc (min_le_left _ _) (min_le_left _ _) (le_max_left _ _)⟩

end CLRT.Critical
