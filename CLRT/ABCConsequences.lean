module

public import CLRT.LossEarlier
public import CLRT.GainTailAngular
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Obtaining the two individual moments in `sec:logproof` from the lag kernels. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory CLRT.AngularMixture CLRT.FirstOrder
namespace CLRT.ABC

variable {C : Coordinates} {n : ℕ} {α : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}
  {ψ : Test (Columns (n+2))} {L v : ℝ} {V : Set ℂ} {s : ℂ → ℂ} {ν b M N : ℝ}
  {K₁ K₂ : ℂ → ℝ → ℝ → ℂ}

/-- The moments below a single endpoint L and angular cutoff v. -/
def Moments (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns (n+2)))
    (L v : ℝ) : Prop :=
  (∀ v₀ ∈ Ioc (0:ℝ) v, ∀ c : ℝ, 2*c < 1-1/L →
    Integrable (angularDensity ψ (clrtLevel n hα).1 c) (angularMeasure (n+2) v₀)) ∧
  ∀ l ∈ Ioo (0:ℝ) L, Integrable (Upper.loss n hα ψ l) (columnsLaw 0 0)

private theorem loss_of_gap {l : ℝ}
    (hi : Integrable (fun p => gap n hα ψ p * Real.exp (l*colSq p.2/2)) (columnsLaw 0 0)) :
    Integrable (Upper.loss n hα ψ l) (columnsLaw 0 0) := by
  have hp := Upper.positive_measurable n hα ψ
  have ho := Upper.offset_measurable n hα
  refine (hi.const_mul 4).mono' (by unfold Upper.loss colSq; fun_prop)
    (ae_of_all _ fun p => ?_)
  have hv := data_loss n hα ψ p
  rw [abs_sub_comm (yStat p)] at hv
  have hn : 0 ≤ Upper.positive n hα ψ p := le_max_right _ _
  rw [Upper.loss,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_right hv (Real.exp_pos _).le).trans_eq ?_
  unfold gap yBound
  ring

/-- Integrability at L of the gain and one loss side suffices to control
both moments strictly below their corresponding endpoints. -/
theorem moments_of_integrable (hL : L ∈ Ioo (1:ℝ) 2) (ht : (L:ℂ) ∈ V)
    (hf : Rates.feasible C n hα ψ)
    (hA : Profile V s (fun z => 1-1/z) ν v b M N K₁)
    (hB : Profile V s id ν v b M N K₂)
    (ha : Integrable (fun p => gainSide ψ (clrtLevel n hα).1 s K₁ p L) (gainLaw (n+2) v))
    (hb : Integrable (fun p => lossSide n hα ψ s K₂ 1 1 p L) (lossLaw (n+2) v)) :
    Moments n hα ψ L v := by
  constructor
  · intro v₀ hv c hc
    refine hA.angular_integrable ht hf ha hv ?_
    rwa [← Complex.ofReal_one,← Complex.ofReal_div,← Complex.ofReal_sub,Complex.ofReal_re]
  · intro l hl
    exact loss_of_gap (hB.gap_integrable ht ⟨zero_lt_one.trans hL.1,hL.2.le⟩
      n hα ψ 1 ⟨by norm_num,le_rfl⟩ hl hb)

private theorem choose_angle {v₀ : ℝ} (hL : L ∈ Ioo (1:ℝ) 2)
    (hv₀ : v₀ ∈ Ioo (0:ℝ) (1/2)) :
    ∃ v ∈ Ioo (0:ℝ) (1/2), v₀ < v ∧ 1-1/L < v ∧
      ∃ ε > (0:ℝ), v * (1+Real.exp ε) < 1 := by
  have hp := zero_lt_one.trans hL.1
  have hu : 1-1/L < 1/2 := by
    have hi : 1/2 < 1/L := (div_lt_div_iff₀ (by norm_num : (0:ℝ) < 2) hp).mpr
      (by linarith [hL.2])
    linarith
  obtain ⟨v,hv,hv'⟩ := exists_between (max_lt hv₀.2 hu)
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hv
  refine ⟨v,⟨hv₀.1.trans h₁,hv'⟩,h₁,h₂,?_⟩
  have hc : Continuous (fun ε : ℝ => v * (1+Real.exp ε)) := by fun_prop
  have he : ∀ᶠ ε in 𝓝 (0:ℝ), v * (1+Real.exp ε) < 1 :=
    hc.continuousAt.eventually (eventually_lt_nhds (by simp; linarith))
  have hp₀ : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε := self_mem_nhdsWithin
  exact (hp₀.and (he.filter_mono nhdsWithin_le_nhds)).exists

private theorem choose_scale {c : ℝ} (hc : c ∈ Ioo (0:ℝ) (1/4)) :
    ∃ L ∈ Ioo (1:ℝ) 2, 2*c < 1-1/L := by
  have hp : 0 < 1-2*c := by linarith [hc.2]
  have hu : 1/(1-2*c) < 2 := (div_lt_iff₀ hp).mpr (by linarith [hc.2])
  obtain ⟨L,hL,hL'⟩ := exists_between (max_lt one_lt_two hu)
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hL
  have hh : 1/L < 1-2*c := (div_lt_iff₀ (zero_lt_one.trans h₁)).mpr
    (by rw [mul_comm]; exact (div_lt_iff₀ hp).mp h₂)
  exact ⟨L,⟨h₁,hL'⟩,by linarith⟩

/-- The angular and loss inputs to the uniform bounds in `thm:log`.
For each target the endpoint and the angular cutoff may be chosen separately. -/
theorem integrable_of_moments (C : Coordinates) (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (hm : ∀ ψ, Rates.feasible C n hα ψ → ∀ {L D v ε : ℝ},
      L ∈ Ioo (1:ℝ) 2 → D ∈ Ioo (0:ℝ) 1 → L-1 < D → v ∈ Ioo (0:ℝ) (1/2) →
      1-1/L < v → 0 < ε → v * (1+Real.exp ε) < 1 → Moments n hα ψ L v) :
    AngularIntegrable C n hα ∧
      ∀ ψ, Rates.feasible C n hα ψ → ∀ l ∈ Ioo (1:ℝ) 2,
        Integrable (Upper.loss n hα ψ l) (columnsLaw 0 0) := by
  have h (ψ) (hf : Rates.feasible C n hα ψ) {L v₀ : ℝ} (hL : L ∈ Ioo (1:ℝ) 2)
      (hv₀ : v₀ ∈ Ioo (0:ℝ) (1/2)) : ∃ v > v₀, Moments n hα ψ L v := by
    obtain ⟨v,hv,hv',hl,ε,hε,hε'⟩ := choose_angle hL hv₀
    obtain ⟨D,hD,hD'⟩ := exists_between (show L-1 < 1 by linarith [hL.2])
    exact ⟨v,hv',hm ψ hf hL ⟨(sub_pos.mpr hL.1).trans hD,hD'⟩ hD hv hl hε hε'⟩
  constructor
  · intro v₀ hv₀ c hc ψ hf
    obtain ⟨L,hL,hc'⟩ := choose_scale hc
    obtain ⟨v,hv,hm'⟩ := h ψ hf hL hv₀
    exact hm'.1 v₀ ⟨hv₀.1,hv.le⟩ c hc'
  · intro ψ hf l hl
    obtain ⟨L,hL,hL'⟩ := exists_between hl.2
    obtain ⟨v,_,hm'⟩ := h ψ hf ⟨hl.1.trans hL,hL'⟩ (v₀ := 1/4)
      ⟨by norm_num,by norm_num⟩
    exact hm'.2 l ⟨zero_lt_one.trans hl.1,hL⟩

end CLRT.ABC
