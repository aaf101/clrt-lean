module

public import CLRT.KummerBranchGlue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section

open Set
namespace CLRT.Kummer

/-- `lem:angular`. For c greater than one, the implicit parameter can
be chosen holomorphically on a common neighborhood of the entire real
interval of mixture scales. It stays in the negative strip and is real
on the real part of the domain. -/
theorem zero_branch
    (h : ∀ x : ℝ, 1/2 < x → ∃! s : ℝ, s ∈ Ioo (-1:ℝ) 0 ∧ M s x = 0)
    (hs : ∀ s x : ℝ, 1/2 < x → s ∈ Ioo (-1:ℝ) 0 → M s x = 0 →
      deriv (fun r : ℂ => M r x) s ≠ 0)
    {c : ℝ} (hc : 1 < c) (Λ : ℝ) :
    ∃ (U : Set ℂ) (f : ℂ → ℂ), IsOpen U ∧ Complex.ofReal '' Icc (1:ℝ) Λ ⊆ U ∧
      AnalyticOnNhd ℂ f U ∧
      (∀ z ∈ U, (f z).re ∈ Ioo (-1:ℝ) 0 ∧ M (f z) (z*c/2) = 0 ∧ ‖f z + 1/2‖ < 1) ∧
      ∀ t : ℝ, (t:ℂ) ∈ U → (f t).im = 0 := by
  obtain ⟨V,g,ho,hV,hg⟩ := chart_on_ray h hs
  let A := fun z : ℂ => z*c/2
  have ha : Differentiable ℂ A := by unfold A; fun_prop
  have he (t : ℝ) : A t = ↑(t*c/2) := by simp [A]
  refine ⟨A ⁻¹' V,g ∘ A,ho.preimage ha.continuous,?_,?_,?_,?_⟩
  · rintro _ ⟨t,ht,rfl⟩
    have ht' : 1/2 < t*c/2 := by nlinarith [ht.1]
    exact hV ⟨t*c/2,ht',(he t).symm⟩
  · exact fun z hz => (hg.analytic _ hz).comp (ha.analyticAt z)
  · exact fun z hz => ⟨hg.strip _ hz,hg.zero _ hz,hg.bound _ hz⟩
  · intro t ht
    change A t ∈ V at ht
    rw [Function.comp_apply,he t]
    exact hg.real _ (by rwa [← he])

end CLRT.Kummer
