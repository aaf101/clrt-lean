module

public import CLRT.VolterraSolution
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set
namespace CLRT.Volterra

/-- `lem:flat`. Choose one complex neighborhood on which the
zeroth-row contraction has a strict gap at the origin. -/
theorem exponent_domain {U : Set ℂ} {L ν : ℝ} (ho : IsOpen U)
    (hi : scales L ⊆ U) (hν : 0 < ν) :
    ∃ V : Set ℂ, IsOpen V ∧ scales L ⊆ V ∧ V ⊆ U ∧
      (∀ z ∈ V, ν/4 ≤ (exponent ν z).re) ∧
      ∀ z ∈ V, ‖exponent ν z‖ < 1 + (exponent ν z).re := by
  have hc : Continuous (exponent ν) := continuousOn_univ.mp (analytic_exponent ν univ).continuousOn
  have ha := Complex.continuous_re.comp hc
  let V := U ∩ {z : ℂ | ν/4 < (exponent ν z).re} ∩
    {z : ℂ | ‖exponent ν z‖ < 1 + (exponent ν z).re}
  have hV : IsOpen V := (ho.inter (isOpen_lt continuous_const ha)).inter
    (isOpen_lt hc.norm (continuous_const.add ha))
  refine ⟨V,hV,?_,fun _ hz => hz.1.1,fun _ hz => le_of_lt hz.1.2,fun _ hz => hz.2⟩
  rintro _ ⟨t,ht,rfl⟩
  have hp : 0 ≤ t*ν/2 := by have := zero_lt_one.trans_le ht.1; positivity
  have he : exponent ν t = ↑(t*ν/2) := by simp [exponent]
  refine ⟨⟨hi ⟨t,ht,rfl⟩,?_⟩,?_⟩
  · change ν/4 < (exponent ν t).re
    rw [he,Complex.ofReal_re]
    nlinarith [ht.1]
  · change ‖exponent ν t‖ < 1 + (exponent ν t).re
    rw [he,Complex.norm_of_nonneg hp,Complex.ofReal_re]
    linarith

end CLRT.Volterra
