module

public import CLRT.SwapRule
public import CLRT.SwapSlice
public import CLRT.SwapIntegrate
public import CLRT.Independence

/-!
# The two effects of the interval exchange in Appendix `sec:logproof`

The power perturbation is quadratic in the probability width. Under
the null, disagreement is linear in the same width.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
namespace CLRT.Swap
open Conditional Oracle

variable {n : ℕ} {α θ ε c C K : ℝ}

private def Active (n : ℕ) (α θ ε c C K : ℝ) : Prop :=
  ∀ q : ℝ, 4 ≤ q → ∀ d ∈ Icc (1:ℝ) 2, Strips c C K
    (Rates.boundary (knownCritical n α) q d) (ε * exp (-θ*q))

private theorem active_exists (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (hθ : 0 < θ) :
    ∃ c C K η : ℝ, 0 < c ∧ 0 < K ∧ 0 < η ∧
      ∀ ε ∈ Ioc (0:ℝ) η, Active n α θ ε c C K := by
  obtain ⟨c,C,hc,hC,hY⟩ := uniform_boundary n hα
  obtain ⟨η,K,hη,hK,hs⟩ := strips_uniform hc hC
  refine ⟨c,C,K,η,hc,hK,hη,?_⟩
  intro ε hε q hq d hd
  have he : exp (-θ*q) ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ.le) (by linarith))
  exact hs _ (hY q hq d hd) _ ⟨mul_nonneg hε.1.le (exp_pos _).le,
    (mul_le_of_le_one_right hε.1.le he).trans hε.2⟩


private theorem active_loss (hα : α ∈ Ioo (0:ℝ) 1)
    (hc : 0 < c) (hK : 0 < K) (h : Active n α θ ε c C K) (a : ℝ)
    (m T : Fin (n+2) → ℝ) (ha : colSq m = a^2) :
    |∫ S, ((asTest (swapped n hα θ ε) (n+2)).reject (S,T) -
      (asTest (knownRule n hα) (n+2)).reject (S,T)) ∂gaussian m| ≤
      2*K * ε^2 * a^2 * exp (-a^2/2 + (2+2*√(2*C))*|a|) * exp (-(2*θ) * colSq T) := by
  rcases lt_or_ge (colSq T) 4 with hq | hq
  · simp_rw [fun S => swapped_small n hα θ ε S T hq,integral_zero,abs_zero]
    positivity
  have ht : 0 < colSq T := by linarith
  simp only [fun S => swapped_eq n hα θ ε S T ht,change,hq,true_and]
  refine (conditional_cost _ m (lineUnit_unit T ht) ha hc
    (by unfold Rates.boundary; fun_prop) (h _ hq)).trans_eq ?_
  rw [mul_pow,← exp_natCast_mul,show (↑(2:ℕ):ℝ)*(-θ*colSq T) = -(2*θ)*colSq T by push_cast; ring]
  ring


private theorem active_size (hα : α ∈ Ioo (0:ℝ) 1)
    (hc : 0 < c) (hK : 0 < K) (h : Active n α θ ε c C K) :
    CondSimilar α (asTest (swapped n hα θ ε) (n+2)) := by
  intro m
  filter_upwards [known_clrt_condSimilar n hα m] with T hT
  have he := active_loss hα hc hK h 0 0 T (by simp [colSq])
  have hi (τ : Test (Columns (n+2))) :
      Integrable (fun s => τ.reject (s,T)) (gaussian 0) :=
    (show Test (Fin (n+2) → ℝ) from ⟨fun s => τ.reject (s,T),
      τ.measurable.comp (measurable_id.prodMk measurable_const),
      fun s => τ.bounds (s,T)⟩).integrable _
  rw [integral_sub (hi _) (hi _),zero_pow two_ne_zero,mul_zero,zero_mul,zero_mul,
    abs_nonpos_iff,sub_eq_zero] at he
  exact he.trans hT


private theorem active_diff (hα : α ∈ Ioo (0:ℝ) 1) (hθ : 0 < θ)
    (hε : 0 < ε) (h : Active n α θ ε c C K) :
    ∃ z : ℝ, 0 < z ∧ ∀ᶠ R : ℝ in atTop, ∀ u : Fin (n+2) → ℝ, colSq u = 1 →
      z * exp (-(θ/(1+2*θ))*R^2) ≤ Rates.disagreement (columnsLaw 0 (R • u))
        (asTest (swapped n hα θ ε) (n+2)) (asTest (knownRule n hα) (n+2)) := by
  have hp : 0 < (chiSqLaw (n+1)).real (Icc 1 2) := by
    apply ENNReal.toReal_pos _ (measure_ne_top _ _)
    exact ((chiSqLaw_interval n zero_le_one (show (1:ℝ) < 2 by norm_num)).trans_le
      (measure_mono Ioo_subset_Icc_self)).ne'
  apply integrate_diff _ _ 4 hθ (mul_pos hp (mul_pos (by norm_num : (0:ℝ)<2) hε))
  intro T hq
  have ht : 0 < colSq T := by linarith
  simp only [fun S => swapped_eq n hα θ ε S T ht,change,hq,true_and]
  rw [conditional_diff _ (lineUnit_unit T ht)
    (by unfold Rates.boundary; fun_prop) (h _ hq)]
  exact le_of_eq (by ring)


/-- The exchange in Appendix `sec:logproof`. The positive constants
bounding the loss and the allowed width are chosen before ε. The
nonzero disagreement constant may depend on ε. -/
theorem exchange_bounds (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (hθ : 0 < θ) :
    ∃ K L η : ℝ, 0 < K ∧ 0 < L ∧ 0 < η ∧ ∀ ε ∈ Ioc (0:ℝ) η,
      CondSimilar α (asTest (swapped n hα θ ε) (n+2)) ∧
      (∀ a b : ℝ, ∀ u : Fin (n+2) → ℝ, colSq u = 1 →
        |meanPower (swapped n hα θ ε) a b u - meanPower (knownRule n hα) a b u| ≤
          K*ε^2*a^2 * exp (-a^2/2 + L*|a|) * exp (-(2*θ/(1+2*(2*θ)))*b^2)) ∧
      ∃ z : ℝ, 0 < z ∧ ∀ᶠ R : ℝ in atTop, ∀ u : Fin (n+2) → ℝ, colSq u = 1 →
        z * exp (-(θ/(1+2*θ))*R^2) ≤ Rates.disagreement (columnsLaw 0 (R • u))
          (asTest (swapped n hα θ ε) (n+2)) (asTest (knownRule n hα) (n+2)) := by
  obtain ⟨c,C,K,η,hc,hK,hη,h⟩ := active_exists n hα hθ
  refine ⟨2*K,2+2*√(2*C),η,by positivity,by positivity,hη,?_⟩
  intro ε hε
  have hh := h ε hε
  refine ⟨active_size hα hc hK hh,?_,active_diff hα hθ hε.1 hh⟩
  intro a b u hu
  apply integrate_loss _ _ (a • u) u hu a b rfl (by positivity) (by positivity)
  exact fun T => active_loss hα hc hK hh a _ T (by rw [colSq_smul,hu,mul_one])

end CLRT.Swap

