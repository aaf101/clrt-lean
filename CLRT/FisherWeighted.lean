module

public import CLRT.FisherWeightedIntegral
public import CLRT.DirectionUpperDefs
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace CLRT.Fisher
open Real Oracle FirstOrder
variable {n k : ℕ} {α a b q y d C c t A δ : ℝ}
variable {X r e W Y h : ℝ}

open Conditional (gaussian)
open Rates Window

private theorem symm_bound {f g : Columns k → ℝ} {K : ℝ}
    (hf : Integrable f (joint k b)) (hg : Integrable g (joint k b))
    (h : ∀ᵐ p ∂joint k b, b^4 * (f p + f (flipLine p)) ≤ K * (g p + g (flipLine p))) :
    b^4 * (∫ p, f p ∂joint k b) ≤ K * (∫ p, g p ∂joint k b) := by
  obtain ⟨hi,he⟩ := flip_same b hf
  obtain ⟨hi',he'⟩ := flip_same b hg
  have hh := integral_mono_ae ((hf.add hi).const_mul (b^4)) ((hg.add hi').const_mul K) h
  rw [integral_const_mul,integral_const_mul,integral_add' hf hi,integral_add' hg hi',he,he'] at hh
  linarith only [hh]

private theorem noise_pos (k : ℕ) : 0 < noiseMoment k := by
  have hh := integral_mono (integrable_const 1) (noise_exp k)
    (fun t => one_le_exp_iff.mpr (by unfold colSq; positivity))
  rw [integral_const,probReal_univ,one_smul] at hh
  exact zero_lt_one.trans_le hh

/-- The modulus form of `eq:fisher`. Pair directions conditionally on T by
reflection. Only the variation of the weights across each pair enters. -/
theorem weighted_bound (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) :
    DirectionUpper.Weighted n hα := by
  obtain ⟨K,hK,h⟩ := weighted_event n hα
  refine ⟨K*noiseMoment (n+2),mul_pos hK (noise_pos _),?_⟩
  intro C ψ hf a b _ hb f L hm hl hB he
  let φ := (clrtLevel n hα).1
  obtain ⟨B,hB⟩ := hB
  let j : Fin (n+2) := 0
  by_cases ha : a = 0
  · simp only [ha,zero_smul,feasible_null hf,mul_zero,integral_zero]
    exact mul_nonneg (mul_pos hK (noise_pos _)).le
      (add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _))
  have hi := wGain_integrable j ψ φ a b hm (fun u hu => (hB u hu).1)
  obtain ⟨hg,hg'⟩ := norm_integral j b hm hl hB
  have h₀ := weight_int j hm (fun u hu => (hB u hu).1)
  refine (mul_le_mul_of_nonneg_left (wGain_le j hf a b f h₀ hi)
    (by positivity : 0 ≤ b^4)).trans ?_
  rw [mul_assoc K,← hg']
  apply symm_bound hi hg
  filter_upwards [joint_unit j b,
    joint_similar (feasible_similar hf) (known_clrt_condSimilar n hα) b] with p hu hs
  have hu' := ((mirror_preserves p.2).2 p.1).1.trans hu
  have hh := h ψ a b ha hb p.1 p.2 hu hs _ _ _ _ (he p.1 (mirror p.2 p.1) hu hu')
  simp only [flipLine,wGain,wNorm,mirror_noise]
  rw [← mul_add,← mul_assoc]
  exact hh

end CLRT.Fisher

