module

public import CLRT.DualObstruction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open Filter Set Topology MeasureTheory
namespace CLRT.Scale

/-- Appendix C.2, `eq:swap`. A transfer with sufficient null mass,
and one-sided error control about its two centers. The scale factor is
the same N that normalizes the continued kernel. -/
def CenterSwap (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (ξ τ η A : ℝ) (μ : FinitePrior Alt) (p q : Data) : Prop :=
  let e := N (0 : Fin (n+2)) A μ * Real.exp (-(3*η/4)*A^2)
  ∃ S : Swap (centralData (n+2)) coordQ (agreement ξ) (knownRule n hα),
    Real.exp ((-1/(2*τ)+2*η)*A^2) ≤ (∫ x, S.add.reject x ∂centralData (n+2)) ∧
    (∀ x, S.add.reject x ≠ 0 → mixAt n μ p - e ≤ mixAt n μ x) ∧
    (∀ x, S.remove.reject x ≠ 0 → mixAt n μ x ≤ mixAt n μ q + e)

private theorem room (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ A : ℝ in atTop, A^(k+4) ≤ Real.exp (η*A^2) ∧ 3 ≤ Real.exp (η/4*A^2) := by
  have h := tendsto_exp_mul_div_rpow_atTop (↑(k+4:ℕ)) η hη
  filter_upwards [eventually_ge_atTop (1:ℝ), h.eventually (eventually_ge_atTop 1),
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by positivity : 0 < η/4))).eventually
      (eventually_ge_atTop 3)] with A hA hb hc
  have hsq : A ≤ A^2 := by nlinarith
  have hp := zero_lt_one.trans_le hA
  rw [Real.rpow_natCast,one_le_div (by positivity)] at hb
  change 3 ≤ Real.exp (η/4*A) at hc
  exact ⟨hb.trans (Real.exp_le_exp.mpr (by gcongr)),hc.trans (Real.exp_le_exp.mpr (by gcongr))⟩


private theorem cost {k : ℕ} (i : Fin k) {a η τ b : ℝ} {ρ : FinitePrior Alt}
    (ha : 0 < a) (hη : 0 < η)
    (hN : Z τ ρ * Real.exp (a^2/(2*τ)) / a^(k+4) ≤ N i a ρ)
    (hb : Real.exp ((-1/(2*τ)+2*η)*a^2) ≤ b)
    (hr : a^(k+4) ≤ Real.exp (η*a^2)) :
    Z τ ρ ≤ b * (N i a ρ * Real.exp (-(3*η/4)*a^2)) := by
  have hz := Z_pos τ ρ
  have hn := N_pos i ha ρ
  have h := (div_le_iff₀ (by positivity)).mp hN
  have hi : Z τ ρ * Real.exp (a^2/(2*τ)) ≤ N i a ρ * Real.exp (η*a^2) :=
    h.trans (mul_le_mul_of_nonneg_left hr hn.le)
  have ht := mul_le_mul_of_nonneg_right hi (Real.exp_pos (-(a^2/(2*τ)))).le
  rw [mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one,
    mul_assoc,← Real.exp_add] at ht
  apply ht.trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (by positivity))
  rw [mul_left_comm,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hn.le
  rw [Real.exp_le_exp]
  ring_nf
  nlinarith [mul_pos hη (sq_pos_of_pos ha)]


variable {n : ℕ} {α η τ ξ : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}
  {μ : ℕ → FinitePrior Alt} {A : ℕ → ℝ}

/-- `eq:tiny`. The scale inequality absorbs the cost of the shrinking
boxes. The onset of the bound is independent of both centers. -/
theorem Vanishing.center_gap (hv : Vanishing n hα ξ τ μ A) (hη : 0 < η) :
    ∀ᶠ j in atTop, ∀ p q : Data, CenterSwap n hα ξ τ η (A j) (μ j) p q →
      mixAt n (μ j) p - mixAt n (μ j) q ≤
        N (0 : Fin (n+2)) (A j) (μ j) * Real.exp (-(η/2)*(A j)^2) := by
  filter_upwards [hv.growth.eventually (room (n+2) hη),
    hv.ratio.eventually (gt_mem_nhds zero_lt_one)] with j hroom hsmall
  rintro p q ⟨S,hb,hp,hq⟩
  have h := swap_gap n hα ξ τ (μ j) S hp hq
  have hi := cost (0 : Fin (n+2)) (hv.positive j) hη (hv.scale j) hb hroom.1
  have hu := h.trans ((mul_le_of_le_one_left (Z_pos τ _).le hsmall.le).trans hi)
  have hl := (mul_le_mul_iff_right₀ ((Real.exp_pos _).trans_le hb)).mp hu
  have ht : 3 * Real.exp (-(3*η/4)*(A j)^2) ≤ Real.exp (-(η/2)*(A j)^2) := by
    refine (mul_le_mul_of_nonneg_right hroom.2 (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    ring
  apply le_trans _ (mul_le_mul_of_nonneg_left ht (N_pos (0 : Fin (n+2)) (hv.positive j) _).le)
  linarith only [hl]

end CLRT.Scale
