module

public import CLRT.Geometry
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace CLRT.Oracle

private lemma normalized_angle {b q s z ρ : ℝ} (hb : b ≠ 0) (hq : b^2/4 ≤ q)
    (hs : s ≤ b^2/16) (hz : z^2 ≤ s) (hr : 0 ≤ ρ)
    (he : q * (1-ρ^2) = s - z^2) :
    1/2 ≤ ρ ∧ ρ ≤ 1 ∧ b^2*(1-ρ) ≤ 4*s := by
  have hp : 0 < q := (div_pos (sq_pos_of_ne_zero hb) (by norm_num : (0:ℝ) < 4)).trans_le hq
  have h₁ : ρ^2 ≤ 1 := (mul_le_mul_iff_right₀ hp).mp (by linarith only [he,hz])
  have h₂ : (1/2:ℝ)^2 ≤ ρ^2 := by
    apply (mul_le_mul_iff_right₀ hp).mp
    linarith only [hp,hs,hq,he,sq_nonneg z]
  have hu := (le_abs_self ρ).trans ((sq_le_one_iff_abs_le_one _).mp h₁)
  refine ⟨(sq_le_sq₀ (by norm_num) hr).mp h₂,hu,?_⟩
  have hl : ρ^2 ≤ ρ := by simpa [pow_two] using mul_le_mul_of_nonneg_left hu hr
  have h₃ := mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr hu)
  have h₄ := mul_le_mul_of_nonneg_left hl hp.le
  linarith only [h₃,h₄,he,sq_nonneg z]

/-- Appendix `sec:dirproof`, `cor:rate`. On the smaller good event
‖t‖ ≤ |b|/4, the second column has squared norm at least b²/4 and the
angle loss is controlled by the squared size of the noise. -/
theorem angle_control {k : ℕ} (b : ℝ) (hb : b ≠ 0) (u t : Fin k → ℝ) (hu : colSq u = 1)
    (ht : colSq t ≤ b^2/16) :
    let T := b • u + t
    let ρ := |colDot u T| / Real.sqrt (colSq T)
    b^2/4 ≤ colSq T ∧ 1/2 ≤ ρ ∧ ρ ≤ 1 ∧ b^2*(1-ρ) ≤ 4*colSq t := by
  intro T ρ
  have hz : colDot u t ^ 2 ≤ colSq t := by
    have h : colDot u t ^ 2 ≤ colSq u * colSq t :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u t
    rwa [hu,one_mul] at h
  have hq : colSq T = b^2 + 2*b*colDot u t + colSq t := by
    have hf : T = fitColumn u t b 1 := by
      funext i
      simp [T,fitColumn]
    rw [hf,fitColumn_sq,hu]
    ring
  have hd : colDot u T = b + colDot u t := by
    calc
      colDot u T = b * colSq u + colDot u t := by
        simp only [T,colDot,colSq,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [hu,mul_one]
  have hl : b^2/4 ≤ colSq T := by
    linarith only [hq,hz,ht,sq_nonneg (b + 2*colDot u t),sq_nonneg b]
  have hp : 0 < colSq T := lt_of_lt_of_le (by positivity) hl
  refine ⟨hl,normalized_angle hb hl ht hz (by unfold ρ; positivity) ?_⟩
  have hρ : ρ^2 = (colDot u T)^2 / colSq T := by
    unfold ρ
    rw [div_pow,sq_abs,Real.sq_sqrt hp.le]
  rw [hρ, mul_sub, mul_div_cancel₀ _ hp.ne', hq, hd]
  ring

/-- Appendix `sec:dirproof`, `cor:rate`. On the complementary event
the trivial upper bound for acceptance can be integrated with an
exponential moment of the squared noise. -/
theorem bad_event {a b c γ s : ℝ} (hc : 0 < c) (hg : 0 < γ) (hg' : γ ≤ c/32)
    (ha : a^2 ≤ b^2) (hs : b^2/16 ≤ s) :
    b^2 ≤ (32/c) * Real.exp (-γ*a^2) * Real.exp (c*s) := by
  have h₁ := mul_le_mul_of_nonneg_left ha hg.le
  have h₂ := mul_le_mul_of_nonneg_right hg' (sq_nonneg b)
  have h₃ := mul_le_mul_of_nonneg_left hs hc.le
  rw [mul_assoc,← Real.exp_add,div_mul_eq_mul_div,le_div_iff₀ hc]
  linarith only [h₁,h₂,h₃,Real.add_one_le_exp (-γ*a^2+c*s)]

/-- Appendix `sec:dirproof`, `cor:rate`. On the good event a small
decrease in the exponential rate absorbs the factor linear in |a|. -/
theorem good_event (K c : ℝ) (hK : 0 < K) (hc : 0 < c) :
    ∃ L : ℝ, 0 < L ∧ ∀ a s γ : ℝ, 0 ≤ s → γ ≤ 1/32 →
      Real.exp (-(a^2)/16) * (4*K + |a| * (4*s)) ≤
        L * Real.exp (-γ*a^2) * Real.exp (c*s) := by
  refine ⟨4*K + 32/c,by positivity,?_⟩
  intro a s γ hs hγ
  let d := (1/16-γ)*a^2
  have hd : a^2/32 ≤ d := by
    unfold d
    linarith only [mul_le_mul_of_nonneg_right hγ (sq_nonneg a)]
  have h₁ : 1 ≤ Real.exp d := Real.one_le_exp (by linarith only [hd,sq_nonneg a])
  have h₂ : 1 ≤ Real.exp (c*s) := Real.one_le_exp (by positivity)
  have h₃ : |a| ≤ 8 * Real.exp d := by
    linarith only [hd,Real.add_one_le_exp d,sq_abs a,sq_nonneg (|a|-2)]
  have h₄ : s ≤ Real.exp (c*s)/c := by
    rw [le_div_iff₀ hc]
    linarith only [Real.add_one_le_exp (c*s)]
  have h₅ := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le h₁ h₂)
    (show (0:ℝ) ≤ 4*K by positivity)
  have h₆ := mul_le_mul h₃ (mul_le_mul_of_nonneg_left h₄ (by norm_num : (0:ℝ) ≤ 4))
    (by positivity) (by positivity)
  calc
    _ ≤ Real.exp (-(a^2)/16) * ((4*K + 32/c) * (Real.exp d * Real.exp (c*s))) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      simp only [div_eq_mul_inv] at h₆ ⊢
      linarith only [h₅,h₆]
    _ = (4*K + 32/c) * (Real.exp (-(a^2)/16) * Real.exp d) * Real.exp (c*s) := by ring
    _ = _ := by
      rw [← Real.exp_add,show -(a^2)/16+d = -γ*a^2 by unfold d; ring]

end CLRT.Oracle
