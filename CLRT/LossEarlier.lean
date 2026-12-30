module

public import CLRT.LossEarlierBounds
public import CLRT.LossApprox
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exponential control from an earlier conditional loss integral in `eq:ABC`. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory CLRT.Volterra CLRT.FirstOrder
namespace CLRT.ABC

variable {n : ℕ} {α L D ν v σ : ℝ} {s : ℂ → ℂ} {w : ℂ → ℕ → ℝ → ℂ}

variable {t ρ b M N : ℝ} {V : Set ℂ} {K : ℂ → ℝ → ℝ → ℂ}

private theorem small_angle (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (i : ℕ)
    (hσ : σ ∈ Icc (-1:ℝ) 1) (p : Columns (n+2) × ℝ × ℝ × ℝ)
    (hx : p.2.1 ∈ Icc (0:ℝ) 1) (ht : p.2.2.1 ∈ Icc (0:ℝ) 1)
    (hr : p.2.2.2 ∈ Icc (0:ℝ) 1)
    (hc : knownCritical n α 0 ≤ colSq p.1.2) (hX : colSq p.1.1 ≤ 16 * colSq p.1.2) :
    |lossPhase n α i σ p - colSq p.1.2/2| ≤ 36 * Real.sqrt p.2.1 * colSq p.1.2 := by
  refine (lossPhase_approx n hα i hσ p hx ht hr).trans ?_
  have hz := mul_le_mul_of_nonneg_left
    (show colSq p.1.2 + colSq p.1.1 + knownCritical n α 0 ≤ 18 * colSq p.1.2 by linarith)
    (Real.sqrt_nonneg p.2.1)
  linarith only [hz]

private theorem off_sector {q X Q : ℝ} (hρ : ρ ∈ Ioc (0:ℝ) 2)
    (hq : 0 ≤ q) (hX : 0 ≤ X) (hQ : 0 ≤ Q) (hout : ¬(Q ≤ q ∧ X ≤ 16*q)) :
    Real.exp (ρ*q/2) ≤ Real.exp (ρ*Q/2) * Real.exp ((1/2)*(X+q)/2) := by
  rw [← Real.exp_add,Real.exp_le_exp]
  by_cases h : Q ≤ q
  · have hm : 16*q < X := lt_of_not_ge fun hX' => hout ⟨h,hX'⟩
    linarith [mul_nonneg hρ.1.le hQ,mul_le_mul_of_nonneg_right hρ.2 hq]
  · linarith [mul_le_mul_of_nonneg_left (le_of_not_ge h) hρ.1.le]

/-- `sec:logproof`. One integrable earlier loss side controls every smaller
exponential moment of the weighted boundary gap. Fubini selects a single
small positive angle. The complementary sector is Gaussian-integrable. -/
theorem Profile.gap_integrable (h : Profile V s id ν v b M N K) (ht : (t:ℂ) ∈ V)
    (ht' : t ∈ Ioc (0:ℝ) 2) (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (ψ : Test (Columns (n+2))) (i : ℕ) (hσ : σ ∈ Icc (-1:ℝ) 1)
    (hρ : ρ ∈ Ioo (0:ℝ) t)
    (hi : Integrable (fun p => lossSide n hα ψ s K i σ p t) (lossLaw (n+2) v)) :
    Integrable (fun p => gap n hα ψ p * Real.exp (ρ*colSq p.2/2)) (columnsLaw 0 0) := by
  obtain ⟨a,ha,ha',Q,hQ,hl⟩ := h.loss_lower ht hρ
  obtain ⟨u,hx,hy,hr,hu⟩ := lossLaw_slice ha hi
  have hc := (critical_positive n hα 0).le
  let Q' := max Q (knownCritical n α 0)
  have hQ' : 0 ≤ Q' := hc.trans (le_max_right _ _)
  let C := (1+knownCritical n α 0) * Real.exp (ρ*Q'/2)
  have hgp := gap_measurable n hα ψ
  have hg := (poly_exp_cols_integrable (k := n+2) (show (1/2:ℝ) < 1 by norm_num) 2).const_mul C
  refine (hu.norm.add hg).mono' (by unfold colSq; fun_prop) (ae_of_all _ fun p => ?_)
  have hq : 0 ≤ colSq p.2 := by unfold colSq; positivity
  have hX : 0 ≤ colSq p.1 := by unfold colSq; positivity
  have hgap := gap_mem n hα ψ p
  dsimp only [Pi.add_apply, C]
  rw [Real.norm_of_nonneg (mul_nonneg hgap.1 (Real.exp_pos _).le)]
  by_cases hin : Q' ≤ colSq p.2 ∧ colSq p.1 ≤ 16*colSq p.2
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    have hqQ := (le_max_left _ _).trans hin.1
    have hxc : u.1 ∈ Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2.trans (ha.2.trans h.angle.2.le)⟩
    have hb := small_angle n hα i hσ (p,u) hxc (Ioc_subset_Icc_self hy)
      (Ioc_subset_Icc_self hr) ((le_max_right _ _).trans hin.1) hin.2
    have hd := hl (colSq p.2) hqQ u.1 hx _ hb
    have hf := gap_le_factor n hα ψ i (p,u) (hQ.trans hqQ) (hx.2.trans ha')
    have hx' := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx.1 hxc.2 (h.strip_s _ ht).2.le
    simp only [lossSide,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hgap.1.trans hf),
      Complex.norm_cpow_eq_rpow_re_of_pos hx.1]
    exact mul_le_mul (hf.trans (le_mul_of_one_le_right (hgap.1.trans hf) hx')) hd
      (Real.exp_pos _).le (mul_nonneg (hgap.1.trans hf) (zero_le_one.trans hx'))
  · refine le_add_of_nonneg_of_le (norm_nonneg _) ?_
    have he := off_sector ⟨hρ.1,hρ.2.le.trans ht'.2⟩ hq hX hQ' hin
    refine (mul_le_mul hgap.2 he (Real.exp_pos _).le (by positivity)).trans_eq ?_
    ring

end CLRT.ABC
