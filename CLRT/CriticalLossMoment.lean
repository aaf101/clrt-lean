module

public import CLRT.CriticalLoss
public import CLRT.LossEarlierBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology CLRT.Volterra
namespace CLRT.ABC
variable {U : Set ℂ} {s F : ℂ → ℂ} {w : ℂ → ℕ → ℝ → ℂ}
  {ν ε D v t q ξ c d p : ℝ}

variable {n k i : ℕ} {α x η σ R : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}
  {ψ : Test (Columns (n+2))} {z : ℂ}

open FirstOrder

variable {b N ρ : ℝ} {K : ℂ → ℝ → ℝ → ℂ}

/-- At a fixed scale, the lower bound on the stripped kernel in `sec:rapid`
implies every strictly smaller exponential lower rate. -/
theorem critical_strip_lower {f : ℂ → ℂ} {g : ℂ → ℝ → ℂ} (hb : 0 < b)
    (hk : ∀ P ≥ N, b ≤ ‖strip f (fun z => g z P) ν P z‖) (hρ : ρ < (f z).re) :
    ∀ᶠ P : ℝ in atTop, Real.exp (ρ*P) ≤ ‖g z P‖ := by
  have ha := tendsto_exp_mul_div_rpow_atTop (exponent ν z).re _ (sub_pos.mpr hρ)
  filter_upwards [ha.eventually (eventually_ge_atTop (1/b)),eventually_ge_atTop N,
    eventually_gt_atTop (0:ℝ)] with P hu hP hp
  conv_rhs => rw [← unstrip f (fun z => g z P) ν hp z]
  rw [norm_mul,norm_mul,Complex.norm_exp,Complex.norm_cpow_eq_rpow_re_of_pos hp,
    Complex.neg_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  apply le_trans _ (mul_le_mul_of_nonneg_left (hk P hP) (by positivity))
  rw [Real.rpow_neg hp.le,← div_eq_mul_inv]
  rw [div_le_iff₀ hb] at hu
  have hd := mul_le_mul_of_nonneg_left hu (Real.exp_pos (ρ*P)).le
  rwa [mul_one,← mul_assoc,← mul_div_assoc,← Real.exp_add,
    show ρ*P+((f z).re-ρ)*P = (f z).re*P by ring] at hd

private theorem critical_slice {g : LossBase k → ℂ}
    (hi : Integrable g (lossBaseLaw k)) :
    ∃ u : ℝ × ℝ, Integrable (fun p => g (p,u)) (columnsLaw 0 0) := by
  have hn : ((volume.restrict (Ioc (0:ℝ) 1)).prod (volume.restrict (Ioc (0:ℝ) 1))) ≠ 0 := by
    intro he
    have h := congrArg (fun μ : Measure (ℝ × ℝ) => μ (univ ×ˢ univ)) he
    simp only [Measure.prod_prod,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,
      ENNReal.ofReal_one,mul_one,FunLike.coe_zero,Pi.zero_apply] at h
    exact one_ne_zero h
  have := ae_neBot.mpr hn
  exact hi.prod_left_ae.exists

private theorem kept_bound (hx : η*((s t).re+1) < (t-1)/2)
    (hb : 0 < b) (hk : ∀ P ≥ N, b ≤ ‖strip id (fun z => K z P 0) ν P t‖) :
    ∀ᶠ P : ℝ in atTop, Real.exp ((1+t)/2*P) ≤
      ‖(Real.exp (-η*P):ℂ)^(s t+1)‖ * ‖K t P 0‖ := by
  have hr : (1+t)/2 + η*((s t).re+1) < (id (t:ℂ)).re := by simp;linarith
  filter_upwards [critical_strip_lower (g := fun z P => K z P 0) hb hk hr] with P hP
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (Real.exp_pos _),← Real.exp_mul,Complex.add_re,
    Complex.one_re]
  apply le_trans _ (mul_le_mul_of_nonneg_left hP (Real.exp_pos _).le)
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

private theorem critical_gap_integrable (ht : t ∈ Ioo (1:ℝ) 2)
    (hη : η*((s t).re+1) < (t-1)/2) (hb : 0 < b)
    (hk : ∀ P ≥ N, b ≤ ‖strip id (fun z => K z P 0) ν P t‖)
    (hi : IntegrableOn (fun p => (lossCut v η R p:ℂ)^(s t+1) * lossAngle n hα ψ K 1 1 p t 0)
      {p | R ≤ colSq p.1.2/2 ∧ colSq p.1.1 ≤ 16*colSq p.1.2} (lossBaseLaw (n+2))) :
    Integrable (fun p => gap n hα ψ p * Real.exp ((1+t)/2*colSq p.2/2))
      (columnsLaw 0 0) := by
  obtain ⟨Q,hQ⟩ := eventually_atTop.1 (kept_bound hη hb hk)
  obtain ⟨u,hu⟩ := critical_slice ((integrable_indicator_iff
    (loss_region_measurable (n+2) R)).mpr hi)
  let B := max 0 (max Q R)
  have hB : 0 ≤ B := le_max_left _ _
  have hc := (critical_positive n hα 0).le
  have hm := gap_measurable n hα ψ
  let C := (1+knownCritical n α 0) * Real.exp (2*B)
  have hg := (poly_exp_cols_integrable (k := n+2) (show (1/2:ℝ) < 1 by norm_num) 2).const_mul C
  refine (hu.norm.add hg).mono' (by unfold colSq; fun_prop) (ae_of_all _ fun p => ?_)
  have hq : 0 ≤ colSq p.2 := by unfold colSq; positivity
  have hX : 0 ≤ colSq p.1 := by unfold colSq; positivity
  have hgap := gap_mem n hα ψ p
  dsimp only [Pi.add_apply,C]
  rw [Real.norm_of_nonneg (mul_nonneg hgap.1 (Real.exp_pos _).le)]
  by_cases hin : B ≤ colSq p.2/2 ∧ colSq p.1 ≤ 16*colSq p.2
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    have hR' := ((le_max_right Q R).trans (le_max_right _ _)).trans hin.1
    have hQ' := ((le_max_left Q R).trans (le_max_right _ _)).trans hin.1
    have he : (p,u) ∈ {p : LossBase (n+2) |
        R ≤ colSq p.1.2/2 ∧ colSq p.1.1 ≤ 16*colSq p.1.2} := ⟨hR',hin.2⟩
    rw [indicator_of_mem he,lossAngle,lossPhase_zero,lossCut]
    have hf : lossFactor n hα ψ 1 (p,0,u) = gap n hα ψ p := by simp [lossFactor,gap]
    dsimp only
    rw [ite_eq_left (And.intro hR' hin.2),hf,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hgap.1,
      mul_left_comm,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hQ _ hQ') hgap.1
  · refine le_add_of_nonneg_of_le (norm_nonneg _) ?_
    have hL : (1+t)/2 * colSq p.2/2 ≤ colSq p.2 :=
      by linarith [mul_le_mul_of_nonneg_right ht.2.le hq]
    have he : Real.exp ((1+t)/2 * colSq p.2/2) ≤
        Real.exp (2*B) * Real.exp ((1/2)*(colSq p.1+colSq p.2)/2) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      by_cases h : B ≤ colSq p.2/2
      · have hh : 16*colSq p.2 < colSq p.1 := lt_of_not_ge fun h' => hin ⟨h,h'⟩
        linarith
      · linarith
    refine (mul_le_mul hgap.2 he (Real.exp_pos _).le (by positivity)).trans_eq ?_
    ring

/-- The retained first loss kernel at a real scale above one suffices for
a loss moment strictly beyond the critical point in `sec:rapid`. -/
theorem critical_loss_of_retained (ht : t ∈ Ioo (1:ℝ) 2)
    (hη : η*((s t).re+1) < (t-1)/2) (hb : 0 < b)
    (hk : ∀ P ≥ N, b ≤ ‖strip id (fun z => K z P 0) ν P t‖)
    (hi : IntegrableOn (fun p => (lossCut v η R p:ℂ)^(s t+1) * lossAngle n hα ψ K 1 1 p t 0)
      {p | R ≤ colSq p.1.2/2 ∧ colSq p.1.1 ≤ 16*colSq p.1.2} (lossBaseLaw (n+2))) :
    ∃ l : ℝ, 1 < l ∧ Integrable (Upper.loss n hα ψ l) (columnsLaw 0 0) := by
  have hgap := critical_gap_integrable ht hη hb hk hi
  have hp := Upper.positive_measurable n hα ψ
  have ho := Upper.offset_measurable n hα
  refine ⟨(1+t)/2,by linarith [ht.1],(hgap.const_mul 4).mono'
    (by unfold Upper.loss colSq; fun_prop) (ae_of_all _ fun p => ?_)⟩
  have hd := data_loss n hα ψ p
  rw [abs_sub_comm (yStat p)] at hd
  have hn : 0 ≤ Upper.positive n hα ψ p := le_max_right _ _
  rw [Upper.loss,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_right hd (Real.exp_pos _).le).trans_eq ?_
  unfold gap yBound
  ring

end CLRT.ABC

