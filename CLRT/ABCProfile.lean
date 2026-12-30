module

public import CLRT.ABCLagStrip
public import CLRT.ABCExtend
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Common kernel controls for the two tails in `sec:logproof`

A profile describes a single integral before the small-angle cutoff.
Its exponential rate is the real part of f. The scale variable may be
complex and the data variables P and x remain real.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology CLRT.Volterra CLRT.Singularity
namespace CLRT.ABC

/-- Common hypotheses for H and the two J integrals. -/
structure Profile (V : Set ℂ) (s f : ℂ → ℂ) (ν v b M N : ℝ)
    (K : ℂ → ℝ → ℝ → ℂ) : Prop where
  opened : IsOpen V
  strip_s : ∀ z ∈ V, (s z).re ∈ Ioo (-1:ℝ) 0
  pos : ∀ z ∈ V, 0 < (exponent ν z).re
  analytic_s : AnalyticOnNhd ℂ s V
  analytic_f : AnalyticOnNhd ℂ f V
  real : ∀ t : ℝ, (t:ℂ) ∈ V → (s t).im = 0
  angle : v ∈ Ioo (0:ℝ) 1
  lower : 0 < b
  upper : 0 < M
  large : 0 < N
  analytic : ∀ P : ℝ, ∀ x ∈ Icc (0:ℝ) v, AnalyticOnNhd ℂ (fun z => K z P x) V
  bounded : ∀ U : Set ℂ, IsCompact U → U ⊆ V → ∀ B : ℝ, ∃ C : ℝ, 0 < C ∧
    ∀ z ∈ U, ∀ P ∈ Icc (0:ℝ) B, ∀ x ∈ Icc (0:ℝ) v, ‖K z P x‖ ≤ C
  regular : ∀ P ≥ N, ∀ x ∈ Icc (0:ℝ) v,
    LagRegular V (strip f (fun z => K z P x) ν P) b M

variable {V : Set ℂ} {s f : ℂ → ℂ} {ν v b M N : ℝ} {K : ℂ → ℝ → ℝ → ℂ}
  {x P t ρ : ℝ} {z : ℂ}
namespace Profile

private theorem norm_eq (hP : 0 < P) :
    ‖K z P x‖ = Real.exp ((f z).re * P) * P^(-(exponent ν z).re) *
      ‖strip f (fun z => K z P x) ν P z‖ := by
  conv_lhs => rw [← unstrip f (fun z => K z P x) ν hP z]
  rw [norm_mul,norm_mul,Complex.norm_exp,Complex.norm_cpow_eq_rpow_re_of_pos hP,
    Complex.neg_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

/-- Any smaller exponential rate is a lower bound at sufficiently
large parameters, uniformly in the angle. -/
theorem eventually_lower (h : Profile V s f ν v b M N K) (ht : (t:ℂ) ∈ V)
    (hρ : ρ < (f t).re) :
    ∀ᶠ P : ℝ in atTop, ∀ x ∈ Icc (0:ℝ) v, Real.exp (ρ*P) ≤ ‖K t P x‖ := by
  have hb := h.lower
  have ha := tendsto_exp_mul_div_rpow_atTop (exponent ν t).re _ (sub_pos.mpr hρ)
  filter_upwards [ha.eventually (eventually_ge_atTop (1/b)),eventually_ge_atTop N] with P hu hP
  have hp := h.large.trans_le hP
  intro x hx
  have hl := ((h.regular P hP x hx).lower t ht).trans (Complex.re_le_norm _)
  rw [norm_eq (f := f) (ν := ν) hp]
  apply le_trans _ (mul_le_mul_of_nonneg_left hl (by positivity))
  rw [Real.rpow_neg hp.le,← div_eq_mul_inv]
  rw [div_le_iff₀ hb] at hu
  have hd := mul_le_mul_of_nonneg_left hu (Real.exp_pos (ρ*P)).le
  rwa [mul_one,← mul_assoc,← mul_div_assoc,← Real.exp_add,
    show ρ*P+((f t).re-ρ)*P = (f t).re*P by ring] at hd

/-- The corresponding upper bound holds for all parameters on a
complex neighborhood when the exponential rate is increased. -/
theorem local_upper (h : Profile V s f ν v b M N K) (ht : (t:ℂ) ∈ V)
    (hρ : (f t).re < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓝 (t:ℂ), ∀ P ≥ (0:ℝ), ∀ x ∈ Icc (0:ℝ) v,
      ‖K z P x‖ ≤ C*Real.exp (ρ*P) := by
  let B := max 1 N
  obtain ⟨r,hr,hi⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (h.opened.mem_nhds ht)
  obtain ⟨C,hC,hb⟩ := h.bounded _ (isCompact_closedBall _ _) hi B
  refine ⟨max (C * Real.exp (|ρ| * B)) M,h.upper.trans_le (le_max_right _ _),?_⟩
  have hc := (Complex.continuous_re.continuousAt.comp (h.analytic_f _ ht).continuousAt)
  filter_upwards [Metric.closedBall_mem_nhds (t:ℂ) hr,hc.eventually (eventually_lt_nhds hρ)]
    with z hz he
  intro P hp x hx
  rcases le_total P B with hP|hP
  · refine (hb z hz P ⟨hp,hP⟩ x hx).trans (le_trans ?_
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
    rw [mul_assoc,← Real.exp_add]
    exact le_mul_of_one_le_right hC.le (Real.one_le_exp_iff.mpr
      (by linarith [mul_le_mul_of_nonneg_right (neg_le_abs ρ) hp,
        mul_le_mul_of_nonneg_left hP (abs_nonneg ρ)]))
  have h₁ := (le_max_left (1:ℝ) N).trans hP
  have h₂ := (le_max_right (1:ℝ) N).trans hP
  rw [norm_eq (f := f) (ν := ν) (zero_lt_one.trans_le h₁),mul_comm _ ‖_‖]
  have h₃ := (h.regular P h₂ x hx).bound z (hi hz)
  refine mul_le_mul (h₃.trans (le_max_right _ _)) ?_ (by positivity)
    (h.upper.le.trans (le_max_right _ _))
  exact (mul_le_of_le_one_right (Real.exp_pos _).le
    (Real.rpow_le_one_of_one_le_of_nonpos h₁ (neg_nonpos.mpr (h.pos z (hi hz)).le))).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_of_lt he) hp))

end Profile
end CLRT.ABC
