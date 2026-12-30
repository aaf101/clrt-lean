module

public import CLRT.ABCLossSide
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

theorem angleLaw_ne_zero {a : ℝ} (ha : 0 < a) : angleLaw a ≠ 0 := by
  intro he
  have h := congrArg (fun μ : Measure (ℝ × ℝ × ℝ) =>
    μ (univ ×ˢ univ ×ˢ univ)) he
  simp only [angleLaw, Measure.prod_prod, Measure.restrict_apply_univ, Real.volume_Ioc,
    sub_zero, ENNReal.ofReal_one, mul_one, FunLike.coe_zero, Pi.zero_apply] at h
  exact (ENNReal.ofReal_pos.mpr ha).ne' h

theorem lossLaw_slice {k : ℕ} {a : ℝ} (ha : a ∈ Ioc (0:ℝ) v)
    {g : Columns k × ℝ × ℝ × ℝ → ℂ} (hi : Integrable g (lossLaw k v)) :
    ∃ u : ℝ × ℝ × ℝ, u.1 ∈ Ioc (0:ℝ) a ∧ u.2.1 ∈ Ioc (0:ℝ) 1 ∧
      u.2.2 ∈ Ioc (0:ℝ) 1 ∧ Integrable (fun p => g (p,u)) (columnsLaw 0 0) := by
  have hm : lossLaw k a ≤ lossLaw k v :=
    Measure.prod_mono le_rfl (Measure.prod_mono
      (Measure.restrict_mono_set _ (Ioc_subset_Ioc_right ha.2)) le_rfl)
  have := ae_neBot.mpr (angleLaw_ne_zero ha.1)
  obtain ⟨u,hu,hiu⟩ := ((angleLaw_mem a).and (hi.mono_measure hm).prod_left_ae).exists
  exact ⟨u,hu.1,hu.2.1,hu.2.2,hiu⟩

theorem gap_measurable (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns (n+2))) :
    Measurable (gap n hα ψ) := by
  have hm := ψ.measurable
  have hm' := (clrtLevel n hα).1.measurable
  have hy := (stats_data n hα).ym
  have hY := (stats_bound n hα).ym
  unfold gap
  fun_prop

theorem gap_mem (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns (n+2)))
    (p : Columns (n+2)) :
    gap n hα ψ p ∈ Icc (0:ℝ) ((1+knownCritical n α 0) * (1+colSq p.1+colSq p.2)^2) := by
  simpa only [lossFactor, gap, ite_true, mul_one] using
    lossFactor_mem n hα ψ 1 (p,0,0,0) ⟨le_rfl,zero_le_one⟩

theorem gap_le_factor (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns (n+2)))
    (i : ℕ) (p : Columns (n+2) × ℝ × ℝ × ℝ) (hq : 2 ≤ colSq p.1.2)
    (hx : p.2.1 ≤ 1/2) : gap n hα ψ p.1 ≤ lossFactor n hα ψ i p := by
  refine le_mul_of_one_le_right (gap_mem n hα ψ p.1).1 ?_
  split
  · exact le_rfl
  · nlinarith

/-- For a whole interval of angles below a fixed cutoff the loss profile
has the required exponential lower bound at large values of q. -/
theorem Profile.loss_lower (h : Profile V s id ν v b M N K) (ht : (t:ℂ) ∈ V)
    (hρ : ρ ∈ Ioo (0:ℝ) t) :
    ∃ a ∈ Ioc (0:ℝ) v, a ≤ 1/2 ∧ ∃ Q ≥ (2:ℝ), ∀ q ≥ Q,
      ∀ x ∈ Ioc (0:ℝ) a, ∀ P : ℝ, |P - q/2| ≤ 36 * Real.sqrt x * q →
        Real.exp (ρ*q/2) ≤ ‖K t P x‖ := by
  obtain ⟨η,hη,hη'⟩ := exists_between hρ.2
  have hp := hρ.1.trans hη
  obtain ⟨B,hB⟩ := eventually_atTop.1 (h.eventually_lower ht (ρ := η) hη')
  let δ := (η-ρ)/(72*η)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hη) (by positivity)
  have hδ' : η*(1/2-36*δ) = ρ/2 := by
    unfold δ
    field_simp
    ring
  have hv := h.angle.1
  refine ⟨min v (min (1/2) (δ^2)),⟨by positivity,min_le_left _ _⟩,
    (min_le_right _ _).trans (min_le_left _ _),max 2 (2*η*B/ρ),le_max_left _ _,?_⟩
  intro q hq x hx P hP
  have hq' := (le_max_left _ _).trans hq
  have hq'' := (div_le_iff₀ hρ.1).mp ((le_max_right _ _).trans hq)
  have hx' := Real.sqrt_le_iff.mpr ⟨hδ.le,
    hx.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hu : (1/2-36*δ)*q ≤ P := by
    linarith [abs_le.mp hP,mul_le_mul_of_nonneg_right hx' (show 0 ≤ q by linarith)]
  have hz := mul_le_mul_of_nonneg_left hu hp.le
  rw [← mul_assoc,hδ'] at hz
  have hb : B ≤ P := le_of_mul_le_mul_left (by linarith only [hq'',hz]) hp
  exact (Real.exp_le_exp.mpr (by linarith only [hz] : ρ*q/2 ≤ η*P)).trans
    (hB P hb x ⟨hx.1.le,hx.2.trans (min_le_left _ _)⟩)

end CLRT.ABC
