module

public import CLRT.AnnulusProfileFar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Truncation and integrated clipping costs on the critical annulus in `sec:rapid`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff
namespace CLRT.Annulus
open Real

variable {C x y a b B : ℝ} {ν J : ℕ} {U : ℝ → ℝ}

variable {l : ℝ}

theorem taper_smooth (l : ℝ) : ContDiff ℝ ∞ (taper l) :=
  smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.div_const l))

theorem taper_range (l x : ℝ) : taper l x ∈ Icc (0:ℝ) 1 :=
  ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩

theorem taper_eq_one (hl : 0 < l) (hx : x ≤ l) : taper l x = 1 :=
  smoothTransition.one_of_one_le (by linarith [(div_le_one hl).mpr hx])

theorem taper_eq_zero (hl : 0 < l) (hx : 2*l ≤ x) : taper l x = 0 :=
  smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((le_div_iff₀ hl).mpr hx))


/-- Every derivative of the taper has the scale used in `sec:rapid`, uniformly in
the truncation radius. -/
theorem taper_control (j : ℕ) : ∃ K : ℝ, 0 < K ∧ ∀ l > 0, ∀ x ≥ (0:ℝ),
    |iteratedDeriv j (taper l) x| * x^j ≤ K := by
  have hc := (taper_smooth 1).continuous_iteratedDeriv j (by simp)
  obtain ⟨K,hK⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 2)).exists_bound_of_continuousOn
    (hc.mul (continuous_id.pow j)).continuousOn
  refine ⟨max 1 K,by positivity,fun l hl x hx => ?_⟩
  rcases le_or_gt x (2*l) with h|h
  · have he : taper l = fun t => taper 1 (l⁻¹*t) := by
      funext t
      simp only [taper,div_one,inv_mul_eq_div]
    have hh : l⁻¹*x ∈ Icc (0:ℝ) 2 :=
      ⟨by positivity, by rw [inv_mul_eq_div,div_le_iff₀ hl]; exact h⟩
    have hb := hK _ hh
    simp only [Pi.mul_apply, Pi.pow_apply, id_eq] at hb
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hh.1 j),mul_pow] at hb
    rw [he,iteratedDeriv_comp_const_mul ((taper_smooth 1).of_le (by simp)),abs_mul,
      abs_of_pos (by positivity : 0 < (l⁻¹)^j),mul_comm]
    exact (le_of_eq (by ring : x^j * ((l⁻¹)^j * |iteratedDeriv j (taper 1) (l⁻¹*x)|) =
      |iteratedDeriv j (taper 1) (l⁻¹*x)| * ((l⁻¹)^j*x^j))).trans (hb.trans (le_max_right _ _))
  · have hh : taper l =ᶠ[𝓝 x] fun _ => 0 :=
      (lt_mem_nhds h).mono fun _ hy => taper_eq_zero hl hy.le
    rw [hh.iteratedDeriv_eq j, iteratedDeriv_const]
    simp


/-- Integrated error from the transition annulus in `sec:rapid`. -/
theorem taper_integral (ν : ℕ) (hB : 0 < B) (hl : 0 < l) :
    |∫ t in (l/2)..(4*l), t^ν * ((t/B)^ν)⁻¹ * (t^2)⁻¹| ≤ 2*B^ν/l := by
  have hh : 0 < l/2 := by positivity
  have hm : l/2 ≤ 4*l := by linarith
  have hp : ∀ t ∈ Icc (l/2) (4*l), 0 < t := fun t ht => hh.trans_le ht.1
  have hc : ContinuousOn (fun t => t^ν * ((t/B)^ν)⁻¹ * (t^2)⁻¹) (Icc (l/2) (4*l)) := by
    apply ContinuousOn.mul
    · apply ContinuousOn.mul (continuousOn_id.pow _)
      exact (continuousOn_id.div_const _ |>.pow _).inv₀
        (fun t ht => (pow_pos (div_pos (hp t ht) hB) ν).ne')
    · exact (continuousOn_id.pow 2).inv₀ fun t ht => (pow_pos (hp t ht) 2).ne'
  refine (inverse_square_bound (pow_pos hB ν).le hh hm hc ?_).trans_eq (by ring)
  intro t ht
  have ht₀ := hp t ht
  rw [abs_of_pos (by positivity),div_pow]
  exact le_of_eq (by field_simp)

end CLRT.Annulus
