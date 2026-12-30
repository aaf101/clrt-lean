module

public import CLRT.SwapGaussianTilt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace CLRT.Upper
open Conditional (gaussian)
variable {k : ℕ}

private theorem scaled_law (r : ℝ) :
    (gaussian (0 : Fin k → ℝ)).map (fun t => r • t) =
      Measure.pi fun _ : Fin k => gaussianReal 0 (Real.toNNReal (r^2)) := by
  have hf (i : Fin k) : AEMeasurable (fun x : ℝ => r*x) (gaussianReal 0 1) := by fun_prop
  have he : Real.toNNReal (r^2) = NNReal.mk (r^2) (sq_nonneg _) := by
    apply NNReal.eq
    exact Real.coe_toNNReal _ (sq_nonneg _)
  change (gaussian (0 : Fin k → ℝ)).map (fun x i => r * x i) = _
  simpa only [gaussian,Pi.zero_apply,gaussianReal_map_const_mul,mul_zero,mul_one,he]
    using (Measure.pi_map_pi (μ := fun _ : Fin k => gaussianReal 0 1)
      (f := fun _ x => r*x) hf)

private theorem contraction_eq {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) {A : Set (Fin k → ℝ)}
    (hA : MeasurableSet A) :
    ∃ s : ℝ, 0 < s ∧
      (∫ x, Real.exp (-s * colSq x) * A.indicator (1 : (Fin k → ℝ) → ℝ) x ∂gaussian 0) =
        r^k * (gaussian 0).real ((fun x => r • x) ⁻¹' A) := by
  let s := ((r^2)⁻¹-1)/2
  have hr₀ := hr.1
  have hr₁ : r^2 < 1 := by nlinarith [hr.2]
  have hs : 0 < s := div_pos
    (sub_pos.mpr ((one_lt_inv₀ (by positivity : 0 < r^2)).mpr hr₁)) (by norm_num)
  have he : 1+2*s = (r^2)⁻¹ := by unfold s; ring
  have ht : Swap.tiltedVariance s = Real.toNNReal (r^2) := by
    rw [Swap.tiltedVariance,he,inv_inv]
  refine ⟨s,hs,?_⟩
  rw [Swap.tilt_q _ hs,he,ht,Real.sqrt_inv,Real.sqrt_sq hr₀.le,inv_inv,
    (colSq_eq_zero _).mpr rfl,mul_zero,Real.exp_zero,mul_one]
  simp only [Pi.zero_apply,zero_div]
  have hm : Measurable (fun x : Fin k → ℝ => r • x) := by fun_prop
  rw [← scaled_law,integral_indicator_one hA,measureReal_def,
    Measure.map_apply hm hA,measureReal_def]

/-- `sec:logproof`. Contracting a set by a positive factor below one
retains at least the volume ratio of its Gaussian probability. -/
theorem contraction {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) {A : Set (Fin k → ℝ)}
    (hA : MeasurableSet A) :
    r^k * (gaussian 0).real ((fun x => r • x) ⁻¹' A) ≤ (gaussian 0).real A := by
  obtain ⟨s,hs,he⟩ := contraction_eq hr hA
  let f := A.indicator (1 : (Fin k → ℝ) → ℝ)
  let g := fun x => Real.exp (-s * colSq x) * f x
  have hf : Integrable f (gaussian 0) := (integrable_const _).indicator hA
  have hu (x) : 0 ≤ g x ∧ g x ≤ f x := by
    have h₁ : 0 ≤ f x := indicator_nonneg (fun _ _ => zero_le_one) _
    refine ⟨mul_nonneg (Real.exp_pos _).le h₁,mul_le_of_le_one_left h₁ ?_⟩
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hg : Integrable g (gaussian 0) := by
    apply hf.mono'
    · have hm : Measurable f := measurable_one.indicator hA
      apply Measurable.aestronglyMeasurable
      unfold g colSq
      fun_prop
    · exact ae_of_all _ fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (hu x).1]
        exact (hu x).2
  rw [← he,← integral_indicator_one hA]
  exact integral_mono hg hf fun x => (hu x).2

private theorem strip_small {c w : ℝ} (hc : 0 < c) (hw : 0 < w) (hwc : w < c)
    {H : (Fin k → ℝ) → ℝ} (hm : Measurable H)
    (hh : ∀ r : ℝ, ∀ x, H (r • x) = r^2 * H x) :
    (gaussian 0).real {x | c-w < H x ∧ H x ≤ c} ≤ (k:ℝ) * (w/c) := by
  let A := {x | H x ≤ c}
  let B := {x | H x ≤ c-w}
  let r := 1 - w/c
  have hr : r ∈ Ioo (0:ℝ) 1 :=
    ⟨sub_pos.mpr ((div_lt_one hc).mpr hwc),sub_lt_self _ (div_pos hw hc)⟩
  have hB : MeasurableSet B := measurableSet_le hm measurable_const
  have hsub : B ⊆ A := fun _ h => le_trans h (sub_le_self _ hw.le)
  have he : {x | c-w < H x ∧ H x ≤ c} = A \ B := by
    ext x
    simp only [A,B,mem_sdiff,mem_ofPred_eq,not_le,and_comm]
  have hA : A ⊆ ((fun x => r • x) ⁻¹' B) := by
    intro x hx
    change H (r • x) ≤ c-w
    rw [hh]
    calc
      _ ≤ r^2 * c := mul_le_mul_of_nonneg_left hx (sq_nonneg _)
      _ ≤ r * c := mul_le_mul_of_nonneg_right
        (by rw [sq]; exact mul_le_of_le_one_right hr.1.le hr.2.le) hc.le
      _ = c-w := by rw [show r = 1-w/c from rfl,sub_mul,one_mul,div_mul_cancel₀ _ hc.ne']
  have hl := (mul_le_mul_of_nonneg_left (measureReal_mono hA (μ := gaussian 0))
    (pow_nonneg hr.1.le k)).trans (contraction hr hB)
  have h₁ : 1-(k:ℝ)*(w/c) ≤ r^k := by
    have ht : -2 ≤ -(w/c) := by linarith only [(div_lt_one hc).mpr hwc]
    simpa only [r,sub_eq_add_neg,mul_neg] using one_add_mul_le_pow ht k
  have h₂ := mul_le_mul_of_nonneg_right h₁
    (measureReal_nonneg (μ := gaussian 0) (s := A))
  have h₃ := mul_le_mul_of_nonneg_left (measureReal_le_one (μ := gaussian 0) (s := A))
    (show 0 ≤ (k:ℝ)*(w/c) by positivity)
  rw [he,measureReal_sdiff hsub hB]
  linarith only [hl,h₂,h₃]

/-- `sec:logproof`. A strip just inside a quadratic boundary has
Gaussian mass at most dimension times relative width. No eigenvalue
lower bound or density bound for the projection coordinate is required. -/
theorem strip_mass (hk : 1 ≤ k) {c w : ℝ} (hc : 0 < c) (hw : 0 < w)
    {H : (Fin k → ℝ) → ℝ} (hm : Measurable H)
    (hh : ∀ r : ℝ, ∀ x, H (r • x) = r^2 * H x) :
    (gaussian 0).real {x | c-w < H x ∧ H x ≤ c} ≤ (k:ℝ) * (w/c) := by
  rcases lt_or_ge w c with h | h
  · exact strip_small hc hw h hm hh
  exact measureReal_le_one.trans (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hk)
    ((one_le_div hc).mpr h))

end CLRT.Upper
