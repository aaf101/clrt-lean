module

public import CLRT.VolterraTriangle
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Laplace and power weights on the common lag interval

The weight multiplying the n-th row of `eq:volterra` is independent
of t after grouping the two Laplace variables by their sum.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
namespace CLRT.Volterra

/-- The product weight on the triangle in `lem:flat`. -/
def weightedLag (ω : ℂ) (q : ℝ) (F : ℝ → ℝ → ℂ) (ξ r : ℝ) : ℂ :=
  (Real.exp (-q*ξ/2):ℂ) * (ξ:ℂ)^(ω-1) * ((Real.exp (-q*r/2):ℂ) * F ξ r)

variable {d : ℝ} {F : ℝ → ℝ → ℂ} {ω : ℂ} {q : ℝ}

private theorem lag_product (ω : ℂ) (q : ℝ) (F : ℝ → ℝ → ℂ)
    {t η : ℝ} (ht : 0 ≤ t) :
    weightedLag ω q F (t*η) ((1-t)*η) =
      (Real.exp (-q*η/2):ℂ) * (η:ℂ)^(ω-1) *
        ((t:ℂ)^(ω-1) * F (t*η) ((1-t)*η)) := by
  have he : (Real.exp (-q*(t*η)/2):ℂ) * Real.exp (-q*((1-t)*η)/2) =
      Real.exp (-q*η/2) := by
    rw [← Complex.ofReal_mul,← Real.exp_add]
    congr 2
    ring
  rw [weightedLag,Complex.ofReal_mul,
    Complex.ofReal_mul_cpow ht,← he]
  ring

/-- `lem:flat`. The power and Laplace weights factor out of the
inner integral in exactly the form needed by `eq:volterra`. -/
theorem triangle_weighted (hd : 0 ≤ d)
    (hi : IntegrableOn (Function.uncurry (weightedLag ω q F)) (lagTriangle d)) :
    (∫ ξ in (0:ℝ)..d, (Real.exp (-q*ξ/2):ℂ) * (ξ:ℂ)^(ω-1) *
      ∫ r in (0:ℝ)..d-ξ, (Real.exp (-q*r/2):ℂ) * F ξ r) =
    ∫ η in (0:ℝ)..d, (Real.exp (-q*η/2):ℂ) * (η:ℂ)^(ω-1) *
      ((η:ℂ) * ∫ t in (0:ℝ)..1, (t:ℂ)^(ω-1) * F (t*η) ((1-t)*η)) := by
  have he := triangle_integral hd hi
  have hs (ξ : ℝ) : (∫ r in (0:ℝ)..d-ξ, weightedLag ω q F ξ r) =
      (Real.exp (-q*ξ/2):ℂ) * (ξ:ℂ)^(ω-1) *
        ∫ r in (0:ℝ)..d-ξ, (Real.exp (-q*r/2):ℂ) * F ξ r :=
    intervalIntegral.integral_const_mul _ _
  simp_rw [hs] at he
  refine he.trans (intervalIntegral.integral_congr ?_)
  intro η _
  dsimp only
  rw [mul_left_comm _ (η:ℂ)]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  exact lag_product ω q F ht.1

theorem lagTriangle_subset (d : ℝ) : lagTriangle d ⊆ Icc 0 d ×ˢ Icc 0 d :=
  fun _ h => ⟨⟨h.1,(le_add_of_nonneg_right h.2.1).trans h.2.2⟩,
    h.2.1,(le_add_of_nonneg_left h.1).trans h.2.2⟩

theorem compact_lagTriangle (d : ℝ) : IsCompact (lagTriangle d) := by
  apply (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset _ (lagTriangle_subset d)
  exact (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le (continuous_fst.add continuous_snd) continuous_const))

/-- `lem:flat`. For a continuous density on the triangle, the only
singularity is integrable as soon as the exponent has positive real part. -/
theorem weightedLag_integrable (q : ℝ) (hd : 0 ≤ d) (hω : 0 < ω.re)
    (hf : ContinuousOn (Function.uncurry F) (lagTriangle d)) :
    IntegrableOn (Function.uncurry (weightedLag ω q F)) (lagTriangle d) := by
  have hi : Integrable (fun ξ : ℝ => (ξ:ℂ)^(ω-1)) (volume.restrict (Icc 0 d)) := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hd).mp
    apply intervalIntegral.intervalIntegrable_cpow'
    rw [Complex.sub_re,Complex.one_re]
    linarith
  have hj := hi.comp_fst (volume.restrict (Icc (0:ℝ) d))
  rw [Measure.prod_restrict] at hj
  have hk : IntegrableOn (fun p : ℝ × ℝ => (p.1:ℂ)^(ω-1)) (lagTriangle d) :=
    IntegrableOn.mono_set hj (lagTriangle_subset d)
  have hξ : Continuous (fun p : ℝ × ℝ => (Real.exp (-q*p.1/2):ℂ)) := by fun_prop
  have hr : Continuous (fun p : ℝ × ℝ => (Real.exp (-q*p.2/2):ℂ)) := by fun_prop
  exact (IntegrableOn.continuousOn_mul hξ.continuousOn hk (compact_lagTriangle d)
    ).mul_continuousOn (hr.continuousOn.mul hf) (compact_lagTriangle d)

end CLRT.Volterra
