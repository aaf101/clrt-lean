module

public import CLRT.CHJScoreDef

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
namespace CLRT.CHJ
open FirstOrder Inversion

variable {k : ℕ}

/-- `sec:chjproof`. Power at a coefficient and direction drawn under the
fixed-radius weights. The magnitude varies with the coefficient. -/
def pointPower (δ R : ℝ) (ψ : Test (Columns k)) (p : ℝ × (Fin k → ℝ)) :=
  ∫ y, ψ.reject y ∂columnsLaw ((R*(coefficient (prior δ) p.1).1) • p.2)
    ((R*(coefficient (prior δ) p.1).2) • p.2)

theorem pointPower_measurable (δ R : ℝ) (ψ : Test (Columns k)) :
    Measurable (pointPower δ R ψ) := by
  let f := fun p : ℝ × (Fin k → ℝ) =>
    ((R*(coefficient (prior δ) p.1).1,R*(coefficient (prior δ) p.1).2),p.2)
  have hm : Measurable f := by
    have he := (coefficient_continuous (prior δ)).measurable
    unfold f
    fun_prop
  have hg : Measurable (fun x => 1 - missAt ψ (f x).1 (f x).2) := by
    have h := (missAt_meas ψ).comp hm
    exact measurable_const.sub h
  simp only [f,missAt,sub_sub_cancel] at hg
  exact hg
/-- `sec:chjproof`. A prior draw with a unit direction and nonnull
coefficient gives an identified alternative when `R` is positive, and the
sum of the squared column means is exactly `R²`. -/
theorem point_identified (δ : ℝ) {R : ℝ} (hR : 0 < R) (p : ℝ × (Fin k → ℝ))
    (hβ : p.1 ≠ 0) (hu : colSq p.2 = 1) :
    let m := (R*(coefficient (prior δ) p.1).1) • p.2
    let v := (R*(coefficient (prior δ) p.1).2) • p.2
    m ≠ 0 ∧ colSq m + colSq v = R^2 := by
  intro m v
  have he : (coefficient (prior δ) p.1).1 ≠ 0 :=
    div_ne_zero (((prior δ).identified_iff p.1 1).mpr ⟨one_ne_zero,hβ⟩) (axisNorm_pos _ _).ne'
  refine ⟨?_,?_⟩
  · have hu' : p.2 ≠ 0 := fun h => zero_ne_one (((colSq_eq_zero _).mpr h).symm.trans hu)
    exact smul_ne_zero (mul_ne_zero hR.ne' he) hu'
  · simp only [m,v,colSq_smul,hu,mul_one,mul_pow,← mul_add,coefficient_unit]

end CLRT.CHJ
