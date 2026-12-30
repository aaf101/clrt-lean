module

public import CLRT.OracleConditional
public import CLRT.OracleDerivative
public import CLRT.OracleAngularLimit
public import CLRT.OracleBound

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory
namespace CLRT.Oracle
open FirstOrder
open Conditional (gaussian)

variable {n k : ℕ} {α : ℝ}

theorem miss_measurable : Measurable (Function.uncurry miss) := by
  let E := {p : (ℝ × ℝ) × ℝ | -p.1.1 ≤ p.2 ∧ p.2 ≤ p.1.1}
  have he : MeasurableSet E :=
    (measurableSet_le (measurable_fst.fst.neg) measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst.fst)
  let f := E.indicator (fun p => gaussianPDFReal p.1.2 1 p.2)
  have hf : Measurable f := by
    apply Measurable.indicator _ he
    unfold gaussianPDFReal
    fun_prop
  have hh : Function.uncurry miss = fun p => ∫ x, f (p,x) := by
    funext p
    rw [Function.uncurry,miss,← integral_indicator measurableSet_Icc]
    rfl
  rw [hh]
  exact hf.stronglyMeasurable.integral_prod_right'.measurable


def sliceError (n : ℕ) (α a b : ℝ) (u : Fin (n+2) → ℝ) (p : Columns (n+2)) :=
  let T := b • u + p.2
  let q := colSq T
  let d := perp (lineUnit T) (a • u + p.1)
  miss (Real.sqrt (knownCritical n α q * (1 - d/(q+knownCritical n α q)))) (a * cosLine u T)

theorem slice_integrable (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (a b : ℝ) (u : Fin (n+2) → ℝ) :
    Integrable (sliceError n α a b u) (columnsLaw 0 0) := by
  let f (p : Columns (n+2)) := b • u + p.2
  let g (p : Columns (n+2)) := colSq (f p)
  have hg : Measurable g := by unfold g f colSq; fun_prop
  have hc := (knownCritical_measurable n hα).comp hg
  have hd : Measurable (fun p => perp (lineUnit (f p)) (a • u + p.1)) := by
    unfold perp lineUnit f colDot colSq
    fun_prop
  have ht : Measurable (fun p => a * cosLine u (f p)) := by
    unfold cosLine f colDot colSq
    fun_prop
  have hm : Measurable (sliceError n α a b u) :=
    miss_measurable.comp ((hc.mul (measurable_const.sub (hd.div (hg.add hc)))).sqrt.prodMk ht)
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun p => ?_)
  unfold sliceError
  dsimp only
  rw [miss_eq_prob,Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
  exact measureReal_le_one


private theorem nonzero_shift (v : Fin (n+2) → ℝ) :
    ∀ᵐ t ∂gaussian 0, 0 < colSq (v+t) := by
  have h : ∀ᵐ t ∂gaussian (0 : Fin (n+2) → ℝ), colSq t ≠ 0 := by
    simpa [Conditional.quadratic,colSq,Function.eval] using
      (Conditional.boundary_null (fun _ : Fin (n+2) => 1) rfl 0)
  have ht := (Conditional.gaussian_ac v 0).ae_le h
  rw [← shifted_gaussian v] at ht
  exact (ae_of_ae_map (measurable_const.add measurable_id).aemeasurable ht).mono
    fun _ he => lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm he)


/-- Averaging the scalar normal probability over the two independent
noise columns gives the exact error in `sec:dirproof`. -/
theorem slice_eq (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (a b : ℝ) (u : Fin (n+2) → ℝ) :
    1 - meanPower (knownRule n hα) a b u =
      ∫ p, sliceError n α a b u p ∂columnsLaw 0 0 := by
  let ψ := asTest (knownRule n hα) (n+2)
  let v := b • u
  let F := fun T => ∫ s, ψ.reject (s,T) ∂gaussian (a • u)
  have hf := ψ.integrable ((gaussian (a • u)).prod (gaussian v))
  have hF : Integrable F (gaussian v) := hf.integral_prod_right
  have hm : Measurable (fun t => v+t) := measurable_const.add measurable_id
  rw [← shifted_gaussian v] at hF
  have he : meanPower (knownRule n hα) a b u = ∫ t, F (v+t) ∂gaussian 0 := by
    change (∫ y, ψ.reject y ∂(gaussian (a • u)).prod (gaussian v)) = _
    rw [integral_prod_symm _ hf]
    change (∫ T, F T ∂gaussian v) = _
    rw [← shifted_gaussian v]
    exact integral_map hm.aemeasurable hF.aestronglyMeasurable
  rw [he,columnsLaw,integral_prod_symm _ (slice_integrable n hα a b u)]
  have hc : (1:ℝ) = ∫ _t : Fin (n+2) → ℝ, (1:ℝ) ∂gaussian 0 := by simp
  conv_lhs => lhs; rw [hc]
  have hi : Integrable (fun t => F (v+t)) (gaussian 0) := hF.comp_measurable hm
  rw [← integral_sub (integrable_const _) hi]
  exact integral_congr_ae ((nonzero_shift v).mono fun t ht => cond_miss_eq n hα a u (v+t) ht)

end CLRT.Oracle
