module

public import CLRT.Classification
public import CLRT.FirstOrder
public import CLRT.Shift

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
namespace CLRT.Oracle
open Conditional (gaussian)

variable {k : ℕ}

/-- `sec:direction`. The two-sided projection test when the direction is known. -/
def oracle (u : Fin k → ℝ) (z : ℝ) : Test (Columns k) where
  reject p := if z < |colDot u p.1| then 1 else 0
  measurable := by
    apply Measurable.ite _ measurable_const measurable_const
    refine measurableSet_lt measurable_const ?_
    unfold colDot
    fun_prop
  bounds p := by split <;> simp

/-- `sec:direction`. A unit projection of a Gaussian column is univariate normal
with the projected mean and unit variance, even when the mean is not parallel to it. -/
theorem projection_law (u : Fin k → ℝ) (hu : colSq u = 1) (m : Fin k → ℝ) :
    (gaussian m).map (colDot u) = gaussianReal (colDot u m) 1 := by
  have hk : 0 < k := by
    cases k with
    | zero => simp [colSq] at hu
    | succ n => exact Nat.succ_pos n
  let j : Fin k := ⟨0, hk⟩
  have he : colSq u = colSq (Pi.single j 1) := by
    rw [hu]
    simp [colSq, Pi.single_apply, ite_pow]
  obtain ⟨H, hH⟩ := rotate_exists _ _ he
  have hdot (v : Fin k → ℝ) : colDot u v = rotate H v j := by
    rw [← rotate_dot H, hH]
    simp [colDot, Pi.single_apply, ite_mul]
  have hfun : colDot u = Function.eval j ∘ rotate H := funext hdot
  rw [hdot m, hfun, ← Measure.map_map (measurable_pi_apply j) (rotate_measurable H),
    rotate_shift]
  exact (measurePreserving_eval (fun i => gaussianReal (rotate H m i) 1) j).map_eq

private lemma threshold_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : Measurable f) {a : ℝ} (h : μ.map f = gaussianReal a 1) (z : ℝ) :
    (∫ x, (if z < |f x| then 1 else 0 : ℝ) ∂μ) = 1 - FirstOrder.miss z a := by
  have hcut : Measurable ((Icc (-z) z)ᶜ.indicator (1 : ℝ → ℝ)) :=
    measurable_one.indicator measurableSet_Icc.compl
  rw [FirstOrder.miss_eq_prob, ← probReal_compl_eq_one_sub measurableSet_Icc,
    ← integral_indicator_one measurableSet_Icc.compl, ← h,
    integral_map_of_stronglyMeasurable hf hcut.stronglyMeasurable]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  simp only [Set.indicator, mem_compl_iff, mem_Icc, ← abs_le, not_le, Pi.one_apply]

private lemma project_first (u : Fin k → ℝ) (hu : colSq u = 1) (a : ℝ) (m : Fin k → ℝ) :
    (columnsLaw (a • u) m).map (fun p => colDot u p.1) = gaussianReal a 1 := by
  have hm : Measurable (colDot u) := by unfold colDot; fun_prop
  have hd : colDot u (a • u) = a := by
    calc
      colDot u (a • u) = a * colSq u := by
        simp only [colDot, Pi.smul_apply, smul_eq_mul, colSq, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      _ = a := by rw [hu, mul_one]
  unfold columnsLaw
  rw [show (fun p : Columns k => colDot u p.1) = colDot u ∘ Prod.fst from rfl,
    ← Measure.map_map hm measurable_fst, measurePreserving_fst.map_eq, projection_law u hu, hd]

/-- `sec:direction`. Exact power of the known-direction test, independent of
the nuisance mean of the second Gaussian column. -/
theorem oracle_power (u : Fin k → ℝ) (hu : colSq u = 1) (z a : ℝ) (m : Fin k → ℝ) :
    (∫ p, (oracle u z).reject p ∂columnsLaw (a • u) m) = 1 - FirstOrder.miss z a :=
  threshold_integral (by unfold colDot; fun_prop) (project_first u hu a m) z

/-- `sec:direction`. The scalar square-root cutoff gives the exact size α. -/
theorem oracle_size {n : ℕ} {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (u : Fin (n+1) → ℝ) (hu : colSq u = 1) (m : Fin (n+1) → ℝ) :
    (∫ p, (oracle u (zStar hα)).reject p ∂columnsLaw 0 m) = α := by
  have hs : Scalar.power (Scalar.cutoff (zStar hα)) 0 0 = 1 - FirstOrder.miss (zStar hα) 0 :=
    threshold_integral measurable_fst measurePreserving_fst.map_eq _
  rw [(zStar_spec hα).2 0] at hs
  simpa only [zero_smul, ← hs] using oracle_power u hu (zStar hα) 0 m

/-- The symmetry used in the zero first-moment argument of `sec:dirproof`. -/
theorem oracle_even (u : Fin k → ℝ) (z : ℝ) (S T : Fin k → ℝ) :
    (oracle u z).reject (-S, T) = (oracle u z).reject (S, T) := by
  simp only [oracle, colDot, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, abs_neg]

/-- `sec:direction`. Conditional on the second column, the scalar normal
acceptance formula applies for any first-column mean and unit projection. -/
theorem oracle_conditional_power (u : Fin k → ℝ) (hu : colSq u = 1) (z : ℝ)
    (s t : Fin k → ℝ) :
    (∫ x, (oracle u z).reject (x, t) ∂gaussian s) = 1 - FirstOrder.miss z (colDot u s) :=
  threshold_integral (by unfold colDot; fun_prop) (projection_law u hu s) z

end CLRT.Oracle
