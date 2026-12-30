module

public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Positive sums as a single integral

The finitely many kernels in `lem:singularity` may live on different
sample spaces. Tag each observation by its component so all kernels
share a common measure without identifying any of their domains.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
namespace CLRT.Singularity

variable {ι : Type*} {Ω : ι → Type*} [m : ∀ i, MeasurableSpace (Ω i)]

/-- The sample space for a disjoint sum in `lem:singularity`. -/
def disjoint (μ : ∀ i, Measure (Ω i)) : Measure (Σ i, Ω i) :=
  Measure.sum (fun i => (μ i).map (Sigma.mk i))

private theorem tag (i : ι) : MeasurableEmbedding (Sigma.mk i : Ω i → Sigma Ω) := by
  have hinj : Function.Injective (Sigma.mk i : Ω i → Sigma Ω) := by
    intro x y h
    simpa using h
  refine ⟨hinj,measurable_iff_le_map.mpr (iInf_le _ i),?_⟩
  intro s hs
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro j
  change MeasurableSet ((Sigma.mk j : Ω j → Sigma Ω) ⁻¹' (Sigma.mk i '' s))
  by_cases hij : i = j
  · subst j
    rwa [hinj.preimage_image]
  · have he : (Sigma.mk j : Ω j → Sigma Ω) ⁻¹' (Sigma.mk i '' s) = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro p ⟨q,_,h⟩
      exact hij (congrArg Sigma.fst h)
    rw [he]
    exact MeasurableSet.empty

/-- `lem:singularity`. Almost-everywhere strong measurability on the
disjoint union is equivalent to the componentwise condition. -/
theorem measurable_disjoint [Countable ι] {E : Type*} [NormedAddCommGroup E]
    (μ : ∀ i, Measure (Ω i)) (f : (Σ i, Ω i) → E) :
    AEStronglyMeasurable f (disjoint μ) ↔
      ∀ i, AEStronglyMeasurable (fun p => f ⟨i,p⟩) (μ i) := by
  rw [disjoint,aestronglyMeasurable_sum_measure_iff]
  exact forall_congr' fun i => (tag i).aestronglyMeasurable_map_iff

/-- `lem:singularity`. A finite disjoint sum is integrable exactly
when each summand is integrable. -/
theorem integrable_disjoint [Finite ι] {E : Type*} [NormedAddCommGroup E]
    (μ : ∀ i, Measure (Ω i)) (f : (Σ i, Ω i) → E) :
    Integrable f (disjoint μ) ↔ ∀ i, Integrable (fun p => f ⟨i,p⟩) (μ i) := by
  let := Fintype.ofFinite ι
  rw [disjoint,Measure.sum_fintype,integrable_finsetSum_measure]
  simp only [Finset.mem_univ,forall_true_left]
  exact forall_congr' fun i => (tag i).integrable_map_iff

/-- `lem:singularity`. The single integral equals the finite sum,
including for complex-valued kernels. -/
theorem integral_disjoint [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : ∀ i, Measure (Ω i)) (f : (Σ i, Ω i) → E)
    (h : ∀ i, Integrable (fun p => f ⟨i,p⟩) (μ i)) :
    (∫ p, f p ∂disjoint μ) = ∑ i, ∫ p, f ⟨i,p⟩ ∂μ i := by
  rw [disjoint,Measure.sum_fintype,integral_finsetSum_measure
    (fun i _ => (tag i).integrable_map_iff.mpr (h i))]
  exact Finset.sum_congr rfl (fun i _ => (tag i).integral_map f)

end CLRT.Singularity
