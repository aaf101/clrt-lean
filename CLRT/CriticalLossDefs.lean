module

public import CLRT.LossApprox
public import CLRT.ABCLagBounds
public import CLRT.CriticalGainAmplitude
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

/-- Null data and path coordinates at the zero-angle boundary of `eq:ABC`. -/
abbrev LossBase (k : ℕ) := Columns k × ℝ × ℝ

def lossBaseLaw (k : ℕ) : Measure (LossBase k) :=
  (columnsLaw 0 0).prod ((volume.restrict (Ioc 0 1)).prod (volume.restrict (Ioc 0 1)))

instance (k : ℕ) : IsFiniteMeasure (lossBaseLaw k) := by
  unfold lossBaseLaw
  infer_instance

theorem lossBaseLaw_mem (k : ℕ) :
    ∀ᵐ p ∂lossBaseLaw k, p.2.1 ∈ Icc (0:ℝ) 1 ∧ p.2.2 ∈ Icc (0:ℝ) 1 := by
  have h : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 1), t ∈ Icc (0:ℝ) 1 :=
    (ae_restrict_mem measurableSet_Ioc).mono (fun _ ht => Ioc_subset_Icc_self ht)
  exact Measure.quasiMeasurePreserving_snd.ae
    ((Measure.quasiMeasurePreserving_fst.ae h).and (Measure.quasiMeasurePreserving_snd.ae h))

/-- Angular cutoff for each conditional loss kernel in `sec:logproof`. -/
def lossCut (v η R : ℝ) (p : LossBase k) :=
  if R ≤ colSq p.1.2/2 ∧ colSq p.1.1 ≤ 16*colSq p.1.2 then
    Real.exp (-η*(colSq p.1.2/2)) else v

/-- The loss before multiplication by the angular power in `eq:ABC`. -/
def lossAngle (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns (n+2)))
    (K : ℂ → ℝ → ℝ → ℂ) (i : ℕ) (σ : ℝ) (p : LossBase (n+2)) (z : ℂ) (x : ℝ) :=
  (lossFactor n hα ψ i (p.1,x,p.2):ℂ) * K z (lossPhase n α i σ (p.1,x,p.2)) x

theorem lossCut_mem (hv : 0 < v) (hη : 0 < η) (hR : Real.exp (-η*R) ≤ v)
    (p : LossBase k) : lossCut v η R p ∈ Ioc 0 v := by
  unfold lossCut
  split
  · rename_i h
    exact ⟨Real.exp_pos _,(Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left h.1 (neg_nonpos.mpr hη.le))).trans hR⟩
  · exact ⟨hv,le_rfl⟩

theorem lossCut_measurable (k : ℕ) (v η R : ℝ) :
    Measurable (lossCut (k := k) v η R) := by
  unfold lossCut colSq
  refine Measurable.ite ?_ (by fun_prop) measurable_const
  rw [Set.ofPred_and]
  apply MeasurableSet.inter <;> apply measurableSet_le <;> fun_prop

theorem lossPhase_zero (n : ℕ) (α : ℝ) (i : ℕ) (σ : ℝ) (p : LossBase (n+2)) :
    lossPhase n α i σ (p.1,0,p.2) = colSq p.1.2 / 2 := by
  simp [lossPhase,pathPhase,phase]

end CLRT.ABC

