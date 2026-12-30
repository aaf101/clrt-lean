module

public import CLRT.CriticalLoss
public import CLRT.CriticalMake
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology CLRT.Volterra
open CLRT.ABC
namespace CLRT.Critical
variable {U : Set ℂ} {s F : ℂ → ℂ} {w : ℂ → ℕ → ℝ → ℂ}
  {ν ε D v t q ξ c d p : ℝ}

variable {n k i : ℕ} {α x η σ R : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}
  {ψ : Test (Columns (n+2))} {z : ℂ}
variable {r b M δ P₀ N : ℝ}

/-- Retained loss data for the endpoint terms in `sec:rapid`. -/
def lossB (k : ℕ) (R : ℝ) := {p : LossBase k | R ≤ colSq p.1.2 / 2 ∧
  colSq p.1.1 ≤ 16 * colSq p.1.2}

/-- Interior terms are restricted to the two unit path intervals in `eq:ABC`. -/
def lossJ (k : ℕ) (v η R : ℝ) := {p : LossBase k × ℝ |
  p.1.2.1 ∈ Icc (0:ℝ) 1 ∧ p.1.2.2 ∈ Icc (0:ℝ) 1 ∧
  p.2 ∈ Ioc (lossCut v η R p.1) v}

theorem lossJ_measurable (k : ℕ) (v η R : ℝ) : MeasurableSet (lossJ k v η R) := by
  have h₁ : Measurable (fun p : LossBase k × ℝ => p.1.2.1) := by fun_prop
  have h₂ : Measurable (fun p : LossBase k × ℝ => p.1.2.2) := by fun_prop
  exact (h₁ measurableSet_Icc).inter ((h₂ measurableSet_Icc).inter
    ((measurableSet_lt ((lossCut_measurable k v η R).comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)))

theorem lossJ_paths (k : ℕ) (v η R : ℝ) :
    ∀ᵐ p ∂lossBaseLaw k, ∀ x, (p,x) ∈ lossJ k v η R ↔ x ∈ Ioc (lossCut v η R p) v := by
  filter_upwards [lossBaseLaw_mem k] with p hp
  exact fun _ => ⟨fun h => h.2.2,fun h => ⟨hp.1,hp.2,h⟩⟩

theorem lossJ_mem {p : LossBase k × ℝ} (hp : p ∈ lossJ k v η R) :
    p.1 ∈ lossB k R ∧ p.2 ∈ Ioc (0:ℝ) v := by
  have h := hp.2.2
  unfold lossCut at h
  split at h
  · rename_i hb
    exact ⟨hb,(Real.exp_pos _).trans h.1,h.2⟩
  · exact False.elim (h.1.not_ge h.2)

private theorem lossJ_lower (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (i : ℕ)
    (hσ : σ ∈ Icc (-1:ℝ) 1) (hR : knownCritical n α 0 ≤ R)
    (hv' : Real.sqrt v ≤ 1/256) (p : LossBase (n+2) × ℝ) (hp : p ∈ lossJ (n+2) v η R) :
    colSq p.1.1.2/4 ≤ lossPhase n α i σ (p.1.1,p.2,p.1.2) :=
  lossPhase_lower n hα i hσ hR hv' p.1 (lossJ_mem hp).1.1 (lossJ_mem hp).1.2 hp.1 hp.2.1
    (Ioc_subset_Icc_self (lossJ_mem hp).2)

/-- Conditional loss data, cutoffs and nonnegative weights for `eq:ABC`
at the critical scale. -/
def lossLayout (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns (n+2)))
    (i : ℕ) (hσ : σ ∈ Icc (-1:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) (hη : 0 < η)
    (hR : knownCritical n α 0 ≤ R) (hv' : Real.sqrt v ≤ 1/256) (hcut : Real.exp (-η*R) ≤ v) :
    Layout (LossBase (n+2)) v where
  μ := lossBaseLaw (n+2)
  finite := inferInstance
  P p x := lossPhase n α i σ (p.1,x,p.2)
  W p x := lossFactor n hα ψ i (p.1,x,p.2)
  d := lossCut v η R
  B := lossB (n+2) R
  J := lossJ (n+2) v η R
  cut := lossCut_mem hv.1 hη hcut
  outside p hp := by
    unfold lossCut
    exact ite_eq_right (show ¬ (R ≤ colSq p.1.2/2 ∧ colSq p.1.1 ≤ 16*colSq p.1.2) from hp)
  measurable_d := lossCut_measurable _ _ _ _
  measurable_B := loss_region_measurable _ _
  measurable_J := lossJ_measurable _ _ _ _
  paths := lossJ_paths _ _ _ _
  weight := (lossFactor_measurable n hα ψ i).comp (f := fun p : LossBase (n+2) × ℝ =>
    (p.1.1,p.2,p.1.2)) (by fun_prop)
  positive_W p _ := (lossFactor_mem n hα ψ i (p.1,0,p.2) ⟨le_rfl,zero_le_one⟩).1
  positive_L p hp := (lossFactor_mem n hα ψ i (p.1.1,p.2,p.1.2)
    ⟨(lossJ_mem hp).2.1.le,(lossJ_mem hp).2.2.trans hv.2.le⟩).1
  positive_P p hp := by
    rw [lossPhase_zero]
    exact (critical_positive n hα 0).trans_le (hR.trans hp.1)
  positive_Q p hp := by
    have hq := (critical_positive n hα 0).trans_le (hR.trans (lossJ_mem hp).1.1)
    exact lt_of_lt_of_le (by linarith) (lossJ_lower n hα i hσ hR hv' p hp)

/-- Both retained phases are large, and the angular cutoff exceeds the
minimum allowed for the common analytic kernels in `sec:rapid`. -/
theorem lossLayout_large (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns (n+2)))
    (i : ℕ) (hσ : σ ∈ Icc (-1:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) (hη : 0 < η)
    (hR : knownCritical n α 0 ≤ R) (hv' : Real.sqrt v ≤ 1/256) (hcut : Real.exp (-η*R) ≤ v)
    (hN : 2*N ≤ R) (hδ : 2*η ≤ δ) :
    (lossLayout n hα ψ i hσ hv hη hR hv' hcut).Large δ N := by
  have hR' := (critical_positive n hα 0).trans_le hR
  have hd (p : LossBase (n+2)) (hp : p ∈ lossB (n+2) R) (P : ℝ)
      (hP : colSq p.1.2/4 ≤ P) : N ≤ P ∧ Real.exp (-δ*P) ≤ lossCut v η R p := by
    have hl : 0 ≤ P := by linarith [hp.1]
    refine ⟨by linarith [hp.1],?_⟩
    unfold lossCut
    rw [ite_eq_left (And.intro hp.1 hp.2),Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left hP hη.le,mul_le_mul_of_nonneg_right hδ hl]
  constructor
  · intro p hp
    change p ∈ lossB (n+2) R at hp
    change N ≤ lossPhase n α i σ (p.1,0,p.2) ∧
      Real.exp (-δ*lossPhase n α i σ (p.1,0,p.2)) ≤ lossCut v η R p
    rw [lossPhase_zero]
    exact hd p hp _ (by linarith [hp.1])
  · intro p hp
    change p ∈ lossJ (n+2) v η R at hp
    have hP := hd p.1 (lossJ_mem hp).1 _ (lossJ_lower n hα i hσ hR hv' p hp)
    exact ⟨hP.1,(lossJ_mem hp).2,hP.2.trans hp.2.2.1.le⟩

end CLRT.Critical

