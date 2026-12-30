module

public import CLRT.ArcBounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Centering the half-circle at an arbitrary true line, `sec:arcproof`. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Real ENNReal
namespace CLRT.Arc
open Inversion Rates FirstOrder
variable {k n l : ℕ} {C : Coordinates} {α : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}
  {φ ψ : Test (Columns k)} {u : Fin k → ℝ} {v : ℝ × ℝ} {p : ℝ → ℝ × ℝ}

private theorem angle_exists (hv : v.1^2 + v.2^2 = 1) : ∃ t : ℝ, circular t = v := by
  let z : ℂ := ⟨v.1,v.2⟩
  have he : ‖z‖^2 = 1 := by
    rw [Complex.sq_norm,Complex.normSq_apply,← sq,← sq]
    exact hv
  have hz : ‖z‖ = 1 := by nlinarith only [norm_nonneg z,he]
  have hn : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_eq hz.symm)
  refine ⟨z.arg,?_⟩
  rw [circular,Complex.cos_arg hn,Complex.sin_arg,hz,div_one,div_one]

/-- One complete period, centered at the true line. -/
def centered (R : ℝ) (F : ℝ → ℝ → ℝ) :=
  ∫ t in (-(π/2))..(π/2), F (R*Real.sin t) (R*Real.cos t)

theorem center {F : ℝ → ℝ → ℝ} (h : ∀ a b, F (-a) (-b) = F a b)
    (R : ℝ) (hv : v.1^2 + v.2^2 = 1) :
    (∫ t, F (transverse R v (circular t)) (axial R v (circular t)) ∂arc) =
      centered R F := by
  obtain ⟨s,rfl⟩ := angle_exists hv
  let g := fun t : ℝ => F (R*Real.sin t) (R*Real.cos t)
  have hp : Function.Periodic g π := fun t => by
    simp only [g, Real.sin_add_pi, Real.cos_add_pi, mul_neg,h]
  rw [arc,← intervalIntegral.integral_of_le Real.pi_pos.le]
  calc
    _ = ∫ t in (0:ℝ)..π, g (s-t) := by
      apply intervalIntegral.integral_congr
      intro t _
      simp only [transverse, axial, circular, g,Real.sin_sub,Real.cos_sub]
    _ = _ := by
      rw [intervalIntegral.integral_comp_sub_left,sub_zero]
      have ht := hp.intervalIntegral_add_eq (s-π) (-(π/2))
      rw [sub_add_cancel,show -(π/2)+π=π/2 by ring] at ht
      exact ht

/-- Probability of rejection at the two scalar mean parameters. -/
def rejectAt (τ : Test (Columns k)) (u : Fin k → ℝ) (a b : ℝ) :=
  ∫ x, τ.reject x ∂columnsLaw (a • u) (b • u)

theorem reflect (hψ : invariant ψ) (hu : colSq u = 1) (a b : ℝ) :
    rejectAt ψ u (-a) (-b) = rejectAt ψ u a b := by
  have hn : colSq (-u) = 1 := by simpa [colSq] using hu
  simpa only [rejectAt,neg_smul,smul_neg] using invariant_power hψ a b hn hu

theorem expected_center (hb : ψ.Binary) (hψ : invariant ψ) (R : ℝ)
    (hu : colSq u = 1) (hv : v.1^2 + v.2^2 = 1) :
    expected ψ R u v = centered R (fun a b => 1 - rejectAt ψ u a b) := by
  rw [expected_integral hb]
  exact center (F := fun a b => 1 - rejectAt ψ u a b)
    (fun a b => congrArg (1 - ·) (reflect hψ hu a b)) R hv

theorem reduction_center (hb : φ.Binary) (hb' : ψ.Binary) (hφ : invariant φ)
    (hψ : invariant ψ) (R : ℝ) (hu : colSq u = 1) (hv : v.1^2 + v.2^2 = 1) :
    reduction φ ψ R u v = centered R
      (fun a b => gain (columnsLaw (a • u) (b • u)) ψ φ) := by
  rw [reduction_integral hb hb']
  exact center (F := fun a b => rejectAt ψ u a b - rejectAt φ u a b)
    (fun a b => congrArg₂ (· - ·) (reflect hψ hu a b) (reflect hφ hu a b)) R hv

def diff {X : Type} [MeasurableSpace X] (ψ φ : Test X) : Test X :=
  ⟨fun x => |ψ.reject x - φ.reject x|, continuous_abs.measurable.comp (ψ.measurable.sub φ.measurable),
    fun x => ⟨abs_nonneg _,abs_le.mpr (by
      have h := ψ.bounds x
      have h' := φ.bounds x
      constructor <;> linarith [h.1,h.2,h'.1,h'.2])⟩⟩

theorem changed_center (hb : φ.Binary) (hb' : ψ.Binary) (hφ : invariant φ)
    (hψ : invariant ψ) (R : ℝ) (hu : colSq u = 1) (hv : v.1^2 + v.2^2 = 1) :
    changed φ ψ R u v = centered R
      (fun a b => disagreement (columnsLaw (a • u) (b • u)) ψ φ) := by
  have hd : invariant (diff ψ φ) := by
    intro H S T
    exact congrArg (fun x : ℝ => |x|) (congrArg₂ (· - ·) (hψ H S T) (hφ H S T))
  rw [changed_integral hb hb']
  exact center (reflect hd hu) R hv

end CLRT.Arc
