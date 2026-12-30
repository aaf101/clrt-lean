module
public import CLRT.AngularMomentDefs
public import CLRT.UpperUniformLoss
public import CLRT.AnnulusTailMass
import all CLRT.PolarGaussian
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The angular shell measured in Q coordinates in Appendix J. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real WithLp
namespace CLRT.AngularMixture
open RotationAverage Annulus.Tail
variable {k n : ℕ} {α : ℝ} {C : Coordinates} {hα : α ∈ Ioo (0:ℝ) 1}

private theorem act_pres (H : Orthogonal k) :
    MeasurePreserving (act H) (volume : Measure (Fin k → ℝ)) volume :=
  (PiLp.volume_preserving_ofLp (Fin k)).comp
    ((Unitary.linearIsometryEquiv H).measurePreserving.comp
      (PiLp.volume_preserving_toLp (Fin k)))

private theorem polar_orbit (f : Test (Fin k → ℝ)) (j : Fin k) (V : Fin k → ℝ) :
    (∫ H, f.reject (act H V) ∂uniform k) =
      ∫ u, f.reject (√(colSq V) • u) ∂directions k := by
  have h : 0 ≤ colSq V := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases h.eq_or_lt with h|h
  · rw [h.symm, (colSq_eq_zero _).mp h.symm]
    simp [act,rotate]
  exact Polar.haar_radius f j V h

private theorem orbit_integral (f : Test (Fin k → ℝ)) (j : Fin k)
    (h : Integrable f.reject) :
    (∫ V, f.reject V) = ∫ V : Fin k → ℝ, ∫ u, f.reject (√(colSq V) • u) ∂directions k := by
  have he (H : Orthogonal k) (g : (Fin k → ℝ) → ℝ) (hm : Measurable g) :
      (∫ V, g (act H V)) = ∫ V, g V := by
    rw [← integral_map_of_stronglyMeasurable (act_pres H).measurable hm.stronglyMeasurable,
      (act_pres H).map_eq]
  have hi : Integrable (fun p => f.reject (act p.1 p.2)) ((uniform k).prod volume) := by
    apply (integrable_prod_iff (f.measurable.comp act_continuous.measurable).aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun H => (act_pres H).integrable_comp_of_integrable h,?_⟩
    change Integrable (fun H => ∫ V, ‖f.reject (act H V)‖) (uniform k)
    simp_rw [show ∀ H, (∫ V, ‖f.reject (act H V)‖) = ∫ V, ‖f.reject V‖ from
      fun H => he H _ f.measurable.norm]
    exact integrable_const _
  simp_rw [← polar_orbit f j]
  rw [← integral_prod_symm _ hi,integral_prod _ hi]
  simp_rw [he _ _ f.measurable]
  simp

/-- The polar Jacobian in the length variable, for arbitrary bounded nonnegative tests. -/
theorem polar_volume (f : Test (Fin (n+2) → ℝ)) (h : Integrable f.reject) :
    (∫ V, f.reject V) = spatialFactor n *
      ∫ r in Ioi (0:ℝ), (∫ u, f.reject (r • u) ∂directions (n+2)) * r^(n+1) := by
  rw [orbit_integral f 0 h]
  simpa only [radial,pow_zero,mul_one,Nat.add_zero,strength] using
    radial_exact n (fun r => ∫ u, f.reject (r • u) ∂directions (n+2)) 0


/-- In energy coordinates the polar Jacobian is proportional to `(2Q)^(n/2)`. -/
theorem polar_energy (f : Test (Fin (n+2) → ℝ)) (h : Integrable f.reject) :
    (∫ V, f.reject V) = spatialFactor n *
      ∫ y in Ioi (0:ℝ), (∫ u, f.reject (√(2*y) • u) ∂directions (n+2)) * (√(2*y))^n := by
  let E := fun r : ℝ => r^2/2
  have hm : MonotoneOn E (Ioi 0) := fun r hr t _ hrt =>
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (le_of_lt hr) hrt _) (by norm_num)
  have hd (r : ℝ) (_ : r ∈ Ioi 0) : HasDerivWithinAt E r (Ioi 0) r := by
    apply HasDerivAt.hasDerivWithinAt
    convert (((hasDerivAt_id' r).pow 2).div_const 2) using 1
    norm_num
  have he : E '' (Ioi 0) = Ioi 0 := by
    ext y
    constructor
    · rintro ⟨r,hr,rfl⟩
      exact div_pos (sq_pos_of_pos hr) two_pos
    intro hy
    have h2 := mul_pos two_pos (show 0 < y from hy)
    exact ⟨√(2*y),sqrt_pos.mpr h2,by unfold E; rw [sq_sqrt h2.le]; ring⟩
  rw [polar_volume f h]
  congr 1
  have hj := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi hd hm
    (fun y => (∫ u, f.reject (√(2*y) • u) ∂directions (n+2)) * (√(2*y))^n)
  rw [he] at hj
  rw [hj]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  dsimp only [E]
  rw [show 2*(r^2/2)=r^2 by ring, sqrt_sq (le_of_lt hr),smul_eq_mul,pow_succ]
  ring

end CLRT.AngularMixture

