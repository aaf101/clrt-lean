module
public import CLRT.AnnulusTailDefs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric Real WithLp
namespace CLRT.Annulus.Tail
open Conditional (gaussian)
open FirstOrder

variable {n k J : ℕ} {α a M R δ B : ℝ} {W : ℝ → ℝ}

variable {K : Columns (n+2) → ℝ} {m : ℕ} {A : ℝ}


def gaussianFactor (k : ℕ) :=
  (∫ S : Fin k → ℝ, size S ∂gaussian 0) *
    (∫ Z : Fin k → ℝ, exp (colSq Z/8) ∂gaussian 0)

theorem gaussianFactor_nonneg (k : ℕ) : 0 ≤ gaussianFactor k :=
  mul_nonneg (integral_nonneg fun _ => (exp_pos _).le)
    (integral_nonneg fun _ => (exp_pos _).le)

theorem noise_int (k : ℕ) (hW : RadialWeight W) (m : ℕ) :
    Integrable (noise (k := k) W m) ∧
    (∫ T : Fin k → ℝ, noise W m T) =
      (∫ Z : Fin k → ℝ, exp (colSq Z/8) ∂gaussian 0) *
      (∫ T : Fin k → ℝ, radial W m T) := by
  let F := fun p : Columns k => radial W m (p.1+p.2) * exp (colSq p.2/8)
  have hi : Integrable F (volume.prod (gaussian 0)) :=
    (measurePreserving_add_prod volume (gaussian (0:Fin k → ℝ))).integrable_comp_of_integrable
      ((radial_integrable k hW m).mul_prod (noise_weight k))
  refine ⟨hi.integral_prod_left,?_⟩
  change (∫ T, ∫ Z, F (T,Z) ∂gaussian 0) = _
  rw [integral_integral_swap hi]
  simp only [F,integral_mul_const,integral_add_right_eq_self,integral_const_mul,mul_comm]

theorem mass_int (k : ℕ) (hW : RadialWeight W) (m : ℕ) :
    Integrable (mass W m) (reference k) ∧
    (∫ p, mass W m p ∂reference k) =
      gaussianFactor k * (∫ T : Fin k → ℝ, radial W m T) := by
  have hs : Integrable (size (k := k)) (gaussian 0) :=
    Upper.central_integrable k (by norm_num : (3/4:ℝ)<1)
  obtain ⟨hi,he⟩ := noise_int k hW m
  have hh : Integrable (mass W m) (reference k) := hs.mul_prod hi
  refine ⟨hh,?_⟩
  rw [integral_prod _ hh]
  simp only [mass,integral_const_mul,he,integral_mul_const,gaussianFactor,mul_assoc]

def spatialFactor (n : ℕ) :=
  ((n:ℝ)+2) * volume.real (ball (0 : Vec (n+2)) 1)

theorem spatialFactor_nonneg (n : ℕ) : 0 ≤ spatialFactor n :=
  mul_nonneg (by positivity) ENNReal.toReal_nonneg

theorem radial_exact (n : ℕ) (W : ℝ → ℝ) (m : ℕ) :
    (∫ T : Fin (n+2) → ℝ, radial W m T) =
      spatialFactor n * ∫ r in Ioi (0:ℝ), W r * r^(n+1+m) := by
  let f := fun r : ℝ => W r * r^m
  have he := (PiLp.volume_preserving_toLp (Fin (n+2))).integral_comp
    (MeasurableEquiv.toLp 2 (Fin (n+2) → ℝ)).measurableEmbedding
    (fun T => f ‖T‖)
  have hh (T : Fin (n+2) → ℝ) : ‖(toLp 2 T : Vec (n+2))‖ = strength T := by
    rw [strength,← norm_sq_col,sqrt_sq (norm_nonneg _)]

  change (∫ T : Fin (n+2) → ℝ, f (strength T)) = _
  simp_rw [← hh]
  rw [he,integral_fun_norm_addHaar (volume : Measure (Vec (n+2))) f]
  simp only [finrank_euclideanSpace_fin,nsmul_eq_mul,smul_eq_mul,Nat.cast_add,
    Nat.cast_ofNat,spatialFactor,show n+2-1=n+1 by omega]
  rw [mul_assoc]
  congr 2
  apply integral_congr_ae
  filter_upwards with r
  dsimp only [f]
  ring

def volumeFactor (k : ℕ) := volume.real (ball (0:Fin k → ℝ) 1)

theorem radial_bound (k : ℕ) (hW : RadialWeight W) (m : ℕ)
    (hR : 0 < R) (hb : ∀ r, 0 ≤ r → W r ≤ M) (hr : ∀ r, R < r → W r = 0) :
    (∫ v : Fin k → ℝ, radial W m v) ≤ volumeFactor k * M * R^(k+m) := by
  have hM := (hW.nonneg 0 le_rfl).trans (hb 0 le_rfl)
  have he : Integrable ((closedBall (0:Fin k → ℝ) R).indicator (fun _ => M * R^m)) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
  apply (integral_mono (radial_integrable k hW m) he _).trans_eq
  · rw [integral_indicator measurableSet_closedBall,setIntegral_const,smul_eq_mul,
      Measure.addHaar_real_closedBall volume _ hR.le,Module.finrank_pi]
    simp only [Fintype.card_fin,volumeFactor]
    ring
  intro v
  have hs : 0 ≤ strength v := sqrt_nonneg _
  rcases le_or_gt (strength v) R with h|h
  · rw [indicator_of_mem (mem_closedBall_zero_iff.mpr ((sup_norm_le_sqrt v).trans h))]
    exact mul_le_mul (hb _ hs) (pow_le_pow_left₀ hs h m) (pow_nonneg hs _) hM
  rw [radial,hr _ h,zero_mul]
  exact indicator_nonneg (fun _ _ => by positivity) _

end CLRT.Annulus.Tail

