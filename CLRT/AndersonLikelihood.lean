module

public import CLRT.PlugResponse
public import CLRT.Known
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Diagonalization and angular likelihoods in `sec:fixedR`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace CLRT.Anderson
open Real Conditional

variable {n k : ℕ} {x q z c s t R α : ℝ}

def integrand (j : Fin k) (R l s θ : ℝ) :=
  sphereF j (R^2 * (l * cos θ ^ 2 + s * sin θ ^ 2))

def alternative (j : Fin k) (R l s : ℝ) :=
  (∫ θ in (0:ℝ)..2*π, integrand j R l s θ) / (2*π)

def ratio (j : Fin k) (R x q z : ℝ) :=
  sphereF j (R^2 * q) / alternative j R (gramPlus x q z) (gramMinus x q z)

def score (j : Fin k) (R : ℝ) (y : Columns k) :=
  ratio j R (colSq y.1) (colSq y.2) (colDot y.1 y.2)

def directionDensity (R a b : ℝ) (y : Columns k) :=
  ∫ u, exp (-(R^2)/2) * expPair ((R*a) • u) ((R*b) • u) y ∂directions k

/-- In `sec:fixedR`, averaging the Gaussian likelihood at fixed unit direction
`(a,b)` leaves the spherical transform of the squared projection. -/
theorem direction_density (j : Fin k) (R a b : ℝ) (y : Columns k) :
    directionDensity R a b y =
      exp (-(R^2)/2) * sphereF j (R^2 * colSq (fitColumn y.1 y.2 a b)) := by
  rw [directionDensity,integral_const_mul,← colSq_smul,← direction_average]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun u => ?_
  simp only [expPair,colDot,fitColumn,Pi.smul_apply,smul_eq_mul,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring


private theorem phase (x q z : ℝ) :
    ∃ φ : ℝ, ∀ θ : ℝ,
      cos (θ+φ)^2*x + 2*cos (θ+φ)*sin (θ+φ)*z + sin (θ+φ)^2*q =
      gramPlus x q z * cos θ ^ 2 + gramMinus x q z * sin θ ^ 2 := by
  obtain ⟨v,w,hw,h₁,h₂⟩ := (gram_extreme_eigenvalues x q z).1.1
  let p : ℂ := ⟨v,w⟩
  have he : ‖p‖^2 = 1 := by rw [Complex.sq_norm,Complex.normSq_apply,← sq,← sq]; exact hw
  have hp : ‖p‖ = 1 := by nlinarith only [norm_nonneg p,he]
  have hn : p ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_eq hp.symm)
  have hA : v^2*x + 2*v*w*z + w^2*q = gramPlus x q z := by
    linarith only [congrArg (fun t => t*v) h₁,congrArg (fun t => t*w) h₂,
      congrArg (fun t => t * gramPlus x q z) hw]
  have hB : w^2*x - 2*v*w*z + v^2*q = gramMinus x q z := by
    unfold gramMinus
    linarith only [hA,congrArg (fun t => t*x) hw,congrArg (fun t => t*q) hw]
  have hC : -v*w*x + (v^2-w^2)*z + v*w*q = 0 := by
    linarith only [congrArg (fun t => t*w) h₁,congrArg (fun t => t*v) h₂]
  refine ⟨p.arg,?_⟩
  intro θ
  rw [cos_add, sin_add, Complex.cos_arg hn,Complex.sin_arg,hp,div_one,div_one]
  dsimp only [p]
  linarith only [congrArg (fun t => t * cos θ ^ 2) hA,
    congrArg (fun t => t * sin θ ^ 2) hB,congrArg (fun t => t * cos θ * sin θ) hC]


def angularDensity (R : ℝ) (y : Columns k) :=
  (∫ θ in (0:ℝ)..2*π, directionDensity R (cos θ) (sin θ) y) / (2*π)

/-- Uniform angular averaging in `sec:fixedR` removes the phase of the
eigenvectors and retains both roots of the Gram matrix. -/
theorem angular_density (j : Fin k) (R : ℝ) (y : Columns k) :
    angularDensity R y = exp (-(R^2)/2) * alternative j R
      (gramPlus (colSq y.1) (colSq y.2) (colDot y.1 y.2))
      (gramMinus (colSq y.1) (colSq y.2) (colDot y.1 y.2)) := by
  let f := fun θ => directionDensity R (cos θ) (sin θ) y
  have hp : Function.Periodic f (2*π) := fun θ => by
    unfold f; rw [cos_add_two_pi,sin_add_two_pi]
  obtain ⟨φ,hφ⟩ := phase (colSq y.1) (colSq y.2) (colDot y.1 y.2)
  have he : (∫ θ in (0:ℝ)..2*π, f θ) = ∫ θ in (0:ℝ)..2*π, f (θ+φ) := by
    rw [intervalIntegral.integral_comp_add_right, zero_add,add_comm (2*π) φ]
    simpa only [zero_add] using hp.intervalIntegral_add_eq 0 φ
  unfold angularDensity
  rw [he,alternative,← mul_div_assoc,← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only [f]
  rw [direction_density j,fitColumn_sq,hφ]
  rfl

/-- The null-to-alternative ratio from Appendix `sec:fixedR`. -/
theorem ratio_formula (j : Fin k) (R : ℝ) (y : Columns k) :
    directionDensity R 0 1 y / angularDensity R y = score j R y := by
  rw [direction_density j,angular_density j,fitColumn_sq,
    mul_div_mul_left _ _ (exp_pos _).ne']
  simp [score,ratio]

end CLRT.Anderson

