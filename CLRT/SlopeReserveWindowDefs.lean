module
public import CLRT.SlopeReservePrimitive
public import CLRT.OracleSupportScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The slope recalibration for the fixed interval in `sec:invariant` and moving interval in
`sec:angular`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Real
namespace CLRT.SlopeWindow
open FirstOrder
open CalDerivative (density)
open SlopeReserve (cdf cdf_cont cdf_strict cdf_mono weight)
open Reserve (ydLaw)

variable {n : ℕ} {s u A B m y d a b α t L H c C z l ℓ η r : ℝ}


def start (ℓ t : ℝ) := if ℓ = 0 then 1 else ℓ^2*t^2

def band (l : ℝ) := Icc l (l+1)

theorem band_meas (l : ℝ) : MeasurableSet (band l) := measurableSet_Icc
theorem band_compact (l : ℝ) : IsCompact (band l) := isCompact_Icc

def mass (n : ℕ) (l s A : ℝ) :=
  ∫ d in band l, cdf (A-s*d) ∂chiSqLaw (n+1)

structure Calibrated (n : ℕ) (l m s A : ℝ) : Prop where
  base : 1 ≤ l
  equal : mass n l s A = m
  pos : ∀ d ∈ band l, 0 < A-s*d

open scoped Classical in
def intercept (n : ℕ) (l m s : ℝ) :=
  if h : ∃ A, Calibrated n l m s A then h.choose else 0

def old (n : ℕ) (α t : ℝ) := knownCritical n α (t^2)
def oldSlope (n : ℕ) (α t : ℝ) := old n α t / (t^2+old n α t)
def newSlope (H t : ℝ) := H/t^2

def target (n : ℕ) (α ℓ t : ℝ) :=
  mass n (start ℓ t) (oldSlope n α t) (old n α t)

def new (n : ℕ) (α ℓ H t : ℝ) :=
  intercept n (start ℓ t) (target n α ℓ t) (newSlope H t)

def block (l s A : ℝ) : Set (ℝ × ℝ) := {p | p.2 ∈ band l ∧ p.1 ≤ A-s*p.2}

def change (n : ℕ) (α ℓ H L t : ℝ) (p : ℝ × ℝ) : ℝ :=
  if L ≤ t then
    (block (start ℓ t) (oldSlope n α t) (old n α t)).indicator 1 p -
    (block (start ℓ t) (newSlope H t) (new n α ℓ H t)).indicator 1 p
  else 0

/-- Rejection gain conditional on length t in `sec:invariant` and `sec:angular`.
The common Gaussian factor exp(−a²/2) is applied after integrating over T. -/
def conditional (n : ℕ) (α ℓ H L a b t : ℝ) :=
  (∫ p, change n α ℓ H L t p * Reserve.K n a (b*t) p.1 p.2 ∂ydLaw n) /
    sphereF (0:Fin (n+2)) ((b*t)^2)

theorem conditional_inactive (n : ℕ) (α ℓ H a b : ℝ) (ht : t < L) :
    conditional n α ℓ H L a b t = 0 := by simp [conditional,change,ht.not_ge]

theorem block_meas (l s A : ℝ) : MeasurableSet (block l s A) :=
  ((band_meas l).preimage measurable_snd).inter (measurableSet_le measurable_fst (by fun_prop))

theorem start_cont (ℓ : ℝ) : Continuous (start ℓ) := by
  unfold start
  by_cases h : ℓ = 0 <;> simp [h] <;> fun_prop

theorem old_eq (n : ℕ) (α t d : ℝ) :
    old n α t-oldSlope n α t*d = Reserve.Y n α t d := by
  unfold oldSlope old Reserve.Y Rates.boundary
  ring

end CLRT.SlopeWindow

