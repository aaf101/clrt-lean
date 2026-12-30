module

public import CLRT.ABCExtend
public import CLRT.ABCLossSide
public import Mathlib.Tactic.DeriveFintype

/-! The five pieces continued jointly in `sec:logproof`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory
namespace CLRT.ABC

/-- The gain and the four signed phase evaluations in the conditional loss. -/
inductive Side
  | gain | firstPlus | firstMinus | secondPlus | secondMinus
  deriving DecidableEq, Fintype

/-- The gain uses the shift vector. Each loss uses the observed columns
and the three angular integration coordinates. -/
def Space (n : ℕ) : Side → Type
  | .gain => (Fin (n+2) → ℝ) × ℝ
  | .firstPlus => Columns (n+2) × ℝ × ℝ × ℝ
  | .firstMinus => Columns (n+2) × ℝ × ℝ × ℝ
  | .secondPlus => Columns (n+2) × ℝ × ℝ × ℝ
  | .secondMinus => Columns (n+2) × ℝ × ℝ × ℝ

instance (n : ℕ) : (i : Side) → MeasurableSpace (Space n i)
  | .gain => inferInstanceAs (MeasurableSpace ((Fin (n+2) → ℝ) × ℝ))
  | .firstPlus => inferInstanceAs (MeasurableSpace (Columns (n+2) × ℝ × ℝ × ℝ))
  | .firstMinus => inferInstanceAs (MeasurableSpace (Columns (n+2) × ℝ × ℝ × ℝ))
  | .secondPlus => inferInstanceAs (MeasurableSpace (Columns (n+2) × ℝ × ℝ × ℝ))
  | .secondMinus => inferInstanceAs (MeasurableSpace (Columns (n+2) × ℝ × ℝ × ℝ))

def family {n : ℕ} (a : Part ((Fin (n+2) → ℝ) × ℝ))
    (b : ℕ → ℝ → Part (Columns (n+2) × ℝ × ℝ × ℝ)) : (i : Side) → Part (Space n i)
  | .gain => a
  | .firstPlus => b 1 1
  | .firstMinus => b 1 (-1)
  | .secondPlus => b 2 1
  | .secondMinus => b 2 (-1)

theorem Side.sum (f : Side → ℂ) :
    (∑ i, f i) = f .gain +
      ((f .firstPlus + f .firstMinus) + (f .secondPlus + f .secondMinus)) := by
  have hu : (Finset.univ : Finset Side) =
      {.gain,.firstPlus,.firstMinus,.secondPlus,.secondMinus} := by
    ext i
    cases i <;> simp
  rw [hu]
  simp [add_assoc]

end CLRT.ABC
