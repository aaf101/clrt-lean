module

public import CLRT.PlugSizeDefs
public import CLRT.Estimated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp


/-! Two-by-two cross-products and factors in `sec:gram` and `sec:pluglik`.
The scatter stores the upper triangle. The factor variables are the
squared first diagonal, the off-diagonal and the squared second diagonal. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
namespace CLRT.Plug
open Real Conditional Estimated

abbrev Mat := ℝ × ℝ × ℝ
variable {k m n : ℕ} {A B K R S : Mat} {x z y a b u v : ℝ}

def det (A : Mat) := A.1*A.2.2-A.2.1^2

def pd : Set Mat := {A | 0 < A.1 ∧ 0 < det A}

def Id2 : Mat := (1,0,1)

def domain : Set Mat := {K | K ∈ pd ∧ Id2-K ∈ pd}

def scatter (p : Columns k) : Mat := (colSq p.1,colDot p.1 p.2,colSq p.2)

def bart (q : Mat) : Mat := (q.1, √q.1*q.2.1, q.2.1^2 + q.2.2)

def bartLaw (k : ℕ) : Measure Mat :=
  (chiSqLaw k).prod ((gaussianReal 0 1).prod (chiSqLaw (k-1)))

def factor (A : Mat) : Mat := (A.1,A.2.1/√A.1,det A/A.1)

def positive : Set Mat := {q | 0 < q.1 ∧ 0 < q.2.2}

/-- Congruence by the upper triangular matrix with entries (x,z,y). -/
def transport (x z y : ℝ) (K : Mat) : Mat :=
  (x^2*K.1, x*(z*K.1+y*K.2.1), z^2*K.1+2*z*y*K.2.1+y^2*K.2.2)

def project (A S : Mat) : Mat :=
  let q := factor S
  transport (√q.1)⁻¹ (-q.2.1 / (√q.1 * √q.2.2)) (√q.2.2)⁻¹ A

def expand (S K : Mat) : Mat :=
  let q := factor S
  transport (√q.1) q.2.1 (√q.2.2) K

def gram (p : Columns k × Columns m) : Mat :=
  project (scatter p.1) (scatter p.1 + scatter p.2)

def quad (K : Mat) (u v : ℝ) := K.1*u^2 + 2*K.2.1*u*v + K.2.2*v^2

end CLRT.Plug
