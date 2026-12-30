module

public import CLRT.AnnulusExpandSmooth
public import CLRT.AnnulusExpandCalibration
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric Real

open scoped ContDiff
namespace CLRT.Annulus
open Conditional (gaussian)


namespace Expansion
variable {n : ℕ} {a c : ℝ} {f : ℝ → ℝ}

def point (n : ℕ) (α B x w : ℝ) : Point :=
  (x,1/B,√w,knownCritical n α ((B*x)^2))

/-- The actual integrated boundary contrast at scale B. -/
def A (n : ℕ) (α a : ℝ) (f : ℝ → ℝ) (B x w : ℝ) :=
  mix n a f (point n α B x w) - mix n a f (point n α B x 0)

theorem regular_supported (hf : RegularBump f) : Supported f :=
  ⟨hf.smooth,hf.support.trans (Icc_subset_Icc (by norm_num) (by norm_num))⟩

end Expansion

end CLRT.Annulus

