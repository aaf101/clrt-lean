module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public section

namespace CLRT

/-- Section 2.2, equation `eq:boundary`. For q > 0, the two scalar
inequalities describing the CLRT acceptance region are equivalent.
Here c is the positive critical value c(q), y = z²/q, and d = x - y. -/
theorem acceptance_iff (x q z c y d : ℝ) (hq : 0 < q) (hc : 0 < c)
    (hy : y = z ^ 2 / q) (hd : d = x - y) :
    x + z ^ 2 / c ≤ q + c ↔ y / c + d / (q + c) ≤ 1 := by
  have hX : 0 < q + c := add_pos hq hc
  have normalize : y / c + d / (q + c) = (x + z ^ 2 / c) / (q + c) := by
    rw [hd, hy]
    field_simp
    ring
  rw [normalize, div_le_iff₀ hX, one_mul]

end CLRT
