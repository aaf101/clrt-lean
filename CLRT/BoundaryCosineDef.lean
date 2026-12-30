module

public import CLRT.BoundaryTaylor

@[expose] public section
noncomputable section

namespace CLRT

/-- Appendix B.2, `eq:taylor-real`. The smooth spherical likelihood
difference, extended to the axis a = 0. Arguments after k are a,b,x,z,q. -/
def boundaryB (k : ℕ) := boundaryTaylor (fun w => sphereReal (k + 2) w / (2 * k))
  (fun w => sphereReal (k + 2 + 2) w / (2 * (↑(k + 2) : ℝ)) / (2 * k))

/-- The extension in `eq:taylor-real` is continuous jointly in all
coordinates, even when the observation leaves the Gram cone. -/
theorem continuous_boundaryB (k : ℕ) :
    Continuous fun p : ℝ × ℝ × ℝ × ℝ × ℝ =>
      boundaryB k p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
  have h (n : ℕ) : Continuous (sphereReal (n+2)) := continuous_iff_continuousAt.mpr
    fun t => (sphereReal_derivative ⟨0, by omega⟩ t).continuousAt
  exact continuous_boundaryTaylor ((h k).div_const _) (((h (k+2)).div_const _).div_const _)

end CLRT
