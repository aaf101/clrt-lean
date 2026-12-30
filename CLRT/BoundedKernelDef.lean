module

public import CLRT.Tight
public import CLRT.BoundaryTaylor

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology

namespace CLRT

/-- Appendix B.2, `eq:taylor-real`. Extend the per-alternative likelihood
difference continuously in the means, including at zero first shift. -/
def extKernel (n : ℕ) (p : Data) (x : Scale.Quadrant) :=
  boundaryTaylor (fun w => sphereReal (n+2+2) w / (2 * (↑(n+2):ℝ)))
    (fun w => sphereReal (n+2+2+2) w / (2 * (↑(n+2+2):ℝ)) / (2 * (↑(n+2):ℝ)))
    x.1 x.2 (p.2 + p.1.2 ^ 2 / p.1.1) p.1.2 p.1.1

/-- The extension in `eq:taylor-real` agrees with the rescaled likelihood
difference for every admissible index in a finite prior. -/
theorem extKernel_embed (n : ℕ) (p : Data) (x : Alt) (hq : 0 < p.1.1) (hd : 0 ≤ p.2) :
    extKernel n p (Scale.embedAlt x) = Bdiff (sphereF (0 : Fin (n+2))) x p := by
  have h : p.1.2 ^ 2 ≤ (p.2 + p.1.2^2/p.1.1) * p.1.1 := by
    rw [add_mul, div_mul_cancel₀ _ hq.ne']
    exact le_add_of_nonneg_left (mul_nonneg hd hq.le)
  exact (kernel_sphereF_taylor_real (0 : Fin (n+2)) x.ha.ne' x.b
    (add_nonneg hd (div_nonneg (sq_nonneg _) hq.le)) hq.le h).symm

end CLRT
