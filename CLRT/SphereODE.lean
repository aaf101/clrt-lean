module

public import CLRT.SphericalSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The radial differential equation for the direction average -/

@[expose] public section
noncomputable section
open Filter Topology

namespace CLRT

variable {k : ℕ}

private theorem rising_step (r : ℝ) (n : ℕ) :
    rising r (n+1) = r * rising (r+1) n := by
  unfold rising
  rw [Finset.prod_range_succ', mul_comm r]
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero]
  congr 1
  exact Finset.prod_congr rfl fun _ _ => by ring

private theorem rising_end (r : ℝ) (n : ℕ) (hr : 0 < r) :
    rising r n = rising r (n+1) / (r+n) := by
  rw [eq_div_iff (show r+(n:ℝ) ≠ 0 by positivity)]
  exact (Finset.prod_range_succ (fun j : ℕ => r+j) n).symm

private theorem rising_next (r : ℝ) (n : ℕ) (hr : 0 < r) :
    rising (r+1) n = rising r (n+1) / r := by
  rw [rising_step r n, mul_div_cancel_left₀ _ hr.ne']

private theorem sphereCoeff_gap (i : Fin k) (n : ℕ) :
    sphereCoeff k (n+1) - sphereCoeff (k+2) (n+1) =
      sphereCoeff (k+2+2) n / ((k:ℝ)*((k:ℝ)+2)) := by
  have hk : (0:ℝ) < k := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hf : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hr : 0 < (k:ℝ)/2 + 1 := by positivity
  have hp : 0 < rising ((k:ℝ)/2+1) (n+1) :=
    Finset.prod_pos fun _ _ => add_pos_of_pos_of_nonneg hr (Nat.cast_nonneg _)
  unfold sphereCoeff
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ,
    show ((k+2 : ℕ) : ℝ)/2 = (k:ℝ)/2+1 by push_cast; ring,
    show ((k+2+2 : ℕ) : ℝ)/2 = (k:ℝ)/2+1+1 by push_cast; ring,
    rising_step ((k:ℝ)/2) n, rising_end _ n hr, rising_next _ n hr]
  field_simp
  ring

/-- Appendix `sec:Fproperties`, equation `eq:Fseries`. The direction
averages in dimensions k, k+2 and k+4 satisfy the three-term identity
obtained by subtracting their absolutely convergent series. -/
theorem sphereF_dimension_recurrence (i : Fin k) (j : Fin (k+2)) (l : Fin (k+2+2))
    {w : ℝ} (hw : 0 ≤ w) :
    sphereF i w = sphereF j w + w / ((k:ℝ)*((k:ℝ)+2)) * sphereF l w := by
  have hs := (sphereF_hasSum i hw).sub (sphereF_hasSum j hw)
  have htail := (hasSum_nat_add_iff' 1).mpr hs
  have hz (d : ℕ) : sphereCoeff d 0 = 1 := by simp [sphereCoeff, rising]
  simp only [Finset.sum_range_one, hz, sub_self, sub_zero] at htail
  have hm := (sphereF_hasSum l hw).mul_left (w / ((k:ℝ)*((k:ℝ)+2)))
  rw [add_comm, ← sub_eq_iff_eq_add]
  apply htail.unique
  apply hm.congr_fun
  intro n
  rw [← sub_mul, sphereCoeff_gap i n, pow_succ]
  ring

/-- Equation `eq:Fderivative` after putting w = t². -/
theorem radial_hasDerivAt (i : Fin k) (j : Fin (k+2)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ => sphereF i (x^2)) (t * sphereF j (t^2) / k) t := by
  have hs : HasDerivAt (fun x : ℝ => x^2) (2*t) t := by
    simpa using (hasDerivAt_id' t).fun_pow 2
  have hd := HasDerivAt.comp (h := fun x : ℝ => x^2) t
    (sphereF_hasDerivAt i j (pow_pos ht 2)) hs
  rw [show sphereF j (t^2) / (2*k) * (2*t) = t * sphereF j (t^2) / k by ring] at hd
  exact hd

/-- Equation `eq:Fderivative` applied twice at positive t. -/
theorem radial_second (i : Fin k) (j : Fin (k+2)) (l : Fin (k+2+2))
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (deriv (fun x : ℝ => sphereF i (x^2)))
      ((sphereF j (t^2) + t * (t * sphereF l (t^2) / ((k:ℝ)+2))) / k) t := by
  have hd := ((hasDerivAt_id' t).fun_mul (radial_hasDerivAt j l ht)).div_const (k:ℝ)
  simp only [one_mul, Nat.cast_add, Nat.cast_ofNat] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with x hx
  exact (radial_hasDerivAt i j hx).deriv

/-- Appendix `sec:Fproperties`. The radial direction average satisfies
the differential equation on the positive half-line. The coefficient
(k−1)/t is zero when k = 1. -/
theorem radial_ode {k : ℕ} (i : Fin k) {t : ℝ} (ht : 0 < t) :
    let f := fun t : ℝ => sphereF i (t^2)
    DifferentiableAt ℝ (deriv f) t ∧
      deriv (deriv f) t + ((k:ℝ)-1)/t * deriv f t = f t := by
  let j : Fin (k+2) := ⟨0, by omega⟩
  let l : Fin (k+2+2) := ⟨0, by omega⟩
  have hk : (0:ℝ) < k := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hd := radial_second i j l ht
  dsimp only
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.deriv, (radial_hasDerivAt i j ht).deriv,
    sphereF_dimension_recurrence i j l (sq_nonneg t)]
  field_simp
  ring

end CLRT
