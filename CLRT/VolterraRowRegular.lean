module

public import CLRT.VolterraRows
public import CLRT.VolterraIntegralStep

/-!
# Regularity of a row update

Only the integrable factor t^(ω−1) can be singular at the origin.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Finset
namespace CLRT.Volterra

def RowContinuous (K : Rows) (d : ℝ) : Prop :=
  ∀ n m, m ≤ n → ContinuousOn (Function.uncurry (K n m)) (Icc 0 d ×ˢ Icc (0:ℝ) 1)

variable {K : Rows} {ω : ℂ} {d x : ℝ} {b : ℕ → ℝ → ℂ}

theorem continuous_action (hK : RowContinuous K d)
    (hb : ∀ m, ContinuousOn (b m) (Icc 0 d)) (n : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ =>
        ∑ m ∈ range (n+1), K n m p.1 p.2 * b m (p.2*p.1))
      (Icc 0 d ×ˢ Icc (0:ℝ) 1) := by
  refine continuousOn_finsetSum _ (fun m hm => ?_)
  exact (hK n m (Nat.lt_succ_iff.mp (mem_range.mp hm))).mul
    ((hb m).comp (continuous_snd.mul continuous_fst).continuousOn
      (fun p hp => scaled_mem hp.1 hp.2))

theorem continuous_rows (hω : 0 < ω.re) (hK : RowContinuous K d)
    (hb : ∀ m, ContinuousOn (b m) (Icc 0 d)) (n : ℕ) :
    ContinuousOn (applyRows K ω b n) (Icc 0 d) := by
  change ContinuousOn (fun x => applyRows K ω b n x) _
  by_cases hn : n = 0
  · simp [applyRows,hn,continuousOn_const]
  · simp only [applyRows,ite_eq_right hn]
    exact Complex.continuous_ofReal.continuousOn.mul (continuous_weighted hω
      (H := fun x t => ∑ m ∈ range (n+1), K n m x t * b m (t*x))
      (continuous_action hK hb n))

end CLRT.Volterra
