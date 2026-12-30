module

public import CLRT.RateClasses
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! Weighted absolute disagreement and paired power loss in `eq:complex`. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
namespace CLRT.DirectionUpper
open Oracle Conditional FirstOrder

variable {n k : ℕ} {u : Fin k → ℝ} {s b α z : ℝ}

def cost (ψ φ : Test (Columns k)) (u : Fin k → ℝ) (z s : ℝ) (p : Columns k) :=
  |ψ.reject p - φ.reject p| * Real.exp (-(s^2)/2) *
    |Real.cosh (s*colDot u p.1) - Real.cosh (s*z)|

theorem cost_int (ψ φ : Test (Columns k)) (u m : Fin k → ℝ) (z s : ℝ) :
    Integrable (cost ψ φ u z s) (columnsLaw 0 m) := by
  have hi := (((integrable_exp u m s).add (integrable_exp u m (-s))).div_const 2).sub
    (integrable_const (Real.cosh (s*z)))
  have h : Integrable (fun p => |Real.cosh (s*colDot u p.1) - Real.cosh (s*z)|)
      (columnsLaw 0 m) := by
    simpa only [Real.cosh_eq,X,neg_mul,Pi.add_apply,Pi.sub_apply] using hi.abs
  unfold cost
  refine h.bdd_mul (c := Real.exp (-(s^2)/2))
    (((continuous_abs.measurable.comp (ψ.measurable.sub φ.measurable)).mul measurable_const).aestronglyMeasurable) ?_
  refine ae_of_all _ fun p => ?_
  simp only [Real.norm_eq_abs,abs_mul,abs_abs,
    abs_of_pos (Real.exp_pos _)]
  have hd := ψ.bounds p
  have he := φ.bounds p
  exact mul_le_of_le_one_left (Real.exp_pos _).le (abs_sub_le_iff.mpr
    ⟨by linarith [hd.2,he.1],by linarith [hd.1,he.2]⟩)

private def weighted (ψ : Test (Columns k)) (u : Fin k → ℝ) (s : ℝ) (p : Columns k) :=
  ψ.reject p * Real.exp (s * X u p - s^2/2)

private theorem weighted_int (ψ : Test (Columns k)) (u m : Fin k → ℝ) (s : ℝ) :
    Integrable (weighted ψ u s) (columnsLaw 0 m) :=
  ψ.mul_integrable (integrable_lr u m s)

private theorem cost_identity (ψ : Test (Columns k)) (u : Fin k → ℝ) (hz : 0 < z)
    (s : ℝ) (p : Columns k) :
    let φ := oracle u z
    cost ψ φ u z s p =
      ((weighted φ u s p - weighted ψ u s p) + (weighted φ u (-s) p - weighted ψ u (-s) p))/2 -
      (φ.reject p - ψ.reject p) * (Real.exp (-(s^2)/2) * Real.cosh (s*z)) := by
  intro φ
  have he : |ψ.reject p-φ.reject p| * |Real.cosh (s*colDot u p.1)-Real.cosh (s*z)| =
      (φ.reject p-ψ.reject p) * (Real.cosh (s*colDot u p.1)-Real.cosh (s*z)) := by
    rw [abs_sub_comm,← abs_mul]
    apply abs_of_nonneg
    unfold φ oracle
    dsimp only
    split
    next h =>
      refine mul_nonneg (sub_nonneg.mpr (ψ.bounds p).2) (sub_nonneg.mpr (Real.cosh_le_cosh.mpr ?_))
      rw [abs_mul,abs_mul,abs_of_pos hz]
      exact mul_le_mul_of_nonneg_left h.le (abs_nonneg _)
    next h =>
      refine mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (ψ.bounds p).1)
        (sub_nonpos.mpr (Real.cosh_le_cosh.mpr ?_))
      rw [abs_mul,abs_mul,abs_of_pos hz]
      exact mul_le_mul_of_nonneg_left (le_of_not_gt h) (abs_nonneg _)
  rw [cost,mul_right_comm,he]
  simp only [weighted,X,neg_sq,neg_mul,Real.cosh_eq,neg_div,sub_eq_add_neg,Real.exp_add]
  ring

theorem paired_cost (ψ : Test (Columns k)) (hu : colSq u = 1) (hz : 0 < z)
    (s : ℝ) (m : Fin k → ℝ) (hs : (∫ p, ψ.reject p ∂columnsLaw 0 m) =
      ∫ p, (oracle u z).reject p ∂columnsLaw 0 m) :
    (∫ p, cost ψ (oracle u z) u z s p ∂columnsLaw 0 m) =
      ((1-miss z s - ∫ p, ψ.reject p ∂columnsLaw (s • u) m) +
        (1-miss z (-s) - ∫ p, ψ.reject p ∂columnsLaw ((-s) • u) m))/2 := by
  let φ := oracle u z
  have hi (a) := (weighted_int φ u m a).sub (weighted_int ψ u m a)
  have hj := ((φ.integrable (columnsLaw 0 m)).sub (ψ.integrable _)).mul_const
    (Real.exp (-(s^2)/2) * Real.cosh (s*z))
  have he (τ : Test (Columns k)) (a : ℝ) :
      (∫ p, weighted τ u a p ∂columnsLaw 0 m) = ∫ p, τ.reject p ∂columnsLaw (a • u) m :=
    (projected_tilt u hu m τ a).symm
  simp_rw [cost_identity ψ u hz s]
  have hc := ((hi s).add (hi (-s))).div_const 2
  simp only [Pi.add_def,Pi.sub_def,φ] at hc hj hi
  rw [integral_sub hc hj,integral_div,
    integral_add (hi s) (hi (-s)),integral_mul_const,
    integral_sub ((oracle u z).integrable _) (ψ.integrable _),hs,sub_self,zero_mul,sub_zero,
    integral_sub (weighted_int (oracle u z) u m s) (weighted_int ψ u m s),
    integral_sub (weighted_int (oracle u z) u m (-s)) (weighted_int ψ u m (-s))]
  simp only [he,oracle_power _ hu]

theorem cost_bound (ψ φ : Test (Columns k)) (hu : colSq u = 1) (hz : 0 < z)
    (s : ℝ) (m : Fin k → ℝ) {K : ℝ}
    (hs : ∀ τ ∈ ({ψ,φ} : Set (Test (Columns k))), (∫ p, τ.reject p ∂columnsLaw 0 m) =
      ∫ p, (oracle u z).reject p ∂columnsLaw 0 m)
    (hk : ∀ τ ∈ ({ψ,φ} : Set (Test (Columns k))), ∀ a : ℝ,
      1-miss z a - (∫ p, τ.reject p ∂columnsLaw (a • u) m) ≤ K) :
    (∫ p, cost ψ φ u z s p ∂columnsLaw 0 m) ≤ 2*K := by
  have h (τ) (ht : τ ∈ ({ψ,φ} : Set (Test (Columns k)))) :
      (∫ p, cost τ (oracle u z) u z s p ∂columnsLaw 0 m) ≤ K := by
    rw [paired_cost τ hu hz s m (hs τ ht)]
    linarith only [hk τ ht s,hk τ ht (-s)]
  have hx := h ψ (by simp)
  have hy := h φ (by simp)
  rw [two_mul]
  refine le_trans ?_ (add_le_add hx hy)
  rw [← integral_add (cost_int _ _ _ _ _ _) (cost_int _ _ _ _ _ _)]
  refine integral_mono (cost_int _ _ _ _ _ _)
    ((cost_int _ _ _ _ _ _).add (cost_int _ _ _ _ _ _)) fun p => ?_
  simp only [cost,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [abs_sub_comm (φ.reject p)]
  exact abs_sub_le _ _ _

end CLRT.DirectionUpper
