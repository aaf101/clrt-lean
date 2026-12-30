module
public import CLRT.SlopeReserveWindowMeas
import all CLRT.ReserveRule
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


variable {δ E : ℝ} {p : ℝ × ℝ}


open Oracle (perp lineUnit)

theorem block_mass (n : ℕ) (l s A : ℝ) :
    (∫ p, (block l s A).indicator 1 p ∂ydLaw n) = mass n l s A := by
  have hi : Integrable (1 : ℝ × ℝ → ℝ) (ydLaw n) := integrable_const _
  rw [ydLaw,integral_prod_symm _ (hi.indicator (block_meas l s A)),
    mass,←integral_indicator (band_meas _)]
  refine integral_congr_ae (ae_of_all _ fun d => ?_)
  by_cases hd : d ∈ band l
  · rw [indicator_of_mem hd,cdf,←integral_indicator_one measurableSet_Iic]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by simp [block,indicator,hd]
  simp [indicator,block,hd]

theorem change_integral (h : ∀ t ≥ L, Fit n α ℓ H t z E δ) (t : ℝ) :
    (∫ p, change n α ℓ H L t p ∂ydLaw n) = 0 := by
  by_cases ht : L ≤ t
  · have hi : Integrable (1 : ℝ × ℝ → ℝ) (ydLaw n) := integrable_const _
    simp only [change,ite_eq_left ht]
    rw [integral_sub (hi.indicator (block_meas _ _ _)) (hi.indicator (block_meas _ _ _)),
      block_mass,block_mass,(h t ht).cal.equal]
    exact sub_self _
  simp [change,ht]

theorem change_int (n : ℕ) (α ℓ H L t : ℝ) :
    Integrable (change n α ℓ H L t) (ydLaw n) := by
  have hm : Measurable (change n α ℓ H L t) := by
    unfold change
    split_ifs <;> first | exact measurable_const | exact
      (measurable_const.indicator (block_meas _ _ _)).sub (measurable_const.indicator (block_meas _ _ _))
  exact Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun p => by
    rw [Real.norm_eq_abs];exact abs_change _ _ _ _ _ _ p)

private theorem binary_point (hα : α ∈ Ioo (0:ℝ) 1)
    (h : ∀ t ≥ L, Fit n α ℓ H t z E δ) (p : Data) :
    let r := (knownRule n hα).reject p +
      change n α ℓ H L (Real.sqrt p.1.1) (p.1.2^2/p.1.1,p.2)
    r = 0 ∨ r = 1 := by
  rcases p with ⟨⟨q,x⟩,d⟩
  dsimp only [change]
  split
  · rename_i ht
    have ht' : 0 < Real.sqrt q := zero_lt_one.trans_le (h _ ht).time
    have he := Reserve.known_reject n hα (Real.sqrt q) x d ht'
    rw [Real.sq_sqrt (Real.sqrt_pos.mp ht').le,←old_eq] at he
    rw [he]
    by_cases hd : d ∈ band (start ℓ (√q))
    · simp [indicator,block,hd]
      split_ifs <;> norm_num <;> linarith
    simp [indicator,block,hd]
    exact le_or_gt _ _
  rw [add_zero]
  exact clrt_binary (knownCritical_measurable n hα) _

/-- The original recalibrated rule of `sec:invariant` and the moving-band
rule of `sec:angular`, expressed in the canonical invariant data. -/
def rule (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (h : ∀ t ≥ L, Fit n α ℓ H t z E δ) : Test Data where
  reject p := (knownRule n hα).reject p +
    change n α ℓ H L (Real.sqrt p.1.1) (p.1.2^2/p.1.1,p.2)
  measurable := (knownRule n hα).measurable.add
    ((change_meas n hα h).comp
      (show Measurable (fun p : Data => (Real.sqrt p.1.1,p.1.2^2/p.1.1,p.2)) by fun_prop))
  bounds p := by
    rcases binary_point hα h p with hh|hh
    · rw [hh]; exact ⟨le_rfl,zero_le_one⟩
    · rw [hh]; exact ⟨zero_le_one,le_rfl⟩

theorem rule_binary (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (h : ∀ t ≥ L, Fit n α ℓ H t z E δ) : (rule n hα h).Binary := binary_point hα h

theorem rule_eq (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (h : ∀ t ≥ L, Fit n α ℓ H t z E δ)
    (S T : Fin (n+2) → ℝ) (hq : 0 < colSq T) :
    (asTest (rule n hα h) _).reject (S,T) -
      (asTest (knownRule n hα) _).reject (S,T) =
        change n α ℓ H L (Real.sqrt (colSq T)) (colDot (lineUnit T) S ^ 2,perp (lineUnit T) S) := by
  have he : colDot (lineUnit T) S = colDot S T / Real.sqrt (colSq T) := by
    simp only [lineUnit,colDot,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [asTest,rule,Function.comp_apply,statistic,sq_abs,add_sub_cancel_left]
  rw [perp,he,div_pow,Real.sq_sqrt hq.le]

theorem rule_similar (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (h : ∀ t ≥ L, Fit n α ℓ H t z E δ) :
    CondSimilar α (asTest (rule n hα h) (n+2)) :=
  Reserve.conditional_transfer (change_meas n hα h) (rule_eq n hα h)
    (change_integral h) (known_clrt_condSimilar n hα)

theorem power (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (h : ∀ t ≥ L, Fit n α ℓ H t z E δ) (a b : ℝ) (u : Fin (n+2) → ℝ)
    (hu : colSq u = 1) :
    Integrable (fun T => conditional n α ℓ H L a b (Real.sqrt (colSq T)))
      (Conditional.gaussian (b • u)) ∧
    meanPower (rule n hα h) a b u - meanPower (knownRule n hα) a b u =
      Real.exp (-(a^2)/2) * ∫ T, conditional n α ℓ H L a b (Real.sqrt (colSq T))
        ∂Conditional.gaussian (b • u) :=
  Reserve.meanPower_difference (change_meas n hα h) (rule_eq n hα h) a b hu

end CLRT.SlopeWindow

