module

public import CLRT.SwapInterval
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The adjacent-interval rule in the data coordinates

Appendix `sec:logproof` changes the CLRT on a region where its
conditional boundary stays in a compact subset of the positive line.
The changes are binary and depend only on q, the squared projection y
and the residual d.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace CLRT.Swap
open Oracle

variable {α : ℝ}

/-- Appendix `sec:logproof`. Restrict the exchange to large q and
bounded residuals, with exponentially declining probability width. -/
def change (n : ℕ) (α θ ε q y d : ℝ) :=
  if 4 ≤ q ∧ d ∈ Icc (1:ℝ) 2
  then delta (Rates.boundary (knownCritical n α) q d) (ε * Real.exp (-θ*q)) y
  else 0

theorem change_abs (n : ℕ) (α θ ε q y d : ℝ) : |change n α θ ε q y d| ≤ 1 := by
  unfold change
  split
  · exact delta_abs _ _ _
  · simp

theorem change_measurable (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (θ ε : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {q y d : Ω → ℝ}
    (hq : Measurable q) (hy : Measurable y) (hd : Measurable d) :
    Measurable (fun ω => change n α θ ε (q ω) (y ω) (d ω)) := by
  have hc := (knownCritical_measurable n hα).comp hq
  refine Measurable.ite
    ((measurableSet_le measurable_const hq).inter (hd measurableSet_Icc))
    (delta_measurable_apply ?_ ?_ hy) measurable_const
  · exact hc.mul (measurable_const.sub (hd.div (hq.add hc)))
  · exact measurable_const.mul (measurable_const.mul hq).exp

/-- Appendix `sec:logproof`. Throughout the active region the squared
threshold lies between half the limiting cutoff and the cutoff at zero. -/
theorem uniform_boundary (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ q : ℝ, 4 ≤ q → ∀ d ∈ Icc (1:ℝ) 2,
      Rates.boundary (knownCritical n α) q d ∈ Icc c C := by
  have hz := sq_pos_of_pos (zStar_spec hα).1
  have h (q : ℝ) : zStar hα ^ 2 < knownCritical n α q :=
    (Calibration.cutoff_bounds (chiCalibration n) hα (le_max_right _ _) hz
      (FirstOrder.zStar_cdf hα)).1
  refine ⟨zStar hα ^ 2 / 2,knownCritical n α 0,by positivity,
    by linarith only [hz,h 0],?_⟩
  intro q hq d hd
  have hc := hz.trans (h q)
  have hp : 0 < q + knownCritical n α q := by linarith only [hc,hq]
  have h₁ : 0 ≤ d/(q + knownCritical n α q) :=
    div_nonneg (zero_le_one.trans hd.1) hp.le
  have h₂ : d/(q + knownCritical n α q) ≤ 1/2 := by
    rw [div_le_iff₀ hp]
    linarith only [hc,hq,hd.2]
  constructor
  · unfold Rates.boundary
    linarith only [h q,mul_le_mul_of_nonneg_left h₂ hc.le]
  · exact (mul_le_of_le_one_right hc.le (sub_le_self _ h₁)).trans
      (FirstOrder.cutoff_upper (n+1) hα q)

private theorem reduced_reject (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (q z d : ℝ) (hq : 0 < q) :
    (knownRule n hα).reject ((q,z),d) =
      if Rates.boundary (knownCritical n α) q d < z^2/q then 1 else 0 := by
  let c := knownCritical n α q
  have hc : 0 < c := FirstOrder.cutoff_positive (n+1) hα q
  change (if c < lrStatistic (d + z^2/q) q z then (1:ℝ) else 0) = _
  apply if_congr _ rfl rfl
  rw [← not_le,lr_le_iff _ _ _ _ hc,acceptance_iff _ _ _ _ (z^2/q) d hq hc rfl
    (add_sub_cancel_right d (z^2/q)).symm,← le_sub_iff_add_le,div_le_iff₀ hc,
    mul_comm _ c,not_le]
  rfl

private theorem changed_binary (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (θ ε q z d : ℝ) :
    let r := (knownRule n hα).reject ((q,z),d) + change n α θ ε q (z^2/q) d
    r = 0 ∨ r = 1 := by
  intro r
  unfold r change
  by_cases ha : 4 ≤ q ∧ d ∈ Icc (1:ℝ) 2
  · obtain ⟨_,_,hc,_,h⟩ := uniform_boundary n hα
    rw [ite_eq_left ha,reduced_reject n hα _ _ _ (by linarith only [ha.1])]
    exact flip_binary (hc.trans_le (h q ha.1 d ha.2).1) _ _
  · rw [ite_eq_right ha,add_zero]
    exact clrt_binary (knownCritical_measurable n hα) _

/-- Appendix `sec:logproof`. The test obtained by exchanging rejection
on the adjacent intervals, before mixing with an improving rule. -/
def swapped (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (θ ε : ℝ) : Test Data where
  reject p := (knownRule n hα).reject p + change n α θ ε p.1.1 (p.1.2^2/p.1.1) p.2
  measurable := (knownRule n hα).measurable.add
    (change_measurable n hα θ ε (measurable_fst.comp measurable_fst)
      (((measurable_snd.comp measurable_fst).pow_const _).div (measurable_fst.comp measurable_fst))
      measurable_snd)
  bounds p := by
    rcases changed_binary n hα θ ε p.1.1 p.1.2 p.2 with h|h
    · rw [h]
      exact ⟨le_rfl,zero_le_one⟩
    · rw [h]
      exact ⟨zero_le_one,le_rfl⟩

/-- Appendix `sec:logproof`. Outside the mixing step, the modified
test always makes a deterministic decision. -/
theorem swapped_binary (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (θ ε : ℝ) :
    (swapped n hα θ ε).Binary :=
  fun p => changed_binary n hα θ ε p.1.1 p.1.2 p.2

private theorem change_data (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (θ ε : ℝ)
    (S T : Fin (n+2) → ℝ) :
    (asTest (swapped n hα θ ε) (n+2)).reject (S,T) -
      (asTest (knownRule n hα) (n+2)).reject (S,T) =
        change n α θ ε (colSq T) (colDot S T ^ 2 / colSq T)
          (colSq S - colDot S T ^ 2 / colSq T) := by
  simp only [asTest,swapped,Function.comp_apply,statistic,sq_abs,add_sub_cancel_left]

/-- Appendix `sec:logproof`. Express the signed change through the
squared projection and perpendicular residual given T. -/
theorem swapped_eq (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (θ ε : ℝ)
    (S T : Fin (n+2) → ℝ) (hq : 0 < colSq T) :
    (asTest (swapped n hα θ ε) (n+2)).reject (S,T) -
      (asTest (knownRule n hα) (n+2)).reject (S,T) =
        change n α θ ε (colSq T) (colDot (lineUnit T) S ^ 2) (perp (lineUnit T) S) := by
  have he : colDot (lineUnit T) S = colDot S T / Real.sqrt (colSq T) := by
    simp only [lineUnit,colDot,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [change_data,perp,he,div_pow,Real.sq_sqrt hq.le]

/-- Appendix `sec:logproof`. Below the chosen threshold in q,
including q = 0, the two tests agree. -/
theorem swapped_small (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (θ ε : ℝ)
    (S T : Fin (n+2) → ℝ) (hq : colSq T < 4) :
    (asTest (swapped n hα θ ε) (n+2)).reject (S,T) -
      (asTest (knownRule n hα) (n+2)).reject (S,T) = 0 := by
  rw [change_data,change,ite_eq_right (fun h => hq.not_ge h.1)]

end CLRT.Swap
