module

public import CLRT.UpperLargeGeometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Projection and clipping on acceptance in `sec:logproof`. -/

@[expose] public section
noncomputable section
open Set
namespace CLRT.AcceptanceCone
open Real FirstOrder

variable {k n : ℕ} {a b R c : ℝ} {S T u : Fin k → ℝ}

/-- The perpendicular pairs of `sec:logproof` with first length at most the second. -/

def cone (k : ℕ) : Set (Columns k) :=
  {p | colDot p.1 p.2 = 0 ∧ colSq p.1 ≤ colSq p.2}

/-- Remove the projection of S onto T. At T = 0 this leaves S unchanged. -/

def perp (S T : Fin k → ℝ) := S - (colDot S T / colSq T) • T

/-- Trim only the perpendicular length, retaining the second column. -/

def clip (S T : Fin k → ℝ) :=
  let U := perp S T
  if colSq U ≤ colSq T then U else (√(colSq T) / √(colSq U)) • U


private theorem nn (S : Fin k → ℝ) : 0 ≤ colSq S :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _


private theorem orth (S T : Fin k → ℝ) : colDot (perp S T) T = 0 := by
  by_cases hT : T = 0
  · simp [hT,colDot]
  have h : colSq T ≠ 0 := mt (colSq_eq_zero _).mp hT
  have he : colDot (perp S T) T = colDot S T - colDot S T / colSq T * colSq T := by
    simp only [perp,colDot,colSq,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [he,div_mul_cancel₀ _ h,sub_self]


private theorem dot_perp (S T : Fin k → ℝ) :
    colDot S (perp S T) = colSq (perp S T) := by
  have he : colDot S (perp S T) = colSq (perp S T) +
      (colDot S T / colSq T) * colDot (perp S T) T := by
    simp only [perp,colDot,colSq,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [he,orth,mul_zero,add_zero]


private theorem clipped_length {q d : ℝ} (hq : 0 ≤ q) (hd : q < d) :
    (√q / √d)^2 * d = q := by
  rw [div_pow,sq_sqrt hq,sq_sqrt (hq.trans hd.le),div_mul_cancel₀ _ (hq.trans_lt hd).ne']


theorem clip_mem (S T : Fin k → ℝ) : (clip S T,T) ∈ cone k := by
  change colDot (clip S T) T = 0 ∧ colSq (clip S T) ≤ colSq T
  simp only [clip]
  split
  · rename_i h
    exact ⟨orth _ _,h⟩
  · rename_i h
    refine ⟨?_,by rw [colSq_smul,clipped_length (nn _) (lt_of_not_ge h)]⟩
    have he (t : ℝ) : colDot (t • perp S T) T = t * colDot (perp S T) T := by
      simp only [colDot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
    rw [he,orth,mul_zero]




private theorem displacement {t : ℝ} (S T : Fin k → ℝ) :
    colSq (S - t • perp S T) =
      colSq S - 2*t*colSq (perp S T) + t^2*colSq (perp S T) := by
  have he : S - t • perp S T = fitColumn S (perp S T) 1 (-t) := by
    ext i
    simp [fitColumn,sub_eq_add_neg]
  rw [he,fitColumn_sq,dot_perp]
  ring


private theorem projection_bound (hc : 0 < c)
    (ha : lrStatistic (colSq S) (colSq T) (colDot S T) ≤ c) :
    (colDot S T)^2 / colSq T ≤ c := by
  rcases (nn T).eq_or_lt with h|h
  · rw [←h,div_zero]
    exact hc.le
  rw [div_le_iff₀ h]
  rcases le_total (colSq S) c with hS|hS
  · have hcs : colDot S T ^ 2 ≤ colSq S * colSq T :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ S T
    exact hcs.trans (mul_le_mul_of_nonneg_right hS h.le)
  · exact ((lr_le_iff_det _ _ _ _ hc).mp ha).trans
      (mul_le_mul_of_nonneg_left (by linarith only [hS]) hc.le)


private theorem untrimmed (hc : 0 < c)
    (ha : lrStatistic (colSq S) (colSq T) (colDot S T) ≤ c) :
    colSq (S - perp S T) ≤ c := by
  rw [perp,sub_sub_cancel,colSq_smul]
  rcases (nn T).eq_or_lt with h|h
  · rw [←h,mul_zero]
    exact hc.le
  · rw [div_pow,sq (colSq T),←div_div,div_mul_cancel₀ _ h.ne']
    exact projection_bound hc ha


private theorem trimmed (hd : colSq T < colSq (perp S T)) :
    colSq (S - (√(colSq T) / √(colSq (perp S T))) • perp S T) ≤ colSq S - colSq T := by
  let t := √(colSq T) / √(colSq (perp S T))
  have ht : 0 ≤ t := div_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  have ht' : t ≤ 1 :=
    div_le_one_of_le₀ (sqrt_le_sqrt hd.le) (sqrt_nonneg _)
  have h₁ : t^2 * colSq (perp S T) ≤ t * colSq (perp S T) :=
    mul_le_mul_of_nonneg_right (by nlinarith only [ht,ht']) (nn _)
  have h₂ : t^2 * colSq (perp S T) = colSq T := clipped_length (nn T) hd
  rw [displacement]
  change colSq S - 2*t*colSq (perp S T) + t^2*colSq (perp S T) ≤ _
  linarith only [h₁,h₂]


/-- The cone pair in `sec:logproof` is the zero pair when the second column vanishes. -/
theorem clip_zero (S : Fin k → ℝ) : clip S 0 = 0 := by
  exact (colSq_eq_zero _).mp
    (le_antisymm ((clip_mem S 0).2.trans_eq ((colSq_eq_zero _).mpr rfl)) (nn _))



/-- `sec:logproof`. For any positive cutoff, removal and clipping move
the observation by a squared distance of at most the cutoff itself. -/
theorem clip_distance (hc : 0 < c)
    (ha : lrStatistic (colSq S) (colSq T) (colDot S T) ≤ c) :
    colSq (S - clip S T) ≤ c := by
  simp only [clip]
  split
  · exact untrimmed hc ha
  · rename_i h
    have hS := nonneg_of_mul_nonneg_right
      ((sq_nonneg _).trans ((lr_le_iff_det _ _ _ _ hc).mp ha)) hc
    exact (trimmed (lt_of_not_ge h)).trans (by linarith only [hS])


/-- `sec:logproof`. Every CLRT acceptance, including T = 0, is within
distance √c(0) of the cone, with no change in T. -/
theorem accepted (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (S T : Fin (n+2) → ℝ) (ha : (clrtLevel n hα).1.reject (S,T) = 0) :
    (clip S T,T) ∈ cone (n+2) ∧
      √(colSq (S - clip S T) + colSq (T - T)) ≤ √(knownCritical n α 0) := by
  rw [show (clrtLevel n hα).1.reject (S,T) = _ from
    clrt_reject (knownCritical_measurable n hα) S T] at ha
  have h : lrStatistic (colSq S) (colSq T) (colDot S T) ≤ knownCritical n α (colSq T) := by
    by_contra! ht
    rw [ite_eq_left ht] at ha
    exact one_ne_zero ha
  refine ⟨clip_mem _ _,sqrt_le_sqrt ?_⟩
  rw [sub_self,(colSq_eq_zero _).mpr rfl,add_zero]
  exact (clip_distance (cutoff_positive (n+1) hα _) h).trans (cutoff_upper (n+1) hα _)

end CLRT.AcceptanceCone

