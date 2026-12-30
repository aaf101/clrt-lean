module

public import CLRT.PolarChangeDefs
public import CLRT.OracleRadius
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
namespace CLRT.Favor
open Real Oracle FirstOrder
open Conditional (gaussian)
variable {n k : ℕ} {α a b q y d c C t A Y δ K : ℝ}

variable {M B η ε z x s : ℝ}
open Swap

/-- A common window works for every field with a fixed norm bound. -/
structure ChangeWindow (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (B M η : ℝ) : Prop where
  min : 2 ≤ M
  bound : sqrt B ≤ M
  small : η ∈ Ioc (0:ℝ) 1
  valid : ∀ t ≥ (2:ℝ), ∀ d ∈ Icc (1:ℝ) 2, ∀ δ : ℝ, |δ| ≤ η * M →
    ∃ c C K : ℝ, 0 < c ∧ K / sqrt c ≤ M ∧
      Strips c C K (threshold n α t d) |δ|
  radius : ∀ t ≥ (2:ℝ), ∀ d ∈ Icc (1:ℝ) 2,
    |sqrt (threshold n α t d) - zStar hα| ≤ M/t

theorem change_window (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (B : ℝ) :
    ∃ M η : ℝ, ChangeWindow n hα B M η := by
  obtain ⟨c,C,hc,hcc,h⟩ := uniform_boundary n hα
  obtain ⟨r,K,hr,_,hK⟩ := strips_uniform hc hcc
  obtain ⟨A,hA,hz⟩ := radius_rate n hα
  let M := max (max 2 (sqrt B)) (max (K / sqrt c) (3*A))
  have h₁ : 2 ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have h₂ : sqrt B ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have h₃ : K / sqrt c ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have h₄ : 3*A ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hM : 0 < M := by linarith
  refine ⟨M,min (r/M) 1,h₁,h₂,⟨by positivity,min_le_right _ _⟩,?_,?_⟩
  · intro t ht d hd δ hδ
    refine ⟨c,C,K,hc,h₃,hK _ (h _ (show 4 ≤ t^2 by nlinarith) d hd) _
      ⟨abs_nonneg _,hδ.trans ?_⟩⟩
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hM.le).trans_eq
      (div_mul_cancel₀ _ hM.ne')
  · intro t ht d hd
    have htp : 0 < t := by linarith
    have hr : t^2 * |sqrt (threshold n α t d) - zStar hα| ≤ A*(1+d) :=
      hz _ _ (by positivity) (zero_le_one.trans hd.1)
    rw [le_div_iff₀ htp,mul_comm]
    exact (mul_le_mul_of_nonneg_right (by nlinarith : t ≤ t^2)
      (abs_nonneg _)).trans (hr.trans ((by nlinarith only [hA,hd.2] : A*(1+d) ≤ 3*A).trans h₄))

theorem dot_unit (w v : Fin k → ℝ) (hv : colSq v = 1) :
    |colDot w v| ≤ sqrt (colSq w) := by
  rw [show colDot w v = colDot v w by simp [colDot,mul_comm]]
  exact abs_le_sqrt (sub_nonneg.mp (perp_mem v w hv).1)

theorem ChangeWindow.width {hα : α ∈ Ioo (0:ℝ) 1} (h : ChangeWindow n hα B M η)
    (ht : 2 ≤ t) (hε : ε ∈ Icc (0:ℝ) η) {w v : Fin (n+1) → ℝ}
    (hw : colSq w ≤ B) (hv : colSq v = 1) :
    |ε/t * colDot w v| ≤ η*M ∧ |ε/t * colDot w v| ≤ M/t := by
  have hu := (dot_unit w v hv).trans ((sqrt_le_sqrt hw).trans h.bound)
  have hp : 0 < t := by linarith only [ht]
  rw [abs_mul,abs_of_nonneg (div_nonneg hε.1 hp.le)]
  constructor
  · exact mul_le_mul ((div_le_self hε.1 (by linarith)).trans hε.2) hu (abs_nonneg _) h.small.1.le
  · rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right ((mul_le_of_le_one_left (abs_nonneg _)
      (hε.2.trans h.small.2)).trans hu) hp.le

theorem root_move (hc : 0 < c) (hK : K / sqrt c ≤ M)
    (hY : Y ∈ Icc c C) (hy : y ∈ Icc (c/2) (2*C)) (hh : |y-Y| ≤ K*|δ|) :
    |sqrt y - sqrt Y| ≤ M*|δ| := by
  have hp := (show 0 ≤ c/2 by positivity).trans hy.1
  have hq := hc.le.trans hY.1
  calc
    |sqrt y - sqrt Y| = |sqrt y - sqrt Y| * sqrt c / sqrt c :=
      (mul_div_cancel_right₀ _ (sqrt_pos.mpr hc).ne').symm
    _ ≤ |sqrt y - sqrt Y| * (sqrt y + sqrt Y) / sqrt c :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((sqrt_le_sqrt hY.1).trans (le_add_of_nonneg_left (sqrt_nonneg y)))
        (abs_nonneg _)) (sqrt_nonneg _)
    _ = |y - Y| / sqrt c := by
      rw [← abs_of_nonneg (by positivity : 0 ≤ sqrt y + sqrt Y),← abs_mul,mul_comm _ (sqrt y + sqrt Y),
        ← sq_sub_sq,sq_sqrt hp,sq_sqrt hq]
    _ ≤ K * |δ| / sqrt c := div_le_div_of_nonneg_right hh (sqrt_nonneg _)
    _ = K / sqrt c * |δ| := (div_mul_eq_mul_div _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hK (abs_nonneg _)

end CLRT.Favor

