module

public import CLRT.FisherWeightedEvents
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Retaining the exponential factor in the local bound for `eq:fisher`. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace CLRT.Fisher.Window.Decay
open Real Oracle FirstOrder
variable {n k : ℕ} {α a b q y d C c t A δ : ℝ}
variable {x x' l l' z B m p : ℝ}

open Conditional (gaussian)
open Rates

def discount (a : ℝ) := exp (-(a^2)/16384)

theorem positive (a : ℝ) : 0 < discount a := exp_pos _

private theorem absorb (a C m : ℝ) :
    exp (-(a^2)/2) * (a^2 * (16*front a C m)^2) ≤
      discount a * (8*16^2*exp (32*C)*m^2) := by
  have ha : a^2 ≤ 8*exp (a^2/8) := by linarith [add_one_le_exp (a^2/8)]
  have hl := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ha (sq_nonneg (16*front a C m))) (exp_pos (-(a^2)/2)).le
  apply hl.trans
  unfold front
  calc
    _ = (exp (-(a^2)/2)*exp (a^2/8)*exp (a^2/8+16*C)*exp (a^2/8+16*C)) * (8*16^2*m^2) := by ring
    _ ≤ (discount a * exp (32*C)) * (8*16^2*m^2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      simp only [discount,←exp_add,exp_le_exp]
      linarith [sq_nonneg a]
    _ = _ := by ring

private theorem absorb_block (a b C m : ℝ) (hz : 0 < z) (hB : 0 ≤ B) (x y : ℝ) :
    b^4 * (2*exp (-(a^2)/2) * ((x^2+y^2) * (4/z*a^2*(16*front a C m)^2*B))) ≤
      discount a * (2*block C z B) * (b^4 * (x^2+y^2) * m^2) := by
  have h' := mul_le_mul_of_nonneg_left (absorb a C m)
    (show 0 ≤ b^4 * 2 * (x^2+y^2) * (4/z) * B by positivity)
  unfold block
  linarith only [h']


private theorem good_cell (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns (n+2)))
    (ha : a ≠ 0) (hb : b ≠ 0) (u t : Fin (n+2) → ℝ) (hu : colSq u = 1)
    (ht : colSq t ≤ b^2/1024) :
    let T := b • u+t
    let φ := (clrtLevel n hα).1
    let C := knownCritical n α 0
    let B := ∫ d, exp (d/4) ∂chiSqLaw (n+1)
    let v := lineUnit T
    let m := slope b C (colSq t) (perp v u) (ratio x x')
    conditionalRejection ψ T = conditionalRejection φ T →
      b^4 * (x^2 * pair ψ φ u a T + x'^2 * pair ψ φ (mirror T u) a T) ≤
        discount a * (2*block C (zStar hα) B) * (b^4 * (x^2+x'^2) * m^2) := by
  intro T φ C B v m hs
  have hc : 0 ≤ C := (critical_positive n hα _).le
  have hB : 0 ≤ B := integral_nonneg fun _ => (exp_pos _).le
  have hq : 0 < colSq T := lt_of_lt_of_le (by positivity) (good_angle b hb u t hu ht).1
  have hz := (zStar_spec hα).1
  have hv := lineUnit_unit T hq
  have hm : 0 ≤ m := slope_nonneg _ _ hc (by unfold colSq; positivity)
  let c := knownCritical n α (colSq T)
  obtain ⟨hi,he⟩ := balance ψ φ T u a c x x' hu hs
  obtain ⟨hg,hg'⟩ := projected_strip_bound (n+1) a C hm hz
    (zstar_below n hα (colSq T)) v hv
  have hh := integral_mono hi (hg.const_mul (x^2+x'^2))
    (fun S => mul_le_mul_of_nonneg_left
      (score_le n hα ψ ha hb (ratio_abs x x') u t S hu ht) (by positivity))
  conv_rhs at hh => rw [integral_const_mul]
  rw [he]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (hh.trans (mul_le_mul_of_nonneg_left hg' (add_nonneg (sq_nonneg x) (sq_nonneg x')))) (by positivity))
      (by positivity)).trans (absorb_block a b C m hz hB _ _)


private theorem large_cell (ht : b^2/1024 ≤ t) (hab : a^2 ≤ b^2) :
    b^4 * 2 ≤ discount a * (2*16384^2) * exp (t/4) := by
  have he : b^2 ≤ 16384*exp (t/16) := by linarith [add_one_le_exp (t/16)]
  have hh := pow_le_pow_left₀ (sq_nonneg b) he 2
  rw [mul_pow,sq (exp _),← exp_add,← pow_mul] at hh
  have hE : exp (t/16+t/16) ≤ discount a * exp (t/4) := by
    rw [discount,←exp_add,exp_le_exp]; linarith [sq_nonneg b]
  norm_num at hh
  linarith only [hh,hE]

/-- Data-space estimate for a pair of directions reflected around the observed
second column. This is the local comparison underlying `eq:fisher`. -/
theorem weighted_event (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ ψ : Test (Columns (n+2)), ∀ a b : ℝ, a ≠ 0 → b ≠ 0 → a^2 ≤ b^2 →
      ∀ u T : Fin (n+2) → ℝ, colSq u = 1 →
      let φ := (clrtLevel n hα).1
      conditionalRejection ψ T = conditionalRejection φ T →
      ∀ x x' l l' : ℝ, (√(colSq (u-mirror T u)) ≤ 1/2 → |x-x'| ≤ √(colSq (u-mirror T u))*(l+l')) →
      b^4 * (x^2 * pair ψ φ u a T + x'^2 * pair ψ φ (mirror T u) a T) ≤
        discount a * K * exp (colSq (T - b • u)/4) * ((x^2+l^2)+(x'^2+l'^2)) := by
  let C := knownCritical n α 0
  let B := ∫ d, exp (d/4) ∂chiSqLaw (n+1)
  let D := block C (zStar hα) B
  have hc : 0 ≤ C := (critical_positive n hα _).le
  have hB : 0 ≤ B := integral_nonneg fun _ => (exp_pos _).le
  have hD : 0 ≤ D := by
    have := (zStar_spec hα).1
    unfold D block
    positivity
  refine ⟨max (2*D*slopeK C) (2*16384^2),lt_max_of_lt_right (by norm_num),?_⟩
  intro ψ a b ha hb hab u T hu φ hs x y l m hl
  let t := T-b • u
  have ht' : 0 ≤ colSq t := by unfold colSq;positivity
  have he : b • u + t = T := add_sub_cancel _ _
  by_cases ht : colSq t ≤ b^2/1024
  · have hh := good_angle b hb u t hu ht
    dsimp only at hh
    rw [he] at hh
    have hT : 0 < colSq T := lt_of_lt_of_le (by positivity) hh.1
    have hclose : √(colSq (u-mirror T u)) ≤ 1/2 := by
      rw [mirror_distance T u hT,sqrt_le_iff]
      exact ⟨by norm_num,by linarith [hh.2.2.2.2]⟩
    specialize hl hclose
    rw [mirror_distance T u hT] at hl
    have hL := slope_lip hb hc ht' (perp_mem _ u (lineUnit_unit T hT)).1
      hh.2.2.2.1 hl
    have hcell := good_cell (x := x) (x' := y) n hα ψ ha hb u t hu ht
    dsimp only at hcell
    rw [he] at hcell
    refine ((hcell hs).trans (mul_le_mul_of_nonneg_left hL (mul_nonneg (positive a).le (by positivity)))).trans ?_
    rw [← mul_assoc,← mul_assoc, mul_assoc (discount a) (2*D) (slopeK C)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) (positive a).le) (exp_pos _).le) (by positivity)
  · have h₁ := mul_le_mul_of_nonneg_left (pair_le_two ψ φ u a T) (sq_nonneg x)
    have h₂ := mul_le_mul_of_nonneg_left (pair_le_two ψ φ (mirror T u) a T) (sq_nonneg y)
    have h₃ := (large_cell (le_of_not_ge ht) hab).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right (2*D*slopeK C) _) (positive a).le) (exp_pos _).le)
    have h₄ : x^2*pair ψ φ u a T + y^2*pair ψ φ (mirror T u) a T ≤
        2*((x^2+l^2)+(y^2+m^2)) := by linarith [sq_nonneg l,sq_nonneg m]
    refine (mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ b^4)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₃ (by positivity)


end CLRT.Fisher.Window.Decay
