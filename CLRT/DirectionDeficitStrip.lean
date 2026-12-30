module

public import CLRT.DirectionDeficitBound
public import CLRT.FisherWeightedMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! The narrow strip in `eq:complex` with a width depending on the residual. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
namespace CLRT.DirectionUpper
open Oracle Conditional FirstOrder

variable {n k : ℕ} {u : Fin k → ℝ} {s b α z : ℝ}
open Fisher Real

private theorem outside_strip {x w : ℝ} 
    (ho : x^2 ∉ Icc (z^2-w) (z^2+w)) :
    w ≤ 2*|cosh x-cosh z| := by
  rcases le_total |x| |z| with h|h
  · have hh := pow_le_pow_left₀ (abs_nonneg x) h 2
    rw [sq_abs,sq_abs] at hh
    by_contra! he
    apply ho
    constructor <;> linarith [cosh_square_gap z x h,neg_le_abs (cosh x-cosh z),abs_nonneg (cosh x-cosh z)]
  · have hh := pow_le_pow_left₀ (abs_nonneg z) h 2
    rw [sq_abs,sq_abs] at hh
    by_contra! he
    apply ho
    constructor <;> linarith [cosh_square_gap x z h,le_abs_self (cosh x-cosh z),abs_nonneg (cosh x-cosh z)]

private theorem scalar_strip {d x H B : ℝ} (hd : 0 ≤ d) (hh : H ∈ Icc (0:ℝ) 1)
    (hB : 0 < B) (z : ℝ) :
    H*(1+√d) ≤ 2*B * Window.strip 1 0 (1/B) (z^2) (x^2,d) +
      (4*B*exp (1/2)) * (H * exp (-((1:ℝ)^2)/2) * |cosh (1*x)-cosh (1*z)|) := by
  let w := Window.width 1 0 (1/B) d
  have hw : 1+√d ≤ 2*B*w := by
    have he : 1 ≤ cap 1 0 d := one_le_exp_iff.mpr (by positivity)
    calc
      _ ≤ 2*(1+d) := by nlinarith [sq_sqrt hd,sq_nonneg (√d-1)]
      _ ≤ 2*(1+d)*cap 1 0 d := le_mul_of_one_le_right (by positivity) he
      _ = _ := by unfold w Window.width; field_simp
  have he : (4*B*exp (1/2)) * (H * exp (-((1:ℝ)^2)/2) * |cosh (1*x)-cosh (1*z)|) =
      4*B*H*|cosh x-cosh z| := by
    rw [one_pow,one_mul,one_mul,neg_div,exp_neg]
    field_simp
  rw [he]
  have hn := hh.1
  unfold Window.strip
  dsimp only
  split
  next h =>
    rw [one_pow,one_mul]
    exact (mul_le_of_le_one_left (by positivity) hh.2).trans
      (hw.trans (le_add_of_nonneg_right (by positivity)))
  next h =>
    rw [mul_zero,zero_add]
    have hj := outside_strip (x := x) (w := w) (z := z) h
    calc
      _ ≤ H*(2*B*(2*|cosh x-cosh z|)) := mul_le_mul_of_nonneg_left
        (hw.trans (mul_le_mul_of_nonneg_left hj (by positivity))) hn
      _ = _ := by ring

def stripCost (u : Fin k → ℝ) (z B : ℝ) (p : Columns k) :=
  Window.strip 1 0 (1/B) (z^2) ((colDot u p.1)^2,perp u p.1)

def perpCost (ψ φ : Test (Columns k)) (u : Fin k → ℝ) (p : Columns k) :=
  |ψ.reject p - φ.reject p| * (1+√(perp u p.1))

theorem perp_le (ψ φ : Test (Columns k)) (hu : colSq u = 1)
    {B : ℝ} (hB : 0 < B) (z : ℝ) (p : Columns k) :
    perpCost ψ φ u p ≤ 2*B * stripCost u z B p +
      (4*B*exp (1/2)) * cost ψ φ u z 1 p := by
  have hh : |ψ.reject p-φ.reject p| ∈ Icc (0:ℝ) 1 := by
    obtain ⟨h₁,h₂⟩ := ψ.bounds p
    obtain ⟨h₃,h₄⟩ := φ.bounds p
    exact ⟨abs_nonneg _,abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩⟩
  exact scalar_strip (x := colDot u p.1) (perp_mem u p.1 hu).1 hh hB z

theorem strip_cost_bound (n : ℕ) (hz : 0 < z) :
    ∃ K : ℝ, 0 < K ∧ ∀ (u m : Fin (n+2) → ℝ), colSq u = 1 → ∀ B : ℝ, 0 < B →
      Integrable (stripCost u z B) (columnsLaw 0 m) ∧
        (∫ p, stripCost u z B p ∂columnsLaw 0 m) ≤ K/B^2 := by
  let J := ∫ d, exp (d/4) ∂chiSqLaw (n+1)
  have hJ : 0 ≤ J := integral_nonneg fun _ => (exp_pos _).le
  let K := 4/z * (16*exp (1/8))^2 * J
  have hk : 0 ≤ K := by unfold K; positivity
  refine ⟨K+1,by positivity,?_⟩
  intro u m hu B hB
  obtain ⟨hi,hg⟩ := Window.projected_strip_bound (n+1) 1 0 (m := 1/B) (by positivity)
    hz (c := z^2) (by rw [sqrt_sq hz.le]) u hu
  refine ⟨hi.comp_fst _,?_⟩
  unfold stripCost columnsLaw
  rw [integral_fun_fst (fun S => Window.strip 1 0 (1/B) (z^2) ((colDot u S)^2,perp u S)),
    probReal_univ,one_smul]
  refine hg.trans ?_
  refine le_trans (b := K / B^2) ?_ (by gcongr; linarith)
  unfold Window.front K J
  simp only [one_pow,mul_one,mul_zero,add_zero]
  exact le_of_eq (by field_simp)

end CLRT.DirectionUpper
