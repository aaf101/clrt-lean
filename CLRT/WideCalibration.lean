module
public import CLRT.WideRoot

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

import Mathlib.Tactic.FieldSimp

/-! Uniform second-order accuracy of the holomorphic calibration (`eq:calibration-large`). -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Metric
namespace CLRT.Wide
open Scale
variable {x r K A d t : ℝ} {w z : ℂ}

local notation "F" => radialCDF 0
variable {α L : ℝ}

private theorem linear_lip (r : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℂ, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖linear y - linear x‖ ≤ C * ‖y-x‖ := by
  have he (u : ℂ) : AnalyticAt ℂ linear u :=
    ((radialCDF_analytic 0 u).deriv.fun_mul analyticAt_id).div_const
  obtain ⟨C,hc⟩ := (isCompact_closedBall (0:ℂ) r).exists_bound_of_continuousOn
    (f:=deriv linear) (fun z _ => (he z).deriv.continuousAt.continuousWithinAt)
  exact ⟨|C|+1,by positivity, fun x y hx hy =>
    (convex_closedBall (0:ℂ) r).norm_image_sub_le_of_norm_deriv_le
      (fun p _ => (he p).differentiableAt)
      (fun p hp => (hc p hp).trans (by linarith [le_abs_self C]))
      (mem_closedBall_zero_iff.mpr hx) (mem_closedBall_zero_iff.mpr hy)⟩

private theorem precision (n : ℕ) (hx : 0 < x) (hL : 0 < L) :
    ∃ K : ℝ, 0 < K ∧ ∀ X ∈ domain 1, ∀ v : ℂ, ‖v‖ ≤ x → ‖v‖ ≤ L/‖X‖ →
      M n X (x+v) = F x →
      ‖deriv F x * v - ((n:ℂ)+1)*linear x/X‖ ≤ K/‖X‖^2 := by
  obtain ⟨C,hC,h⟩ := expansion n (show 0 < x+x by positivity)
  obtain ⟨D,hD,hd⟩ := taylor (x+x)
  obtain ⟨B,hB,hb⟩ := linear_lip (x+x)
  refine ⟨C+D*L^2+‖(n:ℂ)+1‖*(B*L),by positivity,?_⟩
  intro X hX v hv hv' he
  have hp : 0 < ‖X‖ := zero_lt_one.trans hX.1
  have hx' : ‖(x:ℂ)‖ ≤ x+x := by rw [Complex.norm_real,Real.norm_of_nonneg hx.le]; linarith
  have hy' : ‖(x:ℂ)+v‖ ≤ x+x := by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real,Real.norm_of_nonneg hx.le]; gcongr
  have h₁ := h X hp hX.2 _ hy'
  rw [he] at h₁
  have h₂ := (hd _ _ hx' hy').1
  rw [add_sub_cancel_left] at h₂
  have h₂' := h₂.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hv' 2) hD.le)
  have h₃ := hb _ _ hx' hy'
  rw [add_sub_cancel_left] at h₃
  have h₃' : ‖((n:ℂ)+1)*(linear (x+v) - linear x)/X‖ ≤
      ‖(n:ℂ)+1‖*(B*(L/‖X‖))/‖X‖ := by
    rw [norm_div,norm_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h₃.trans
      (mul_le_mul_of_nonneg_left hv' hB.le)) (norm_nonneg _)) hp.le
  have hh := (norm_add_le _ _).trans (add_le_add h₁ h₂')
  have hh' := (norm_sub_le _ _).trans (add_le_add h₃' hh)
  refine le_trans (le_of_eq ?_) (hh'.trans_eq ?_)
  · congr 1
    ring
  · ring

private theorem square (n : ℕ) (hx : 0 < x) (hL : 0 < L) :
    ∃ B : ℝ, 0 < B ∧ ∀ X ∈ domain 1, ∀ v : ℂ, ‖v‖ ≤ x → ‖v‖ ≤ L/‖X‖ →
      M n X (x+v) = F x →
      ‖((x:ℂ)+v)^2 - ((x:ℂ)^2 + ((n:ℂ)+1)*(x:ℂ)^2/X)‖ ≤ B/‖X‖^2 := by
  obtain ⟨C,hC,h⟩ := precision n hx hL
  have hd : deriv F (x:ℂ) ≠ 0 := by
    intro hn
    have hp := radialCDF_deriv_pos 0 hx
    rw [hn,Complex.zero_re] at hp
    exact lt_irrefl _ hp
  let a : ℂ := (2:ℂ) * x / deriv F x
  refine ⟨‖a‖*C+L^2,by positivity,?_⟩
  intro X hX v hv hv' he
  rw [show ((x:ℂ)+v)^2 - ((x:ℂ)^2 + ((n:ℂ)+1)*(x:ℂ)^2/X) =
    a * (deriv F x * v - ((n:ℂ)+1)*linear x/X) + v^2 by
      unfold a linear
      have hne := norm_pos_iff.mp (zero_lt_one.trans hX.1)
      field_simp
      ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_pow,add_div,mul_div_assoc ‖a‖,← div_pow]
  exact add_le_add (mul_le_mul_of_nonneg_left (h _ hX v hv hv' he) (norm_nonneg _))
    (pow_le_pow_left₀ (norm_nonneg _) hv' _)

/-- Appendix C.2, `eq:calibration-large`. The holomorphic cutoff c(X) is
the square of the unique nearby first semiaxis. The domain contains all
sufficiently large X with |arg X| ≤ 3π/8, including both sector boundaries. -/
theorem calibration (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    {c : ℝ} (hc : 0 < c) (hq : (chiSqLaw 1).real (Iic c) = 1-α) :
    ∃ R B r : ℝ, 1 < R ∧ 0 < B ∧ 0 < r ∧ r < Real.sqrt c ∧
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (domain R) ∧
      (∀ᶠ X : ℝ in atTop, (X:ℂ) ∈ domain R ∧ g X = ↑(axisCut n α X)) ∧
      ∀ X : ℂ, R < ‖X‖ → |X.arg| ≤ 3*Real.pi/8 →
        X ∈ domain R ∧ ‖g X - ((c:ℂ) + ((n:ℂ)+1)*c/X)‖ ≤ B/‖X‖^2 ∧
        ∃ z : ℂ, ‖z‖ ≤ r/2 ∧ g X = ((Real.sqrt c:ℂ)+z)^2 ∧
          equation n α (Real.sqrt c) X z = 0 ∧ deriv (equation n α (Real.sqrt c) X) z ≠ 0 ∧
          ∀ v ∈ closedBall (0:ℂ) r, equation n α (Real.sqrt c) X v = 0 → v = z := by
  let x := Real.sqrt c
  have hx : 0 < x := Real.sqrt_pos.mpr hc
  have hs : x^2 = c := Real.sq_sqrt hc.le
  rw [← hs] at hq
  obtain ⟨R,r,L,hR,hr,hrx,hL,g,hg,h⟩ := branch n hx hq
  obtain ⟨B,hB,hb⟩ := square n hx hL
  refine ⟨R,B,r,hR,hB,hr,hrx,fun X => ((x:ℂ) + g X)^2,
    fun X hX => (analyticAt_const.fun_add (hg X hX)).fun_pow 2,
    branch_real n hα hx hq hr (fun X hX => (h X hX).2.2.2.1),?_⟩
  intro X hp ha
  have hX := in_sector (zero_lt_one.trans hR) hp ha
  obtain ⟨hv,he,hd,hu,hl⟩ := h X hX
  refine ⟨hX,?_,g X,hv,rfl,he,hd,hu⟩
  have hm : M n X (x+g X) = F x := by
    rw [radialCDF_real 0 hx,hq,Complex.ofReal_sub,Complex.ofReal_one]
    exact sub_eq_zero.mp he
  have hh := hb X ⟨hR.trans hp,hX.2⟩ _ (by linarith : ‖g X‖ ≤ x) hl hm
  rwa [← Complex.ofReal_pow,hs] at hh
end CLRT.Wide
