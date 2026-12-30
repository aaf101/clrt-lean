module

public import CLRT.SectorRate
public import CLRT.SectorMiddle
import all CLRT.SectorMiddle
import all CLRT.SectorMiddleExponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp


@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Metric Set Real
open scoped ComplexConjugate
namespace CLRT.Sector
open Complex (I)

private theorem absorb_rate (n : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    ∀ᶠ R : ℝ in atTop, ∀ z : ℂ, ‖z‖ = R →
      √(2/π) * ‖z‖ * (K * (Real.exp (-(R^2)/8) * (1 + ‖Complex.exp (-(z^2)/2)‖))) ≤
        1/R^2 * (1 + ‖lambda n z‖) := by
  filter_upwards [decays (n+2) one_pos (K*(1+√(2/π))),eventually_ge_atTop (1:ℝ)] with R hd hR
  intro z hz
  have hi := weighted_exp n (show 1 ≤ ‖z‖ by rwa [hz])
  rw [hz] at hi ⊢
  have hr := zero_lt_one.trans_le hR
  calc
    _ = (K * R * Real.exp (-(R^2)/8)) * (√(2/π) * (1 + ‖Complex.exp (-(z^2)/2)‖)) := by ring
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_left hi (show 0 ≤ K * R * Real.exp (-(R^2)/8)
        by positivity)).trans
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [le_div_iff₀ (by positivity)]
      convert hd using 1
      rw [pow_add _ (n+2)]
      ring


/-- The middle contour is smaller than the required inverse radius squared. -/
theorem middle_rate (n : ℕ) {K : ℝ} (hK : 0 < K) :
    ∀ᶠ R : ℝ in atTop, ∀ q : ℂ, ‖q‖ = 1 → 0 ≤ q.re → 0 ≤ q.im →
      ∀ w : ℂ, ‖w‖ ≤ K →
      let z := (R:ℂ)*q
      let d := (conj q)^2/4
      let f := middle n (g n) z w
      ‖(↑(Real.sqrt (2/Real.pi)):ℂ) * z *
        (line f d (d - I) + line f (d - I) (1 + d - I) + line f (1 + d - I) (1+d))‖ ≤
        1/R^2 * (1 + ‖lambda n z‖) := by
  have hc : Continuous (g n) := continuous_iff_continuousAt.mpr fun z =>
    (g_analytic n z).continuousAt
  obtain ⟨C,hg⟩ := (isCompact_closedBall (0:ℂ) (K^2*4)).exists_bound_of_continuousOn
    hc.continuousOn
  have h0 : 0 ≤ C := (norm_nonneg _).trans (hg 0 (mem_closedBall_self
    (mul_nonneg (pow_nonneg hK.le _) (by norm_num))))
  filter_upwards [absorb_rate n (K := 3*(2^(n+1)*C)) (by positivity),
    eventually_gt_atTop (0:ℝ)] with R h hR
  intro q hq hr hi w hw z d f
  have hz : ‖z‖ = R := by
    rw [show z = (R:ℂ)*q from rfl,norm_mul,hq,mul_one,Complex.norm_real,Real.norm_of_nonneg hR.le]
  obtain ⟨hd,hdi,h₁,h₂⟩ := initial_displacement hq hr hi
  have hL {a b : ℂ} (hab : middleEdge d a b) :=
    middle_bound n hg hd hdi h₁ h₂ hw hab R
  have ha := hL (a := d) (b := d-I) (.inl ⟨rfl,rfl⟩)
  have hb := hL (a := d-I) (b := 1+d-I) (.inr (.inl ⟨rfl,rfl⟩))
  have hd' := hL (a := 1+d-I) (b := 1+d) (.inr (.inr ⟨rfl,rfl⟩))
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  apply le_trans _ (h z hz)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_add_le _ _).trans (le_trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add ha hb)) hd') ?_)
  dsimp only [z]
  exact le_of_eq (by ring)

end CLRT.Sector

