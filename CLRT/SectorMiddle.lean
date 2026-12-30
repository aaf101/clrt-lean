module

public import CLRT.SectorMiddleExponential
public import CLRT.SectorRadial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Filter Set Real Metric
open scoped ComplexConjugate
namespace CLRT.Sector
open Complex (I)

variable {d a b q w : ℂ} {R K C : ℝ}
private theorem middle_bound (n : ℕ)
    (hg : ∀ z ∈ closedBall (0:ℂ) (K^2*4), ‖g n z‖ ≤ C)
    (h₀ : ‖d‖ = 1/4) (h₁ : d.im ≤ 0) (hd : q^2*d = 1/4) (hi : 0 ≤ (q^2).im)
    (hw : ‖w‖ ≤ K) (hab : middleEdge d a b) (R : ℝ) :
    let z := (R:ℂ)*q
    ‖line (middle n (g n) z w) a b‖ ≤
      2^(n+1)*C*(Real.exp (-(R^2)/8)*(1+‖Complex.exp (-(z^2)/2)‖)) := by
  intro z
  unfold line
  apply le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C :=
    2^(n+1)*C*(Real.exp (-(R^2)/8)*(1+‖Complex.exp (-(z^2)/2)‖))) ?_)
  · simp
  intro t ht
  rw [uIoc_of_le zero_le_one] at ht
  have ht' := Ioc_subset_Icc_self ht
  have hed := (middle_coordinates hab ht').1
  let T := a + t*(b-a)
  obtain ⟨_,hl,_,hu⟩ := middle_bounds h₀ h₁ hab ht'
  change 1/4 ≤ ‖T‖ at hl
  change ‖1-T‖ ≤ 4 at hu
  have hl' : 1 ≤ ‖2*low T‖ := by
    rw [norm_mul,Complex.norm_ofNat]
    have he : ‖low T‖^2 = ‖T‖ := by rw [← norm_pow,low_sq]
    nlinarith [norm_nonneg (low T)]
  have hu' : ‖high (1-T)‖ ≤ 2 := by
    have he : ‖high (1-T)‖^2 = ‖1-T‖ := by rw [← norm_pow, high_sq]
    nlinarith
  have hh : ‖g n (w^2*(1-T))‖ ≤ C := by
    apply hg
    rw [mem_closedBall_zero_iff,norm_mul,norm_pow]
    gcongr
  have hex := middle_exp hd hi hab ht' R
  rw [norm_mul,hed,one_mul]
  change ‖middle n (g n) z w T‖ ≤ _
  rw [middle,norm_div,norm_mul,norm_mul,norm_pow]
  apply (div_le_self (by positivity) hl').trans
  rw [mul_comm (2^(n+1)*C),← mul_assoc]
  exact mul_le_mul (mul_le_mul hex (pow_le_pow_left₀ (norm_nonneg _) hu' _) (by positivity)
    (by positivity)) hh (norm_nonneg _) (by positivity)


/-- Appendix B.1, `eq:continuation-sectors`. Uniform relative negligibility
of the three edges connecting the two endpoint rays. The estimate holds
up to both real rays in the squared first semiaxis. -/
theorem middle_estimate (n : ℕ) {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ q : ℂ, ‖q‖ = 1 → 0 ≤ q.re → 0 ≤ q.im →
      ∀ w : ℂ, ‖w‖ ≤ K →
      let z := (R:ℂ)*q
      let d := (conj q)^2/4
      let f := middle n (g n) z w
      ‖(↑(Real.sqrt (2/Real.pi)):ℂ) * z *
        (line f d (d - I) + line f (d - I) (1 + d - I) + line f (1 + d - I) (1+d))‖ ≤
        ε * (1 + ‖lambda n z‖) := by
  have hc : Continuous (g n) := continuous_iff_continuousAt.mpr fun z =>
    (g_analytic n z).continuousAt
  obtain ⟨C,hg⟩ := (isCompact_closedBall (0:ℂ) (K^2*4)).exists_bound_of_continuousOn
    hc.continuousOn
  have h0 : 0 ≤ C := (norm_nonneg _).trans (hg 0 (mem_closedBall_self
    (mul_nonneg (pow_nonneg hK.le _) (by norm_num))))
  filter_upwards [absorb_exp n hε (K := 3*(2^(n+1)*C)) (by positivity),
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

