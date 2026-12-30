module

public import CLRT.Interior
public import CLRT.PoleCalibrationTaylor
public import CLRT.PoleCalibration
public import CLRT.PoleTailSum
public import CLRT.SectorContourDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Filter Topology Set Metric MeasureTheory
namespace CLRT.Scale
open Nuisance

variable {n : ℕ} {α ξ τ c M : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}
  {μ : ℕ → FinitePrior Alt} {A : ℕ → ℝ}

private theorem normalized (n : ℕ) (α A τ : ℝ) (μ : FinitePrior Alt)
    (ha : 0 < A) (t : ℝ) :
    ‖poleKernel n τ A μ t (axisCut n α (A^2*t))‖ =
      ‖realValue n α A μ (1-t)‖ * (mass (0 : Fin (n+2)) μ A τ 1)⁻¹ := by
  rw [poleKernel,norm_div,Complex.norm_real,Real.norm_of_nonneg (mass_pos _ _ ha _ _).le,
    div_eq_mul_inv]
  have he : (Complex.sqrt (1-(t:ℂ))*Complex.sqrt ↑(axisCut n α (A^2*t)))^2 =
      (1-(t:ℂ))*↑(axisCut n α (A^2*t)) := by
    rw [mul_pow,Sector.sqrt_sq,Sector.sqrt_sq]
  simp only [realValue,sub_sub_cancel,Complex.ofReal_sub,Complex.ofReal_one]
  rw [Tavg_root _ _ _ _ _ he]

private theorem absorb_mass {δ L : ℝ} (hδ : 0 < δ) (M : ℝ) :
    ∀ᶠ a : ℝ in atTop, Real.exp (-δ*a^2) * (L*a^M) ≤ 1/a^4 := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_exp_mul_div_rpow_atTop (M+4) δ hδ).eventually (eventually_ge_atTop L)] with a ha h
  have hap := zero_lt_one.trans_le ha
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hap _),Real.rpow_add hap,show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast] at h
  rw [neg_mul,Real.exp_neg,le_div_iff₀ (by positivity),mul_assoc,inv_mul_le_iff₀ (Real.exp_pos _),mul_one]
  rw [mul_assoc]
  exact h.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by nlinarith) hδ.le))


/-- The exponential estimate in `eq:tiny-interior` absorbs both the
inverse mass and four powers of A on the segment of Appendix E. -/
theorem Vanishing.segment (hv : Vanishing n hα ξ τ μ A) (hτ : 0 < τ)
    (ht : Tiny n (axisCut n α) μ A) {η : ℝ} (hη : 0 < η) (hη' : 2*η ≤ 1)
    {L : ℝ} (hi : ∀ᶠ j in atTop, (mass (0 : Fin (n+2)) (μ j) (A j) τ 1)⁻¹ ≤ L * (A j)^M) :
    ∀ᶠ j in atTop, ∀ t ∈ Icc η (2*η),
      ‖poleKernel n τ (A j) (μ j) t (axisCut n α ((A j)^2*t))‖ ≤ 1/(A j)^4 := by
  obtain ⟨δ,hδ,hb⟩ := hv.interior hτ ht (show 1-η < 1 by linarith)
  filter_upwards [hi,hb,hv.growth.eventually (absorb_mass (L := L) hδ M)] with j hj ha hm
  rintro t ⟨hl,hu⟩
  rw [normalized _ _ _ _ _ (hv.positive j)]
  exact (mul_le_mul (ha _ ⟨by linarith,by linarith⟩) hj
    (inv_nonneg.mpr (mass_pos _ _ (hv.positive j) _ _).le) (Real.exp_pos _).le).trans hm

private theorem disk_control {B a : ℝ} {ρ : FinitePrior Alt} (hc : 0 < c)
    (hb : ∀ w z : ℂ, ‖w‖ ≤ 1/2 → ‖z‖ ≤ 2*c → ‖poleKernel n τ a ρ w z‖ ≤ B)
    {w : ℂ} (hw : ‖w‖ ≤ 1/2) :
    let f := poleKernel n τ a ρ w
    ‖f c‖ ≤ B ∧ ‖deriv f c‖ ≤ 2*B/(c/2) ∧ ∀ z ∈ closedBall (c:ℂ) (c/2),
      ‖f z - f c - (z-c)*deriv f c‖ ≤ (4*B/(c/2)^2)*‖z-c‖^2 := by
  intro f
  have hr : w.re < 1 := (Complex.re_le_norm _).trans_lt (hw.trans_lt (by norm_num))
  have hp : ‖(c:ℂ)‖ = c := by rw [Complex.norm_real,Real.norm_of_nonneg hc.le]
  refine ⟨hb _ _ hw (by linarith),pole_taylor (half_pos hc) ?_ ?_⟩
  · intro z hz
    have h := (Complex.re_le_norm ((c:ℂ)-z)).trans (mem_closedBall.mp hz |>.trans' (by
      rw [dist_comm,dist_eq_norm]))
    rw [Complex.sub_re,Complex.ofReal_re] at h
    exact (poleKernel_c_diff _ _ _ _ hr (Complex.mem_slitPlane_iff.mpr
      (Or.inl (by linarith)))).differentiableWithinAt
  · intro z hz
    apply hb w z hw
    have h := norm_sub_norm_le z (c:ℂ)
    rw [← dist_eq_norm] at h
    linarith [mem_closedBall.mp hz]


/-- `sec:derivative`. Uniform control on the bidisk implies all of
the segment estimates, with the coefficient (k−1)c and the A⁻⁴ error. -/
theorem Vanishing.pole_bounds (hv : Vanishing n hα ξ τ μ A)
    (hc : 0 < c) (he : (chiSqLaw 1).real (Iic c) = 1-α)
    (hτ : 0 < τ) (hM : 0 < M) (ht : Tiny n (axisCut n α) μ A)
    (hm : ∀ᶠ j in atTop, Best (0 : Fin (n+2)) (μ j) (A j) τ M 0)
    {B : ℝ} (hB : 0 < B) (hb : ∀ᶠ j in atTop, ∀ w z : ℂ, ‖w‖ ≤ 1/2 → ‖z‖ ≤ 2*c →
      ‖poleKernel n τ (A j) (μ j) w z‖ ≤ B) :
    ∃ η K, PoleBounds n α c τ μ A η K := by
  let η : ℝ := 1/400
  have hη : 0 < η := by unfold η; norm_num
  obtain ⟨L,hL,hc'⟩ := pole_calibration n hα hc he hη
  let D := 4*B/(c/2)^2
  let C := |(((n+2:ℕ):ℝ) - 1)*c|
  let K := max (max (max C B) (2*B/(c/2))) (max (max 1 L) (D*L^2))
  have hk : C ≤ K ∧ B ≤ K ∧ 2*B/(c/2) ≤ K ∧ 1 ≤ K ∧ L ≤ K ∧ D*L^2 ≤ K := by
    unfold K
    exact ⟨by order,by order,by order,by order,by order,by order⟩
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hk
  refine ⟨η,K,hη,by unfold η; norm_num,h₁,?_,?_⟩
  · filter_upwards [hb] with j hj
    intro w hw
    have h := disk_control hc hj ((mem_closedBall_zero_iff.mp hw).trans
      (by unfold η; norm_num : 200*η ≤ 1/2))
    exact ⟨h.1.trans h₂,h.2.1.trans h₃⟩
  · have hi := pole_inverse_mass (0 : Fin (n+2)) hτ hM hv.growth
      (Eventually.of_forall hv.scale) hm
    have hs := hv.segment hτ ht hη (by unfold η; norm_num) hi
    have hx := tendsto_const_nhds (x := L) |>.div_atTop
      ((tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).comp hv.growth)
    filter_upwards [hb,hv.growth.eventually hc',hs,
      hx.eventually (gt_mem_nhds (half_pos hc))] with j hj ha hs' hx'
    intro t ht'
    let u := (axisCut n α (A j^2*t) : ℂ)
    have hw : ‖(t:ℂ)‖ ≤ 1/2 := by
      rw [Complex.norm_real,Real.norm_of_nonneg (hη.le.trans ht'.1)]
      exact ht'.2.trans (by unfold η; norm_num)
    obtain ⟨hu,hr⟩ := ha _ ht'
    refine ⟨(hs' _ ht').trans (div_le_div_of_nonneg_right h₄ (by positivity)),
      hr.trans (div_le_div_of_nonneg_right h₅ (by positivity)),?_⟩
    have hm' : u ∈ closedBall (c:ℂ) (c/2) := by
      rw [mem_closedBall,dist_eq_norm]
      exact hu.trans hx'.le
    apply ((disk_control hc hj hw).2.2 u hm').trans
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu 2)
      (by positivity : 0 ≤ D)).trans ?_
    rw [div_pow,← pow_mul,show (2:ℕ)*2=4 by rfl,← mul_div_assoc]
    exact div_le_div_of_nonneg_right h₆ (by positivity)

/-- All bounds on the actual finite-prior kernel in `sec:derivative`. -/
theorem Vanishing.pole_estimates (hv : Vanishing n hα ξ τ μ A)
    (hc : 0 < c) (he : (chiSqLaw 1).real (Iic c) = 1-α)
    (hτ : 0 < τ) (hM : 0 < M) (ht : Tiny n (axisCut n α) μ A)
    (hm : ∀ᶠ j in atTop, Best (0 : Fin (n+2)) (μ j) (A j) τ M 0) :
    ∃ η K, PoleBounds n α c τ μ A η K := by
  obtain ⟨B,hB,hb⟩ := poleKernel_bound n hτ hM hv.growth
    (Eventually.of_forall hv.scale) hm (2*c)
  exact hv.pole_bounds hc he hτ hM ht hm hB hb

end CLRT.Scale
