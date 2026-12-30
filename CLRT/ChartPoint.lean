module

public import CLRT.ChartLow
public import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Directional recovery by Fourier inversion in `eq:complex`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Metric
namespace CLRT.Chart
open DirectionUpper Rates Upper FirstOrder
variable {k n : ℕ}

variable {α B a : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}
variable {m : ℝ → ℝ}

theorem center (B : ℝ) {v : Fin (n+1) → ℝ} (hv : colSq v = 1) :
    ∃ H : Vec (n+1) ≃ₗᵢ[ℝ] Vec (n+1), realChart H B 0 = v := by
  let u := reCol (spin n fun i => (((0 : Fin n → ℝ) i:ℂ) / B))
  have hu : colSq u = 1 := by
    have hh := realChart_unit (LinearIsometryEquiv.refl ℝ (Vec (n+1))) B 0
    rw [realChart,scaled,point,lift_re,rot_sq] at hh
    exact hh
  obtain ⟨H,hH⟩ := rotate_exists u v (hu.trans hv.symm)
  exact ⟨H,by rw [realChart,scaled,point,lift_re]; exact hH⟩

private theorem recover {X : Coordinates} {ψ : Test (Columns (n+2))}
    (h : feasible X n hα ψ) {v : Fin (n+2) → ℝ} {H : Vec (n+2) ≃ₗᵢ[ℝ] Vec (n+2)}
    (hv : colSq v = 1) (he : realChart H B 0 = v) (a : ℝ) :
    Rates.gain (columnsLaw (a • v) (B • v)) ψ (clrtLevel n hα).1 ≤
      2 * ‖Chart.gain H ψ (clrtLevel n hα).1 a B 0‖ := by
  have hh := gain_real H ψ (clrtLevel n hα).1 a B 0
  rw [he,show (fun i => (((0:Fin (n+1) → ℝ) i):ℂ)) = 0 by ext; simp] at hh
  rw [hh,Complex.norm_real,Real.norm_of_nonneg (paired_nonneg h a B v hv).1,pairGain]
  linarith only [feasible_nonneg h (-a) B v hv]

private theorem absorb {v u x h p A J : ℝ} (hB : 0 < B)
    (hv : 0 ≤ v) (hu : 0 ≤ u) (hA : 0 < A) (hJ : 0 < J) (hh : 0 ≤ h) (hp : 0 ≤ p)
    (hx : 0 ≤ x) (hm : x ≤ J * m B) :
    2 * (h * v * x + (A/B^2 * u * p)) ≤
      (2 * (v*J + A*u + 1)) * (h*m B + p/B^2) := by
  have hm' := nonneg_of_mul_nonneg_right (hx.trans hm) hJ
  rw [show 2 * (h * v * x + A/B^2 * u * p) =
    2*(h*v*x + A*u * (p/B^2)) by ring]
  rw [mul_assoc 2 (v*J + _ + _)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [mul_add]
  apply add_le_add
  · have hw := mul_le_mul_of_nonneg_left hm (mul_nonneg hh hv)
    exact hw.trans ((show h*v*(J*m B) = (v*J)*(h*m B) by ring).trans_le
      (mul_le_mul_of_nonneg_right (by nlinarith : v*J ≤ v*J + A*u + 1) (by positivity)))
  · exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)


/-- The pointwise Fourier-inversion estimate of `sec:fisher`. Real window mass
at most K m(B) suffices, uniformly over the test and the direction. -/
theorem WindowControl.fourier (h : WindowControl n hα m) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ᶠ B : ℝ in atTop, ∀ X ψ, feasible X n hα ψ →
      ∀ a : ℝ, a^2 ≤ B^2 → ∀ u : Fin (n+2) → ℝ, colSq u = 1 →
      ∀ H ∈ Icc (1:ℝ) B,
      Rates.gain (columnsLaw (a • u) (B • u)) ψ (clrtLevel n hα).1 ≤
        K * (H^(n+1) * m B + Real.exp (-c*H^2)/B^2) := by
  obtain ⟨J,hJ,hj⟩ := h
  obtain ⟨A,C,d,hA,hC,hd,ht⟩ := gain_tube n hα
  let c := rate C d/2
  let V := volume.real (ball (0:Vec (n+1)) 1)
  let E := ∫ x : Vec (n+1), exponential c x
  have hV : 0 ≤ V := measureReal_nonneg
  have hE : 0 ≤ E := integral_nonneg (fun _ => add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  have hM := mass_nonneg (n+1)
  refine ⟨2*(V*J+A*(mass (n+1)*E)+1),c,by positivity,half_pos (rate_pos hC hd),?_⟩
  filter_upwards [hj,eventually_ge_atTop (4:ℝ)] with B hj' hB X ψ hψ a ha u hu H hH
  obtain ⟨P,hP⟩ := center B hu
  have hb : 0 < B := by linarith
  have hh := (ht _ _ hψ a B hB ha P).inversion (Nat.succ_pos _)
    (by positivity) hC hd hH.1 hH.2
  have hi := hj' _ _ hψ a ha P
  have hp := zero_le_one.trans hH.1
  refine (recover hψ hu hP a).trans ((mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ)≤2)).trans ?_)
  refine le_trans ?_ (absorb hb hV (mul_nonneg hM hE) hA hJ (pow_nonneg hp _)
    (Real.exp_pos _).le (integral_nonneg (fun _ => norm_nonneg _)) hi)
  unfold E V c
  exact le_of_eq (by ring)


private theorem cutoff {c q : ℝ} (hc : 0 < c) (hB : 1/c ≤ B) (hl : c ≤ q)
    (hq : q ≤ B) : Real.sqrt (q/c) ∈ Icc (1:ℝ) B ∧
      Real.exp (-c*Real.sqrt (q/c)^2) = Real.exp (-q) := by
  have hp := hc.trans_le hl
  refine ⟨⟨Real.one_le_sqrt.mpr ((one_le_div hc).mpr hl),
    Real.sqrt_le_iff.mpr ⟨hp.le.trans hq,?_⟩⟩,?_⟩
  · rw [div_eq_mul_one_div,sq]
    exact mul_le_mul hq hB (by positivity) (hp.le.trans hq)
  · rw [Real.sq_sqrt (by positivity),neg_mul,mul_div_cancel₀ _ hc.ne']

/-- `sec:fisher`, k=2. The full circle chart with H of order √log B
gives the stated pointwise gain bound throughout the cone. -/
theorem point_two (hα : α ∈ Ioo (0:ℝ) 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℝ in atTop, ∀ X ψ, feasible X 0 hα ψ →
      ∀ a : ℝ, a^2 ≤ B^2 → ∀ u : Fin 2 → ℝ, colSq u = 1 →
      Rates.gain (columnsLaw (a • u) (B • u)) ψ (clrtLevel 0 hα).1 ≤
        K * Real.sqrt (Real.log B) / B^3 := by
  obtain ⟨K,c,hK,hc,h⟩ := (one_window hα).fourier
  refine ⟨K*(1/Real.sqrt c+1),by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (1/c),Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop c),Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))]
    with B h' hb hl hl' X ψ hf a ha u hu
  have hp := (by positivity : 0 < 1/c).trans_le hb
  have hL := zero_le_one.trans hl'
  obtain ⟨hm,he⟩ := cutoff hc hb hl (Real.log_le_self hp.le)
  refine (h' _ _ hf a ha u hu _ hm).trans ?_
  rw [he,Real.exp_neg,Real.exp_log hp,pow_one,Real.sqrt_div hL]
  have hs := Real.one_le_sqrt.mpr hl'
  field_simp
  nlinarith [Real.sqrt_pos.mpr hc]

/-- `sec:fisher`, k=3. The two coordinate rotations and H of order
√log log B give the logarithmic pointwise bound throughout the cone. -/
theorem point_three (hα : α ∈ Ioo (0:ℝ) 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℝ in atTop, ∀ X ψ, feasible X 1 hα ψ →
      ∀ a : ℝ, a^2 ≤ B^2 → ∀ u : Fin 3 → ℝ, colSq u = 1 →
      Rates.gain (columnsLaw (a • u) (B • u)) ψ (clrtLevel 1 hα).1 ≤
        K * Real.log (Real.log B) / (B^2*Real.log B) := by
  obtain ⟨K,c,hK,hc,h⟩ := (two_window hα).fourier
  have ht := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  refine ⟨K*(1/c+1),by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (1/c),Real.tendsto_log_atTop.eventually
    (eventually_gt_atTop (0:ℝ)),ht.eventually (eventually_ge_atTop c),
    ht.eventually (eventually_ge_atTop (1:ℝ))]
    with B h' hb hl hl' hl'' X ψ hf a ha u hu
  have hp := (by positivity : 0 < 1/c).trans_le hb
  change c ≤ Real.log (Real.log B) at hl'
  have hL := hc.trans_le hl'
  change 1 ≤ Real.log (Real.log B) at hl''
  obtain ⟨hm,he⟩ := cutoff hc hb hl' ((Real.log_le_self hl.le).trans (Real.log_le_self hp.le))
  refine (h' _ _ hf a ha u hu _ hm).trans ?_
  rw [he,Real.exp_neg,Real.exp_log hl,Real.sq_sqrt (div_nonneg hL.le hc.le)]
  field_simp
  nlinarith

end CLRT.Chart
