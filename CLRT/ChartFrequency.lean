module

public import CLRT.ChartFourier
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The Fourier cutoff following `eq:complex`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Metric
namespace CLRT.Chart
open DirectionUpper Rates Upper FirstOrder
variable {k n : ℕ}

open scoped FourierTransform RealInnerProductSpace
variable {g : (Fin n → ℂ) → ℂ} {A C d B H : ℝ}

private theorem scalar_frequency {c h r : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hb : 0 < B) (hr : 0 ≤ r) (h₁ : 2*c ≤ d) (h₂ : (1+C)*c ≤ Real.pi)
    (hh : h = if r ≤ B then c else c*B/r) :
    0 ≤ h ∧ 2*(h*r) ≤ d*B ∧
    (C+1)*(h*r)^2 - 2*Real.pi*(h*r^2) ≤ -(Real.pi*c) * min (r^2) (B*r) := by
  have ha : 0 ≤ h ∧ h ≤ c ∧ h*r = c * min r B := by
    subst h
    by_cases hm : r ≤ B
    · simp [hm,hc.le]
    · have ht := lt_of_not_ge hm
      have hp := hb.trans ht
      rw [ite_eq_right hm,min_eq_right ht.le]
      exact ⟨by positivity,(div_le_iff₀ hp).mpr (by gcongr),div_mul_cancel₀ _ hp.ne'⟩
  obtain ⟨hh₀,hh₁,hh₂⟩ := ha
  refine ⟨hh₀,?_,?_⟩
  · rw [hh₂,← mul_assoc]
    exact mul_le_mul h₁ (min_le_right _ _) (le_min hr hb.le)
      ((by positivity : 0 ≤ 2*c).trans h₁)
  · have he : c * min (r^2) (B*r) = h*r^2 := by
      rw [sq r,← (show min r B * r = min (r*r) (B*r) from
        (monotone_mul_right_of_nonneg hr).map_min),← mul_assoc,← hh₂,mul_assoc]
    have hd := (mul_le_mul_of_nonneg_left hh₁ (by positivity : 0 ≤ 1+C)).trans h₂
    linarith only [mul_le_mul_of_nonneg_right hd (mul_nonneg hh₀ (sq_nonneg r)),
      congrArg (fun x => Real.pi * x) he]


def rate (C d : ℝ) := Real.pi * min (d/2) (Real.pi/(1+C))
def mass (n : ℕ) := ∫ x : Vec n, Real.exp (-‖x‖^2)

theorem rate_pos (hC : 0 < C) (hd : 0 < d) : 0 < rate C d := by
  unfold rate
  positivity

theorem mass_nonneg (n : ℕ) : 0 ≤ mass n := integral_nonneg (fun _ => (Real.exp_pos _).le)

/-- The Fourier estimate following `eq:complex`, in every dimension.
The min accounts for the restriction on the width of the tube. -/
theorem Tube.frequency (h : Tube g A C d B) (hA : 0 ≤ A) (hC : 0 < C)
    (hd : 0 < d) (hB : 0 < B) (w : Vec n) :
    ‖𝓕 (window g) w‖ ≤ A * mass n *
      Real.exp (-(rate C d) * min (‖w‖^2) (B*‖w‖)) := by
  let c := min (d/2) (Real.pi/(1+C))
  let a := if ‖w‖ ≤ B then c else c*B/‖w‖
  have hc : 0 < c := by unfold c; positivity
  have h₁ : 2*c ≤ d := by linarith [(show c ≤ d/2 from min_le_left _ _)]
  have h₂ : (1+C)*c ≤ Real.pi := (le_div_iff₀' (by positivity : 0 < 1+C)).mp (min_le_right _ _)
  obtain ⟨ha,ht,he⟩ := scalar_frequency (h:=a) hc hC hB (norm_nonneg w) h₁ h₂ rfl
  have hu : 2 * ‖a • w‖ ≤ d * B := by rwa [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha]
  refine (h.shift_bound hA hd hB hu w).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,real_inner_smul_left,real_inner_self_eq_norm_sq,
    mul_right_comm]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (mul_nonneg hA (mass_nonneg _))

def exponential (c : ℝ) (x : Vec n) :=
  Real.exp (-c * ‖x‖^2) + Real.exp (-c * ‖x‖)

theorem exponential_int (n : ℕ) (hn : 0 < n) {c : ℝ} (hc : 0 < c) :
    Integrable (exponential (n:=n) c) := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  apply (gauss_integrable n hc).add
  rw [integrable_fun_norm_addHaar volume (f:=fun x => Real.exp (-c*x))]
  let m := Module.finrank ℝ (Vec n) - 1
  have hp : (-1:ℝ) < (m:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) m]
  simpa only [Real.rpow_natCast,Real.rpow_one,smul_eq_mul,m] using
    integrableOn_rpow_mul_exp_neg_mul_rpow hp zero_lt_one hc

private theorem decays {c : ℝ} (hc : 0 < c) (hB : 1 ≤ B) (hh : 1 ≤ H) (hb : H ≤ B)
    (x : Vec n) (hx : H ≤ ‖x‖) :
    Real.exp (-c*min (‖x‖^2) (B*‖x‖)) ≤ Real.exp (-(c/2)*H^2) * exponential (c/2) x := by
  have hm : H^2 ≤ min (‖x‖^2) (B*‖x‖) := by
    rw [sq H,sq ‖x‖]
    exact le_min (by gcongr) (by gcongr)
  have ht : ‖x‖ ≤ min (‖x‖^2) (B*‖x‖) := by
    apply le_min
    · nlinarith
    · exact le_mul_of_one_le_left (norm_nonneg _) hB
  unfold exponential
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.exp_pos _).le)
    (Real.exp_pos _).le)
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hm hc.le,mul_le_mul_of_nonneg_left ht hc.le]


private theorem Tube.majorant (h : Tube g A C d B) (hA : 0 ≤ A) (hC : 0 < C)
    (hd : 0 < d) (hh : 1 ≤ H) (hb : H ≤ B) (x : Vec n) :
    ‖𝓕 (window g) x‖ ≤
      (ball (0:Vec n) H).indicator (fun _ => ∫ t, ‖window g t‖) x +
      (A * mass n * Real.exp (-(rate C d/2)*H^2)) * exponential (rate C d/2) x := by
  by_cases hx : x ∈ ball (0:Vec n) H
  · rw [indicator_of_mem hx]
    exact (Real.norm_fourier_le_integral_norm _ _).trans (le_add_of_nonneg_right
      (by have := mass_nonneg n; unfold exponential; positivity))
  · rw [indicator_of_notMem hx, zero_add,mul_assoc (A * mass n)]
    have ht : H ≤ ‖x‖ := by simpa using hx
    exact (h.frequency hA hC hd (zero_lt_one.trans_le (hh.trans hb)) x).trans
      (mul_le_mul_of_nonneg_left (decays (rate_pos hC hd) (hh.trans hb) hh hb x ht)
        (mul_nonneg hA (mass_nonneg _)))

private theorem ball_value (n : ℕ) (hn : 0 < n) (hh : 1 ≤ H) :
    volume.real (ball (0:Vec n) H) = H^n * volume.real (ball (0:Vec n) 1) := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have h : 0 ≤ H := zero_le_one.trans hh
  simp [measureReal_def,Measure.addHaar_ball volume (0:Vec n) h,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg h _),Vec]


/-- `sec:fisher`, after `eq:complex`. Fourier inversion at zero, with a frequency ball
of radius H. The first term uses the Gaussian-weighted L¹ norm on the real chart.
The second is independent of that norm and exponentially small in H². -/
theorem Tube.inversion (h : Tube g A C d B) (hn : 0 < n) (hA : 0 ≤ A) (hC : 0 < C)
    (hd : 0 < d) (hh : 1 ≤ H) (hb : H ≤ B) :
    ‖g 0‖ ≤ H^n * volume.real (ball (0:Vec n) 1) * (∫ t, ‖window g t‖) +
      (A * mass n * Real.exp (-(rate C d/2)*H^2)) * ∫ t : Vec n, exponential (rate C d/2) t := by
  let r := rate C d/2
  let K := A * mass n * Real.exp (-r*H^2)
  let m := ∫ t, ‖window g t‖
  have hu : Integrable ((ball (0:Vec n) H).indicator (fun _ => m)) :=
    (integrableOn_const (s:=ball (0:Vec n) H) (measure_ball_lt_top.ne)).integrable_indicator
      measurableSet_ball
  have hv := (exponential_int n hn (show 0 < r from half_pos (rate_pos hC hd))).const_mul K
  have hm := h.majorant hA hC hd hh hb
  have hf : Continuous (𝓕 (window g)) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ h.window_int
  have hw : Integrable (𝓕 (window g)) :=
    (hu.add hv).mono' hf.aestronglyMeasurable (ae_of_all _ hm)
  have he := h.window_int.fourierInv_fourier_eq hw (h.window_cont.continuousAt (x:=0))
  rw [Real.fourierInv_eq_fourier_neg, neg_zero] at he
  have hzero : window g 0 = g 0 := by simp [window]; rfl
  rw [← hzero,← he]
  refine (Real.norm_fourier_le_integral_norm _ _).trans
    ((integral_mono hw.norm (hu.add hv) hm).trans_eq ?_)
  rw [integral_add' hu hv, integral_indicator measurableSet_ball, setIntegral_const,smul_eq_mul,
    ball_value n hn hh, integral_const_mul]

end CLRT.Chart
