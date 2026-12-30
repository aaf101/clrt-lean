module

public import CLRT.VolterraKernelSeries
public import CLRT.KummerGrowthUniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Application of the convolution bounds to the moving critical value in `lem:flat`. -/

@[expose] public section
noncomputable section
open Metric Set
namespace CLRT.Volterra
open Kummer

/-- `lem:flat`. The jth normalized Taylor coefficient in the critical value. -/
def taylorM (s l c : ℂ) (m j : ℕ) :=
  iteratedDeriv j (fun z => M (s+m) (l*z/2)) c / (j.factorial:ℂ)

/-- `lem:flat`. The kernel K⁰_m(l,r) formed with the analytic calibration density F. -/
def kernel_M (F : ℂ → ℂ) (s l c : ℂ) (m : ℕ) := kernel F (taylorM s l c m)

/-- `eq:volterra`. At the origin only the first Taylor coefficient contributes. -/
theorem kernel_M_zero (F : ℂ → ℂ) (s l c : ℂ) (m : ℕ) :
    kernel_M F s l c m 0 = deriv (fun z => M (s+m) (l*z/2)) c * F 0 := by
  rw [kernel_M,kernel_zero,taylorM,iteratedDeriv_one]
  simp

variable {F : ℂ → ℂ} {R C S : ℝ} {s l c : ℂ}

private theorem taylor_bounded (S : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ s l c : ℂ, ‖s‖ ≤ S → ‖l‖ ≤ S → ‖c‖ ≤ S →
      ∀ j, ‖taylorM s l c 0 j‖ ≤ K * 1^j * 1 := by
  have hc := (isCompact_closedBall (0:ℂ) S).prod
    (isCompact_closedBall (0:ℂ) ((S+1)^2))
  obtain ⟨K,hK⟩ := hc.exists_bound_of_continuousOn continuous_M.continuousOn
  refine ⟨max 1 K,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro s l c hs hl hc j
  have ha : AnalyticOnNhd ℂ (fun z => M (s+((0:ℕ):ℂ)) (l*z/2)) (closedBall c 1) :=
    fun _ _ => analytic_M analyticAt_const
      ((analyticAt_const.mul analyticAt_id).div analyticAt_const two_ne_zero)
  have hu (z) (hz : z ∈ closedBall c 1) : ‖M (s+((0:ℕ):ℂ)) (l*z/2)‖ ≤ K := by
    rw [Nat.cast_zero,add_zero]
    rw [mem_closedBall,dist_eq_norm] at hz
    apply hK (s,l*z/2)
    simp only [mem_prod,mem_closedBall,dist_zero_right]
    exact ⟨hs,argument_norm ((norm_nonneg _).trans hs) hl
      (by linarith only [norm_sub_norm_le z c,hz,hc])⟩
  have hb := Singularity.coeff_bound zero_lt_one ha hu j
  rw [one_pow,div_one] at hb
  rw [one_pow,mul_one,mul_one]
  exact hb.trans (le_max_right _ _)

private theorem taylor_fixed (s l c : ℂ) (m : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ j, ‖taylorM s l c m j‖ ≤ K * 1^j * 1 := by
  obtain ⟨K,hK,hb⟩ := taylor_bounded (max ‖s+(m:ℂ)‖ (max ‖l‖ ‖c‖))
  refine ⟨K,hK,?_⟩
  simpa [taylorM] using hb (s+m) l c (le_max_left _ _)
    ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _))

/-- `lem:flat`. Absolute convergence at every index, including the zeroth. -/
theorem kernel_M_summable (hC : 0 ≤ C) (hF : ∀ w ∈ ball (0:ℂ) R, ‖F w‖ ≤ C)
    (s l c : ℂ) (m : ℕ) {z : ℂ} (hz : z ∈ ball (0:ℂ) R) :
    Summable (fun j => taylorM s l c m (j+1) * conv F (j+1) z) := by
  obtain ⟨_,hK,hb⟩ := taylor_fixed s l c m
  exact kernel_summable hC hK.le zero_le_one zero_le_one hF hb hz

/-- `lem:flat`. The kernel has a holomorphic extension in r on the entire disk
of bounded analyticity of the original calibration density. -/
theorem kernel_M_analytic (hC : 0 ≤ C) (hf : AnalyticOnNhd ℂ F (ball (0:ℂ) R))
    (hF : ∀ w ∈ ball (0:ℂ) R, ‖F w‖ ≤ C)
    (s l c : ℂ) (m : ℕ) :
    AnalyticOnNhd ℂ (kernel_M F s l c m) (ball (0:ℂ) R) := by
  obtain ⟨_,hK,hb⟩ := taylor_fixed s l c m
  exact kernel_analytic hC hK.le zero_le_one zero_le_one hf hF hb

private theorem initial_bound (hC : 0 ≤ C) (hF : ∀ w ∈ ball (0:ℂ) R, ‖F w‖ ≤ C)
    (S : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (s l c : ℂ), ‖s‖ ≤ S → ‖l‖ ≤ S → ‖c‖ ≤ S →
      ∀ z ∈ ball (0:ℂ) R, ‖kernel_M F s l c 0 z‖ ≤ L := by
  obtain ⟨K,hK,hb⟩ := taylor_bounded S
  refine ⟨K*C*Real.exp (C*R),by positivity,?_⟩
  intro s l c hs hl hc z hz
  have h := kernel_bound hC hK.le zero_le_one zero_le_one hF (hb s l c hs hl hc) hz
  simp only [mul_one,one_mul] at h
  rw [mem_ball,dist_zero_right] at hz
  exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hz.le hC)) (by positivity))

/-- `lem:flat`. The growth bound remains valid with the Kummer factor itself
on the right, as required for cancellation in `eq:volterra`. -/
theorem kernel_M_estimate (hC : 0 ≤ C) (hF : ∀ w ∈ ball (0:ℂ) R, ‖F w‖ ≤ C)
    {D B : ℝ} (hD : 1 ≤ D) (hB : D*D*C ≤ B) {m : ℕ}
    (ha : ∀ j, ‖taylorM s l c m j‖ ≤ D * (D*Real.sqrt m)^j * ‖M (s+m) (l*c/2)‖)
    {z : ℂ} (hz : z ∈ ball (0:ℂ) R) :
    ‖kernel_M F s l c m z‖ ≤ B * Real.sqrt m * Real.exp (B * Real.sqrt m * ‖z‖) *
      ‖M (s+m) (l*c/2)‖ := by
  have hd := zero_le_one.trans hD
  have h₀ : 0 ≤ B := (by positivity : 0 ≤ D*D*C).trans hB
  have h₁ : D*C ≤ B := (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right hd hD) hC).trans hB
  have h := kernel_bound hC hd (by positivity) (norm_nonneg _) hF ha hz
  rw [mul_right_comm _ ‖M (s+m) (l*c/2)‖,
    show D*(D*Real.sqrt m)*C = D*D*C*Real.sqrt m by ring,
    show D*Real.sqrt m*C = D*C*Real.sqrt m by ring] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact mul_le_mul (mul_le_mul_of_nonneg_right hB (Real.sqrt_nonneg _))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₁ (Real.sqrt_nonneg _)) (norm_nonneg _)))
    (Real.exp_pos _).le (by positivity)

/-- `lem:flat`. A common complex neighborhood and a single constant control
K⁰₀ and every K⁰_m, m ≥ 1, on the analytic portion of the convolution. -/
theorem kernel_M_uniform (hC : 0 ≤ C) (hF : ∀ w ∈ ball (0:ℂ) R, ‖F w‖ ≤ C)
    (S : ℝ) (hS : 0 ≤ S) {a : ℝ} (ha : 0 < a) :
    ∃ U : Set (ℂ × ℂ × ℂ), IsOpen U ∧
      (∀ s l c : ℝ, -1 ≤ s → 0 ≤ l → 0 ≤ c → |s| < S → l < S → c < S →
        a < l*c/2 → ((s:ℂ),(l:ℂ),(c:ℂ)) ∈ U) ∧
      ∃ B : ℝ, 0 < B ∧ ∀ s l c : ℂ, (s,l,c) ∈ U → ∀ z ∈ ball (0:ℂ) R,
        ‖kernel_M F s l c 0 z‖ ≤ B ∧
        ∀ m : ℕ, 1 ≤ m → ‖kernel_M F s l c m z‖ ≤
          B * Real.sqrt m * Real.exp (B * Real.sqrt m * ‖z‖) * ‖M (s+m) (l*c/2)‖ := by
  obtain ⟨U,hu,hreal,D,hD,hk⟩ := growth_uniform S hS ha
  obtain ⟨L,_,hinit⟩ := initial_bound hC hF S
  let B := max 1 (max L (D*D*C))
  have hB₁ : L ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hB₂ : D*D*C ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨U ∩ growthDomain S a 1,hu.inter (growthDomain_open _ _ _),?_,B,
    zero_lt_one.trans_le (le_max_left _ _),?_⟩
  · intro s l c hs hl hc h₁ h₂ h₃ h₄
    exact ⟨hreal s l c hs hl hc h₁ h₂ h₃ h₄,growthDomain_real _ hs hl hc h₁ h₂ h₃ h₄⟩
  · intro s l c h z hz
    obtain ⟨hs,hl,hc,_⟩ := h.2
    refine ⟨(hinit s l c hs.le hl.le hc.le z hz).trans hB₁,?_⟩
    intro m hm
    exact kernel_M_estimate hC hF hD hB₂ (hk s l c h.1 m hm).2.2 hz

/-- `lem:flat`. Normalization of the initial Volterra equation at η = 0.
Here ω = λν/2 and D(0) = c/2 times the argument derivative. -/
theorem kernel_M_normalization (s l c ν : ℂ) (h₀ : F 0 = ν*c/2) :
    kernel_M F s l c 0 0 = (l*ν/2) * (c/2 * deriv (M s) (l*c/2)) := by
  have hd : HasDerivAt (fun z => M s (l*z/2)) (deriv (M s) (l*c/2) * (l/2)) c := by
    have hx := ((hasDerivAt_id' c).const_mul l).div_const 2
    rw [mul_one] at hx
    exact ((entire_x s) _).hasDerivAt.comp c hx
  rw [kernel_M_zero,Nat.cast_zero,add_zero,hd.deriv,h₀]
  ring

/-- `lem:flat`. On the real axis the segment formula is ordinary convolution
over the interval from zero to the argument. -/
theorem conv_real (F : ℂ → ℂ) (j : ℕ) (r : ℝ) :
    conv F (j+2) r =
      ∫ t in (0:ℝ)..r, F (↑(r-t)) * conv F (j+1) t := by
  by_cases hr : r = 0
  · simp [hr,conv_zero]
  let g := fun t : ℝ => F (↑(r-t)) * conv F (j+1) t
  have he := intervalIntegral.integral_comp_mul_right (a := 0) (b := 1) g hr
  rw [zero_mul,one_mul] at he
  have hs (t : ℝ) : F ((1-t:ℝ)*(r:ℂ)) * conv F (j+1) ((t:ℂ)*r) = g (t*r) := by
    unfold g
    rw [show r - t*r = (1-t)*r by ring,Complex.ofReal_mul,Complex.ofReal_mul]
  rw [conv_succ,← intervalIntegral.integral_of_le zero_le_one]
  simp_rw [hs]
  rw [he,← Complex.real_smul,smul_inv_smul₀ hr]

/-- `lem:flat`. Truncating the original kernel beyond d₀ leaves the
convolution unchanged throughout the closed interval, including d₀. -/
theorem conv_congr_Icc {G : ℂ → ℂ} {d₀ : ℝ}
    (he : ∀ r ∈ Icc (0:ℝ) d₀, F r = G r)
    (j : ℕ) {r : ℝ} (hr : r ∈ Icc (0:ℝ) d₀) :
    conv F (j+1) r = conv G (j+1) r := by
  induction j generalizing r with
  | zero => rw [conv_one,conv_one,he _ hr]
  | succ j ih =>
    rw [conv_real,conv_real]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hr.1] at ht
    dsimp only
    rw [he _ ⟨sub_nonneg.mpr ht.2,(sub_le_self _ ht.1).trans hr.2⟩,
      ih ⟨ht.1,ht.2.trans hr.2⟩]

/-- `lem:flat`. The truncated and analytic versions of the series therefore
agree wherever the calibration density itself is unchanged on [0,r]. -/
theorem kernel_M_congr_Icc {G : ℂ → ℂ} {d₀ : ℝ}
    (he : ∀ r ∈ Icc (0:ℝ) d₀, F r = G r)
    (s l c : ℂ) (m : ℕ) {r : ℝ} (hr : r ∈ Icc (0:ℝ) d₀) :
    kernel_M F s l c m r = kernel_M G s l c m r := by
  unfold kernel_M kernel
  exact tsum_congr fun j => by rw [conv_congr_Icc he j hr]

end CLRT.Volterra
