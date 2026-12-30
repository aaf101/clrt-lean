module

public import CLRT.AngularMomentPowerDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform estimates for the moving moments in `lem:flat`. -/

@[expose] public section
noncomputable section
open Set Metric
namespace CLRT.Kummer

variable {s : ℂ} {p a b b₀ b₁ U M : ℝ}

private theorem decay_norm (U x : ℝ) :
    ‖Complex.exp (-(U:ℂ)/2*x)‖ = Real.exp (-x*U/2) := by
  rw [Complex.norm_exp]
  congr 1
  rw [show -(U:ℂ)/2*x = ↑(-x*U/2:ℝ) by push_cast; ring, Complex.ofReal_re]

private theorem decay_sub (hU : 0 ≤ U) {x : ℝ} (hx : 0 ≤ x) :
    ‖Complex.exp (-(U:ℂ)/2*x) - 1‖ ≤ U*x := by
  have he : Real.exp (-x*U/2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  rw [show -(U:ℂ)/2*x = ↑(-x*U/2:ℝ) by push_cast; ring, ← Complex.ofReal_exp,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr he)]
  nlinarith [Real.add_one_le_exp (-x*U/2)]

private theorem power_majorant (hb₀ : 0 < b₀) (b₁ : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ Icc b₀ b₁, ∀ y ∈ Icc (-2:ℝ) 1, x^y ≤ M := by
  have hc : ContinuousOn (fun q : ℝ × ℝ => q.1 ^ q.2) (Icc b₀ b₁ ×ˢ Icc (-2:ℝ) 1) :=
    continuousOn_fst.rpow continuousOn_snd
      (fun _ h => Or.inl (hb₀.trans_le h.1.1).ne')
  obtain ⟨K,hK⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  refine ⟨max 1 K,zero_lt_one.trans_le (le_max_left _ _),fun x hx y hy => ?_⟩
  have h : ‖x^y‖ ≤ K := hK (x,y) ⟨hx,hy⟩
  exact (le_trans (le_abs_self _) h).trans (le_max_right _ _)

private theorem bound_zero (hp : 0 < p) (hb : 0 < b) (hU : 0 ≤ U)
    (hs : -1+p ≤ s.re) (hs' : s.re ≤ -p)
    (hM : ∀ y ∈ Icc (-2:ℝ) 1, b^y ≤ M) :
    ‖moment s b U 0‖ ≤ (M/p) * (1+U) := by
  have hn : p ≤ ‖s‖ := by
    have h := Complex.abs_re_le_norm s
    rw [abs_of_neg (show s.re < 0 by linarith)] at h
    linarith
  have hne := norm_pos_iff.mp (hp.trans_le hn)
  have hc : ContinuousOn (fun x : ℝ => Complex.exp (-(U:ℂ)/2*x)) (Icc 0 b) := by fun_prop
  have he : ∀ x ∈ Icc (0:ℝ) b,
      ‖Complex.exp (-(U:ℂ)/2*x) - Complex.exp (-(U:ℂ)/2*↑(0:ℝ))‖ ≤ U*x :=
    fun _ hx => by simpa only [Complex.ofReal_zero,mul_zero,Complex.exp_zero] using decay_sub hU hx.1
  have h := finitePart_bound (by linarith only [hs,hp] : -1 < s.re) hne hb hc he
  simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero,norm_one,mul_one] at h
  simp only [moment,pow_zero,mul_one]
  refine h.trans ?_
  have h₁ := hM (s.re+1) ⟨by linarith,by linarith⟩
  have h₂ := hM s.re ⟨by linarith,by linarith⟩
  have hpos := (Real.rpow_nonneg hb.le _).trans h₂
  calc
    _ ≤ U*M/p + M/p := add_le_add
      (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h₁ hU) hp (by linarith))
      (div_le_div₀ hpos h₂ hp hn)
    _ = _ := by ring

private theorem bound_succ (hp : 0 < p) (hb : 0 < b) (hU : 0 ≤ U)
    (hs : -1+p ≤ s.re) (hs' : s.re ≤ -p)
    (hM : ∀ y ∈ Icc (-2:ℝ) 1, b^y ≤ M) (j : ℕ) :
    ‖moment s b U (j+1)‖ ≤ (M/p) * (1+U) * b^(j+1) := by
  let f := fun x : ℝ => Complex.exp (-(U:ℂ)/2*x) * (x:ℂ)^(j+1)
  have hf : f 0 = 0 := by simp [f]
  have hc : ContinuousOn f (Icc 0 b) := by unfold f; fun_prop
  have he (x : ℝ) (hx : x ∈ Icc 0 b) : ‖f x - f 0‖ ≤ b^j*x := by
    rw [hf,sub_zero]
    unfold f
    rw [norm_mul,decay_norm,norm_pow,Complex.norm_of_nonneg hx.1,pow_succ]
    exact (mul_le_of_le_one_left (by have := hx.1; positivity)
      (Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hx.1 hU]))).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.1 hx.2 _) hx.1)
  have hne : s ≠ 0 := by intro h; rw [h,Complex.zero_re] at hs'; linarith
  have h := finitePart_bound (by linarith only [hs,hp] : -1 < s.re) hne hb hc he
  rw [hf,norm_zero,mul_zero,zero_div,add_zero,Real.rpow_add_one hb.ne'] at h
  have h₁ := hM s.re ⟨by linarith,by linarith⟩
  have hpos := (Real.rpow_nonneg hb.le _).trans h₁
  refine h.trans ?_
  calc
    _ ≤ b^j*(M*b)/p := div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₁ hb.le) (by positivity))
      hp (by linarith)
    _ = (M/p)*1*b^(j+1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hU) (by positivity)) (by positivity)

private theorem bound_segment (hM : 0 < M) (hb₀ : 0 < b₀)
    (ha : b₀ ≤ a) (hab : a ≤ b) (hb : b ≤ b₁) (hU : 0 ≤ U)
    (hs : -1 < s.re) (hs' : s.re < 0)
    (hm : ∀ x ∈ Icc b₀ b₁, ∀ y ∈ Icc (-2:ℝ) 1, x^y ≤ M) (j : ℕ) :
    ‖moment s b U j - moment s a U j‖ ≤ M*b₁ * Real.exp (-a*U/2) * b^j := by
  have ha' := hb₀.trans_le ha
  have hb' := ha'.trans_le hab
  rw [moment_sub hs hs' ha' hab]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := M * Real.exp (-a*U/2) * b^j) ?_).trans ?_
  · rw [uIoc_of_le hab]
    intro x hx
    have hx' := ha'.trans hx.1
    rw [norm_mul,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hx',Complex.sub_re,
      Complex.one_re,decay_norm,norm_pow,Complex.norm_of_nonneg hx'.le]
    have hxM := hm x ⟨ha.trans hx.1.le,hx.2.trans hb⟩ (s.re-1) ⟨by linarith,by linarith⟩
    refine mul_le_mul (mul_le_mul hxM (Real.exp_le_exp.mpr ?_)
      (Real.exp_pos _).le hM.le) (pow_le_pow_left₀ hx'.le hx.2 j)
      (by positivity) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hx.1.le hU]
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    exact (mul_le_mul_of_nonneg_left ((sub_le_self _ ha'.le).trans hb)
      (by positivity : 0 ≤ M * Real.exp (-a*U/2) * b^j)).trans_eq (by ring)

/-- `lem:flat`. On compact ranges of the endpoint and real part of the
exponent, all moments have at most linear growth in U after removal of
the endpoint power. The extra segment has exponential decay. -/
theorem moment_bound (hp : p ∈ Ioo (0:ℝ) (1/2)) (hb₀ : 0 < b₀) (hb₁ : b₀ ≤ b₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, -1+p ≤ s.re → s.re ≤ -p →
      ∀ U : ℝ, 0 ≤ U → ∀ a b : ℝ, b₀ ≤ a → a ≤ b → b ≤ b₁ → ∀ j : ℕ,
        ‖moment s b U j‖ ≤ C*(1+U)*b^j ∧
        ‖moment s b U j - moment s a U j‖ ≤ C*Real.exp (-a*U/2)*b^j := by
  obtain ⟨M,hM,hm⟩ := power_majorant hb₀ b₁
  have h₁ := hp.1
  have h₂ := hb₀.trans_le hb₁
  refine ⟨M/p + M*b₁,by positivity,?_⟩
  intro s hs hs' U hU a b ha hab hb j
  have hb' := (hb₀.trans_le ha).trans_le hab
  have hx := hm b ⟨ha.trans hab,hb⟩
  constructor
  · refine le_trans (b := M/p*(1+U)*b^j) ?_
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (by positivity)) (by positivity)) (by positivity))
    cases j with
    | zero => simpa only [pow_zero,mul_one] using bound_zero h₁ hb' hU hs hs' hx
    | succ j => exact bound_succ h₁ hb' hU hs hs' hx j
  · exact (bound_segment hM hb₀ ha hab hb hU (by linarith : -1 < s.re)
      (by linarith) hm j).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (by positivity)) (Real.exp_pos _).le) (by positivity))

end CLRT.Kummer
