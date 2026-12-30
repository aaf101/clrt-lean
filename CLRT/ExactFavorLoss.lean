module

public import CLRT.SlopeReserveWindowRule
import all CLRT.ReserveTail
public import CLRT.CriticalZeroDefs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Conditional loss on the moving window in `sec:angular`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff
namespace CLRT.ExactFavor
open Real

open SlopeWindow Conditional
variable {x y d a b c C B r t z α H L E δ η ℓ l M R Q : ℝ} {n k : ℕ} {u : Fin (n+2) → ℝ}

private theorem cosh_estimate (ha : 0 ≤ a) (hx : |x| ≤ B) :
    cosh (a*x) ≤ 1 + B^2*a^2*exp (B*a) := by
  have hp := (abs_nonneg x).trans hx
  have hu : |a*x| ≤ B*a := by rw [abs_mul,abs_of_nonneg ha,mul_comm B];gcongr
  have hu' : cosh (a*x) ≤ exp (B*a) := by
    rw [cosh_eq]
    linarith only [exp_le_exp.mpr (abs_le.mp hu).2,exp_le_exp.mpr
      (show -(a*x) ≤ B*a by linarith only [(abs_le.mp hu).1])]
  have hs := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs,mul_pow B] at hs
  exact sub_le_iff_le_add'.mp ((ABC.cosh_upper_sq _).trans
    (mul_le_mul (by linarith [sq_nonneg (a*x)]) hu' (cosh_pos _).le (by positivity)))


private theorem K_small (n : ℕ) (ha : 0 ≤ a) (r : ℝ) (hd : 0 ≤ d)
    (hb : √y + √d ≤ B) :
    let f := sphereF (0:Fin (n+2)) (r^2)
    Reserve.K n a r y d ∈ Icc f (f * (1+B^2*a^2*exp (B*a))) := by
  intro f
  refine ⟨(Reserve.K_sandwich n ha r hd hb).1,?_⟩
  have ht : Integrable (fun v => exp (r*v 0)) (directions (n+2)) := by
    simpa using Reserve.two_axes_int n r 0
  have he : f = ∫ v, exp (r*v 0) ∂directions (n+2) := by
    simpa [f] using (Reserve.two_axes n r 0).symm
  obtain ⟨hi,hi'⟩ := Reserve.two_axes_pair n a r y hd
  rw [he,← hi',← integral_mul_const]
  refine integral_mono_ae hi (ht.mul_const _) ?_
  filter_upwards [directions_unit (0:Fin (n+2))] with v hv
  exact mul_le_mul_of_nonneg_left (cosh_estimate ha (Reserve.lin_bound hb hv)) (exp_pos _).le


/-- The pointwise loss estimate after subtracting the constant likelihood,
with the coefficient ℓt of the exponent as in `sec:angular`. -/
theorem conditional_loss (h : ∀ t ≥ L, Fit n α ℓ H t z E δ)
    (ht : L ≤ t) (hℓ : 0 ≤ ℓ) (ha : 0 ≤ a) (b : ℝ) :
    |conditional n α ℓ H L a b t| ≤
      (√(2*z) + 2 + ℓ*t)^2 * a^2 * exp ((√(2*z) + 2 + ℓ*t)*a) := by
  let B := √(2*z) + 2 + ℓ*t
  let D := B^2*a^2*exp (B*a)
  let f := sphereF (0:Fin (n+2)) ((b*t)^2)
  let Δ := change n α ℓ H L t
  let F := fun p : ℝ × ℝ => Δ p * (Reserve.K n a (b*t) p.1 p.2 - f)
  have hf : 0 < f := sphereF_pos _ (sq_nonneg _)
  have ht' := zero_le_one.trans (h t ht).time
  have hD : 0 ≤ D := by unfold D;positivity
  have hb (p : ℝ × ℝ) : ‖F p‖ ≤ f * D := by
    by_cases hp : Δ p = 0
    · simpa [F,hp] using mul_nonneg hf.le hD
    obtain ⟨hd,hy⟩ := (h t ht).support hp
    obtain ⟨hd',hd''⟩ := d_offset hd
    have hd₀ : 0 ≤ p.2 := (by positivity : 0 ≤ ℓ^2*t^2).trans hd'
    have hb : √p.1 + √p.2 ≤ B := by
      have hs : √p.2 ≤ 2 + ℓ*t := sqrt_le_iff.mpr
        ⟨by positivity, by nlinarith only [hd'',mul_nonneg hℓ ht']⟩
      unfold B;linarith only [sqrt_le_sqrt hy.2,hs]
    obtain ⟨h₁,h₂⟩ := K_small n ha (b*t) hd₀ hb
    unfold F
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sub_nonneg.mpr h₁)]
    exact (mul_le_of_le_one_left (sub_nonneg.mpr h₁) (abs_change _ _ _ _ _ _ _)).trans
      (by unfold f D; linarith only [h₂])
  have hm := (Reserve.K_measurable n a).comp
    (measurable_const (a:=b*t) |>.prodMk (measurable_id (α:=ℝ × ℝ)))
  have hi : Integrable F (Reserve.ydLaw n) :=
    Integrable.of_bound ((change_int n α ℓ H L t).aestronglyMeasurable.mul
      (hm.sub_const f).aestronglyMeasurable) (f*D) (ae_of_all _ hb)
  have he : (∫ p, Δ p * Reserve.K n a (b*t) p.1 p.2 ∂Reserve.ydLaw n) =
      ∫ p, F p ∂Reserve.ydLaw n := by
    have hg := (change_int n α ℓ H L t).mul_const f
    rw [show (fun p => Δ p * Reserve.K n a (b*t) p.1 p.2) = fun p => F p + Δ p * f
        from funext fun p => by unfold F;ring,
      integral_add hi hg,integral_mul_const,change_integral h t,zero_mul,add_zero]
  change |(∫ p, Δ p * Reserve.K n a (b*t) p.1 p.2 ∂Reserve.ydLaw n)/f| ≤ D
  rw [he,abs_div,abs_of_pos hf,div_le_iff₀ hf,mul_comm,← Real.norm_eq_abs]
  simpa using norm_integral_le_of_norm_le_const (μ:=Reserve.ydLaw n) (ae_of_all _ hb)


open Reserve.Shell

/-- The sole possible loss is on t<η b. Controlling the projection of T
in its mean direction gives the stated Gaussian exponent of `sec:angular`. -/
theorem small_shell (hu : colSq u = 1) (ha : 0 < a) (hb : 0 ≤ b)
    (hη : η ∈ Ioo (0:ℝ) 1) (hℓ : ℓ ∈ Icc (0:ℝ) 1)
    (h : ∀ t ≥ L, Fit n α ℓ H t z E δ)
    (hp : ∀ t ≥ L, η*b ≤ t → 0 < conditional n α ℓ H L a b t)
    (hi : Integrable (fun T => conditional n α ℓ H L a b (√(colSq T))) (gaussian (b • u))) :
    let M := √(2*z)+2;
    -(M^2 * a^2 * (1+b)^2 * exp (M*a + ℓ*η*a*b - (1-η)^2*b^2/2)) ≤
      ∫ T, conditional n α ℓ H L a b (√(colSq T)) ∂gaussian (b • u) := by
  intro M
  let J := M^2*a^2*(1+b)^2*exp (M*a + ℓ*η*a*b)
  have hJ : 0 ≤ J := by unfold J;positivity
  let S := low n b (1-η)
  have hs : (gaussian (b • u)).real S ≤ exp (-((1-η)^2*b^2/2)) := by
    rcases hb.eq_or_lt with h'|h'
    · rw [← h'];simp
    refine (low_mass hu b (1-η) (mul_pos (sub_pos.mpr hη.2) h')).trans_eq ?_
    congr 1;ring
  have hM : 1 ≤ M := by unfold M;linarith [sqrt_nonneg (2*z)]
  have he : -(M^2*a^2*(1+b)^2 * exp (M*a+ℓ*η*a*b-(1-η)^2*b^2/2)) =
      exp (-((1-η)^2*b^2/2)) * (-J) := by
    unfold J;rw [sub_eq_add_neg,exp_add];ring
  rw [he]
  refine le_trans (mul_le_mul_of_nonpos_right hs (neg_nonpos.mpr hJ)) ?_
  rw [← smul_eq_mul, ← integral_indicator_const _ (low_measurable n b (1-η))]
  refine integral_mono ((integrable_const _).indicator (low_measurable n b (1-η))) hi
    (fun T => ?_)
  let t := √(colSq T)
  by_cases hT : T ∈ low n b (1-η)
  · rw [indicator_of_mem hT]
    have htb : t ≤ η*b := le_of_lt
      (by simpa only [sub_sub_cancel] using (show t < (1-(1-η))*b from hT))
    rcases lt_or_ge t L with ht|ht
    · rw [conditional_inactive _ _ _ _ _ _ ht]
      exact neg_nonpos.mpr hJ
    have hv := mul_le_mul_of_nonneg_left htb hℓ.1
    have h₁ : M+ℓ*t ≤ M*(1+b) := by
      linarith only [hv,mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_left hη.1.le hℓ.2).trans (hη.2.le.trans hM)) hb]
    have h₂ : (M+ℓ*t)*a ≤ M*a+ℓ*η*a*b := by
      linarith only [mul_le_mul_of_nonneg_right hv ha.le]
    refine le_trans (neg_le_neg ?_) (abs_le.mp (conditional_loss h ht hℓ.1 ha.le b)).1
    unfold J
    rw [show M^2*a^2*(1+b)^2 = (M*(1+b))^2*a^2 by ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (add_nonneg (zero_le_one.trans hM)
        (mul_nonneg hℓ.1 (sqrt_nonneg _))) h₁ 2) (sq_nonneg _))
      (exp_le_exp.mpr h₂) (exp_pos _).le (by positivity)
  rw [indicator_of_notMem hT]
  rcases lt_or_ge t L with ht|ht
  · exact (conditional_inactive _ _ _ _ _ _ ht).ge
  have htb : (1-(1-η))*b ≤ t := le_of_not_gt hT
  rw [sub_sub_cancel] at htb
  exact (hp t ht htb).le


private theorem shell_absorb (hM : 0 < M) (hQ : 0 < Q)
    (h : 3*ℓ*η < (1-η)^2/2) (hℓ : 0 ≤ ℓ) (hη : 0 < η) :
    ∀ᶠ b : ℝ in atTop, ∀ a : ℝ, 0 < a → a ≤ 3*b →
      M^2*a^2*(1+b)^2 * exp (M*a + ℓ*η*a*b - (1-η)^2*b^2/2) ≤ Q*a^2/(1+b)^4 := by
  let D := (1-η)^2/2 - 3*ℓ*η
  have hD : 0 < D := sub_pos.mpr h
  filter_upwards [eventually_ge_atTop ((3*M+6+M^2/Q)/D),eventually_ge_atTop (1:ℝ)]
    with b hg hb
  have hb' := zero_le_one.trans hb
  intro a ha hab
  have hx : M*a+ℓ*η*a*b-(1-η)^2*b^2/2+6*b ≤ -(M^2/Q) := by
    have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ hD).mp hg) hb'
    unfold D at hh
    linarith only [hh,mul_le_mul_of_nonneg_left hab hM.le,
      mul_le_mul_of_nonneg_left hab (show 0 ≤ ℓ*η*b by positivity),
      mul_le_mul_of_nonneg_left hb (show 0 ≤ M^2/Q by positivity)]
  have hy : M^2 * exp (-(M^2/Q)) ≤ Q := by
    rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    rw [mul_comm Q]
    exact (div_le_iff₀ hQ).mp (by linarith [add_one_le_exp (M^2/Q)])
  have hr : (1+b)^6 ≤ exp (6*b) := by
    rw [← show (↑(6:ℕ):ℝ)=6 by norm_num,exp_natCast_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp b]) _
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = M^2 * (exp (M*a+ℓ*η*a*b-(1-η)^2*b^2/2)*(1+b)^6) * a^2 := by ring
    _ ≤ M^2 * (exp (M*a+ℓ*η*a*b-(1-η)^2*b^2/2)*exp (6*b)) * a^2 := by gcongr
    _ ≤ _ := by
      rw [← exp_add]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (exp_le_exp.mpr hx) (sq_nonneg _)).trans hy) (sq_nonneg _)


/-- Uniform interior-cone control in `sec:angular` for arbitrarily late
activation of the slope recalibration. -/
theorem shell_loss (n : ℕ) (hη : η ∈ Ioo (0:ℝ) 1) (hℓ : ℓ ∈ Icc (0:ℝ) 1)
    (hg : 3*ℓ*η < (1-η)^2/2) (hQ : 0 < Q) (z : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ {α H E δ a b : ℝ}, 0 < a → 0 ≤ b → a ≤ 3*b →
      (∀ t ≥ L, Fit n α ℓ H t z E δ) →
      (∀ t ≥ L, η*b ≤ t → 0 < conditional n α ℓ H L a b t) →
      ∀ u : Fin (n+2) → ℝ, colSq u = 1 →
      Integrable (fun T => conditional n α ℓ H L a b (√(colSq T))) (gaussian (b • u)) →
      -(Q*a^2/(1+b)^4) ≤
        ∫ T, conditional n α ℓ H L a b (√(colSq T)) ∂gaussian (b • u) := by
  obtain ⟨R,hR⟩ := eventually_atTop.mp (shell_absorb
    (show 0 < √(2*z)+2 by positivity) hQ hg hℓ.1 hη.1)
  filter_upwards [eventually_ge_atTop R] with L hL
  intro α H E δ a b ha hb hab h hp u hu hi
  rcases le_total L b with hr|hr
  · exact (neg_le_neg (hR b (hL.trans hr) a ha hab)).trans (small_shell hu ha hb hη hℓ h hp hi)
  refine le_trans (neg_nonpos.mpr (by positivity)) (integral_nonneg fun T => ?_)
  rcases lt_or_ge (√(colSq T)) L with ht|ht
  · exact (conditional_inactive _ _ _ _ _ _ ht).ge
  exact (hp _ ht ((mul_le_of_le_one_left hb hη.2.le).trans (hr.trans ht))).le

end CLRT.ExactFavor
