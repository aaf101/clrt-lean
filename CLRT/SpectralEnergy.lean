module

public import CLRT.SpectralFlowDef
public import CLRT.SpectralGapDef
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Linarith

/-!
# A weighted energy estimate for the limiting equation

Appendix D.4, `eq:profile`. Symmetry implies that the inner product of
two time slices depends only on their midpoint. Consequently the energy
times exp(Ms) is midpoint convex, and its upper bound as s → −∞ makes
it nondecreasing. This gives the needed bound on the Rayleigh quotient
without differentiating the spatial gradient in time.
-/

@[expose] public section
noncomputable section
open Filter Set Metric MeasureTheory Topology
namespace CLRT.Scale.Flow

private theorem integrate {H D : ℝ → ℝ → ℝ} (C : ℝ)
    (hf : Continuous (fun p : ℝ × ℝ => H p.1 p.2))
    (hg : Continuous (fun p : ℝ × ℝ => D p.1 p.2))
    (hd : ∀ s y, HasDerivAt (fun v => H v y) (D s y) s) (x : ℝ) :
    HasDerivAt (fun s => ∫ y in (0:ℝ)..C, H s y) (∫ y in (0:ℝ)..C, D x y) x := by
  obtain ⟨L,hL⟩ := ((isCompact_closedBall x 1).prod (isCompact_uIcc (a := (0:ℝ)) (b := C))).exists_bound_of_continuousOn
    hg.continuousOn
  have hc (s : ℝ) : Continuous (H s) := hf.comp (continuous_const.prodMk continuous_id)
  have he : Continuous (D x) := hg.comp (continuous_const.prodMk continuous_id)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := H) (F' := D) (bound := fun _ => L) (closedBall_mem_nhds x zero_lt_one)
    (Eventually.of_forall fun s => (hc s).aestronglyMeasurable)
    ((hc x).intervalIntegrable _ _) he.aestronglyMeasurable ?_ intervalIntegrable_const
    (ae_of_all _ fun y _ s _ => hd s y)).2
  exact ae_of_all _ fun y hy s hs => hL (s,y) ⟨hs,uIoc_subset_uIcc hy⟩

private def wt (y : ℝ) := Real.exp (-(y^2)/2)

private theorem wt_deriv (y : ℝ) : HasDerivAt wt (-y*wt y) y := by
  unfold wt
  convert ((((hasDerivAt_id' y).pow 2).neg.div_const 2).exp) using 1
  simp only [Pi.neg_apply,Pi.pow_apply]
  ring

private theorem wt_cont : Continuous wt := by unfold wt; fun_prop

variable {C M : ℝ} {F : ℝ → ℝ → ℝ}

private def dt (F : ℝ → ℝ → ℝ) (s y : ℝ) := deriv (fun t => F t y) s

private theorem time_cont (h : Flow C M F) (s : ℝ) : Continuous (dt F s) :=
  h.continuousTime.comp (continuous_const.prodMk continuous_id)


private def pair (C : ℝ) (g h : ℝ → ℝ) := ∫ y in (0:ℝ)..C, wt y * g y * h y

private theorem pair_comm (C : ℝ) (g h : ℝ → ℝ) : pair C g h = pair C h g := by
  unfold pair
  exact intervalIntegral.integral_congr (fun _ _ => mul_right_comm _ _ _)

private theorem ibp (h : Flow C M F) (s t : ℝ) :
    2 * pair C (dt F s) (F t) + pair C (F s) (F t) + pair C (deriv (F s)) (deriv (F t)) = 0 := by
  have hw := wt_cont
  have hf := (h.space s).continuous
  have hg := (h.space t).continuous
  have hf' : Continuous (deriv (F s)) := h.continuousSpace.comp
    (continuous_const.prodMk continuous_id)
  have hg' : Continuous (deriv (F t)) := h.continuousSpace.comp
    (continuous_const.prodMk continuous_id)
  have ht := time_cont h s
  have hd (y : ℝ) : HasDerivAt (fun x => wt x * deriv (F s) x * F t x)
      (2*(wt y * dt F s y * F t y) + wt y * F s y * F t y +
        wt y * deriv (F s) y * deriv (F t) y) y := by
    have hdy : ContDiff ℝ 1 (deriv (F s)) := ContDiff.deriv' (n := 1) (h.space s)
    have h₂ := hdy.differentiable one_ne_zero y
    have h₁ := (h.space t).differentiable (by norm_num) y
    convert ((wt_deriv y).mul h₂.hasDerivAt).mul h₁.hasDerivAt using 1
    simp only [Pi.mul_apply]
    unfold dt
    linear_combination wt y * F t y * h.equation s y
  have h₀ := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := C) (fun y _ => hd y) (by
      apply Continuous.intervalIntegrable
      fun_prop (disch := assumption))
  rw [h.right,h.left,mul_zero,mul_zero,zero_mul,sub_zero] at h₀
  unfold pair
  rw [intervalIntegral.integral_add,intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul] at h₀
  · exact h₀
  all_goals
    apply Continuous.intervalIntegrable
    fun_prop


private theorem pair_deriv (h : Flow C M F) (s a x : ℝ) :
    HasDerivAt (fun v => pair C (F (s+v)) (F (s+a*v)))
      ((1+a)*pair C (dt F (s+x)) (F (s+a*x))) x := by
  let u := fun v : ℝ => s+v
  let v := fun t : ℝ => s+a*t
  let H := fun t y => wt y * F (u t) y * F (v t) y
  let D := fun t y => wt y * dt F (u t) y * F (v t) y +
      a * (wt y * dt F (v t) y * F (u t) y)
  have hu : Continuous u := by unfold u; fun_prop
  have hv : Continuous v := by unfold v; fun_prop
  have h₁ : Continuous (fun p : ℝ × ℝ => F (u p.1) p.2) :=
    h.continuous.comp ((hu.comp continuous_fst).prodMk continuous_snd)
  have h₂ : Continuous (fun p : ℝ × ℝ => F (v p.1) p.2) :=
    h.continuous.comp ((hv.comp continuous_fst).prodMk continuous_snd)
  have h₃ : Continuous (fun p : ℝ × ℝ => dt F (u p.1) p.2) :=
    h.continuousTime.comp ((hu.comp continuous_fst).prodMk continuous_snd)
  have h₄ : Continuous (fun p : ℝ × ℝ => dt F (v p.1) p.2) :=
    h.continuousTime.comp ((hv.comp continuous_fst).prodMk continuous_snd)
  have hw := wt_cont.comp (continuous_snd (X := ℝ))
  have hc : Continuous (fun p : ℝ × ℝ => H p.1 p.2) := (hw.mul h₁).mul h₂
  have hd : Continuous (fun p : ℝ × ℝ => D p.1 p.2) :=
    ((hw.mul h₃).mul h₂).add (continuous_const.mul ((hw.mul h₄).mul h₁))
  have he (t y : ℝ) : HasDerivAt (fun r => H r y) (D t y) t := by
    have hp : HasDerivAt u 1 t := (hasDerivAt_id' t).const_add s
    have hq : HasDerivAt v a t := by
      simpa only [mul_one] using (((hasDerivAt_id' t).const_mul a).const_add s)
    have hz := ((((h.time y) _).hasDerivAt.comp t hp).const_mul (wt y)).mul
      (((h.time y) _).hasDerivAt.comp t hq)
    convert hz using 1
    · rfl
    simp only [D,dt,Function.comp_apply]
    ring
  have hi := integrate C hc hd he x
  have hs : pair C (dt F (v x)) (F (u x)) = pair C (dt F (u x)) (F (v x)) := by
    have hl := ibp h (v x) (u x)
    rw [pair_comm C (F (v x)),pair_comm C (deriv (F (v x)))] at hl
    linarith only [hl,ibp h (u x) (v x)]
  have hs₁ := time_cont h (u x)
  have hs₂ := time_cont h (v x)
  have hs₃ := (h.space (u x)).continuous
  have hs₄ := (h.space (v x)).continuous
  have hw' := wt_cont
  have he' : (∫ y in (0:ℝ)..C, D x y) = (1+a)*pair C (dt F (u x)) (F (v x)) := by
    unfold D
    rw [intervalIntegral.integral_add,intervalIntegral.integral_const_mul]
    · change pair C (dt F (u x)) (F (v x)) + a * pair C (dt F (v x)) (F (u x)) = _
      rw [hs,add_mul,one_mul]
    all_goals
      apply Continuous.intervalIntegrable
      fun_prop
  rw [he'] at hi
  exact hi


private theorem midpoint (h : Flow C M F) (s t : ℝ) :
    pair C (F (s+t)) (F (s-t)) = pair C (F s) (F s) := by
  let P := fun v => pair C (F (s+v)) (F (s-v))
  have he (x : ℝ) : HasDerivAt P 0 x := by
    simpa only [P,neg_one_mul,← sub_eq_add_neg,sub_self,zero_mul] using pair_deriv h s (-1) x
  simpa [P] using is_const_of_deriv_eq_zero
    (fun x => (he x).differentiableAt) (fun x => (he x).deriv) t 0

private def energy (C M : ℝ) (F : ℝ → ℝ → ℝ) (s : ℝ) :=
  Real.exp (M*s)*pair C (F s) (F s)

private theorem energy_mid (h : Flow C M F) (hC : 0 < C) (s t : ℝ) :
    2*energy C M F s ≤ energy C M F (s+t) + energy C M F (s-t) := by
  let a := Real.exp (M*(s+t)/2)
  let b := Real.exp (M*(s-t)/2)
  have h₁ : Real.exp (M*(s+t)) = a^2 := by unfold a; rw [sq,← Real.exp_add]; ring_nf
  have h₂ : Real.exp (M*(s-t)) = b^2 := by unfold b; rw [sq,← Real.exp_add]; ring_nf
  have h₃ : Real.exp (M*s) = a*b := by unfold a b; rw [← Real.exp_add]; ring_nf
  unfold energy
  rw [h₁,h₂,h₃,← midpoint h s t]
  have hf := (h.space (s+t)).continuous
  have hg := (h.space (s-t)).continuous
  have hw := wt_cont
  unfold pair
  rw [← mul_assoc,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add]
  · refine intervalIntegral.integral_mono_on hC.le ?_ ?_ ?_
    · apply Continuous.intervalIntegrable
      fun_prop
    · apply Continuous.intervalIntegrable
      fun_prop
    intro y _
    have hp : 0 < wt y := Real.exp_pos _
    linarith only [mul_nonneg hp.le (sq_nonneg (a*F (s+t) y-b*F (s-t) y))]
  all_goals
    apply Continuous.intervalIntegrable
    fun_prop


private theorem bounded_mid {G : ℝ → ℝ} (h : ∀ s t, 2*G s ≤ G (s+t) + G (s-t))
    {K : ℝ} (hb : ∀ᶠ s in atBot, G s ≤ K) : Monotone G := by
  intro x y hxy
  rcases hxy.eq_or_lt with h'|hl
  · exact le_of_eq (congrArg G h')
  by_contra! hh
  let t := y-x
  let d := G x-G y
  have ht : 0 < t := sub_pos.mpr hl
  have hd : 0 < d := sub_pos.mpr hh
  have hs (m : ℕ) :
      G x + m*d ≤ G (x-m*t) ∧ G (x-m*t)+d ≤ G (x-(m+1:ℝ)*t) := by
    induction m with
    | zero =>
      have he := h x t
      rw [show x+t = y by unfold t; ring] at he
      simp only [Nat.cast_zero,zero_mul,zero_add,one_mul,add_zero,sub_zero]
      exact ⟨le_rfl,by unfold d; linarith⟩
    | succ m ih =>
      rw [Nat.cast_succ]
      have he := h (x-((m:ℝ)+1)*t) t
      rw [show x-((m:ℝ)+1)*t+t = x-m*t by ring,
        show x-((m:ℝ)+1)*t-t = x-((m:ℝ)+1+1)*t by ring] at he
      constructor <;> linarith only [ih.1,ih.2,he]
  obtain ⟨B,hB⟩ := eventually_atBot.mp hb
  have h₁ := tendsto_natCast_atTop_atTop.atTop_mul_const ht
  have h₂ := tendsto_natCast_atTop_atTop.atTop_mul_const hd
  obtain ⟨m,hm,hm'⟩ := ((h₁.eventually (eventually_ge_atTop (x-B))).and
    (h₂.eventually (eventually_gt_atTop (K-G x)))).exists
  have h₃ : G (x-m*t) ≤ K := hB _ (by linarith)
  linarith only [h₃,hm',(hs m).1]

private theorem energy_mono (h : Flow C M F) (hC : 0 < C) : Monotone (energy C M F) := by
  obtain ⟨K,hK,hb⟩ := h.growth
  refine bounded_mid (energy_mid h hC) (K := C*K^2) ?_
  filter_upwards [hb] with s hs
  have hw := wt_cont
  have hf := (h.space s).continuous
  unfold energy pair
  rw [← intervalIntegral.integral_const_mul,show C*K^2 = ∫ _ : ℝ in (0:ℝ)..C, K^2 by simp]
  refine intervalIntegral.integral_mono_on hC.le ?_ intervalIntegrable_const ?_
  · apply Continuous.intervalIntegrable
    fun_prop
  intro y hy
  have h₁ : wt y ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg y])
  calc
    _ ≤ Real.exp (M*s) * |F s y|^2 := by
      rw [sq_abs,mul_assoc (wt _),← sq]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) h₁)
        (Real.exp_pos _).le
    _ ≤ Real.exp (M*s) * (K*Real.exp (-(M/2)*s))^2 := by gcongr; exact hs y hy
    _ = _ := by
      rw [mul_pow, mul_left_comm, sq (Real.exp _), ← Real.exp_add, ← Real.exp_add,
        show M*s+(-(M/2)*s+-(M/2)*s) = 0 by ring, Real.exp_zero, mul_one]


private theorem pair_self (C : ℝ) (f : ℝ → ℝ) :
    pair C f f = ∫ y in (0:ℝ)..C, Real.exp (-(y^2)/2)*(f y)^2 := by
  simp only [pair,wt,sq (f _),mul_assoc]

/-- `eq:profile`. Polynomial growth in the original time parameter
places an upper bound on the Rayleigh quotient at every time slice. -/
theorem energy_bound (h : Flow C M F) (hC : 0 < C) (s : ℝ) :
    (∫ y in (0:ℝ)..C, Real.exp (-(y^2)/2)*(deriv (F s) y)^2) ≤
      (M-1)*(∫ y in (0:ℝ)..C, Real.exp (-(y^2)/2)*(F s y)^2) := by
  have hp : HasDerivAt (fun t => pair C (F t) (F t)) (2*pair C (dt F s) (F s)) s := by
    simpa only [zero_add,one_mul,one_add_one_eq_two] using pair_deriv h 0 1 s
  have he := (((hasDerivAt_id' s).const_mul M).exp.mul hp).nonneg_of_monotone
    (energy_mono h hC)
  have he' : 0 ≤ Real.exp (M*s)*(M * pair C (F s) (F s) + 2*pair C (dt F s) (F s)) := by
    simp only [mul_one] at he
    linarith only [he]
  rw [← pair_self,← pair_self]
  linarith only [(mul_nonneg_iff_of_pos_left (Real.exp_pos _)).mp he', ibp h s s]

/-- `eq:profile`. Evaluation at a single interior point determines
the entire time-zero profile in the prescribed growth class. -/
theorem unique_slice (h : Flow C M F) (hC : 0 < C) {L : ℝ} (hl : M < L)
    (hg : gapInequality L (F 0) 0 C) : ∀ x ∈ Icc (0:ℝ) C, F 0 x = 0 := by
  intro x hx
  by_contra hn
  have hp : 0 < ∫ y in (0:ℝ)..C, Real.exp (-(y^2)/2)*(F 0 y)^2 := by
    have hc := (h.space 0).continuous
    exact intervalIntegral.integral_pos hC (by fun_prop)
      (fun _ _ => by positivity) ⟨x,hx,mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero hn)⟩
  exact (mul_lt_mul_of_pos_right (sub_lt_sub_right hl 1) hp).not_ge
    (hg.trans (energy_bound h hC 0))

end CLRT.Scale.Flow
