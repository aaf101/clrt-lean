module

public import CLRT.WindowUniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Propagation of the boundary comparison

Appendix C, `eq:tiny-interior`. On a disk centered at x in (0,1)
use the same inverse calibration window with radius parameter
A √(1−x). No global choice of a complex branch is needed.
-/

@[expose] public section
noncomputable section
open Filter Topology Set Metric
namespace CLRT.Scale

def realValue (n : ℕ) (α A : ℝ) (μ : FinitePrior Alt) (w : ℝ) : ℂ :=
  let c := (axisCut n α (A^2*(1-w)) : ℂ)
  Tavg (0 : Fin (n+2)) A μ w c (Complex.sqrt (w*c))

private def shift (x : ℝ) (w : ℂ) := (w-x)/↑(1-x)

private theorem shift_mem {x r b : ℝ} (hx : x < 1) (hr : 200*r ≤ b*(1-x))
    {z : ℂ} (hz : z ∈ closedBall (0:ℂ) (200*r)) :
    shift x (x+z) ∈ closedBall (0:ℂ) b := by
  rw [mem_closedBall_zero_iff,shift,add_sub_cancel_left,norm_div,
    Complex.norm_real,Real.norm_of_nonneg (sub_pos.mpr hx).le]
  exact (div_le_iff₀ (sub_pos.mpr hx)).mpr ((mem_closedBall_zero_iff.mp hz).trans hr)

private theorem shift_real {n : ℕ} {α A b K x r : ℝ} {F : ℂ → ℂ}
    (hx : x < 1) (hr : 200*r ≤ b*(1-x))
    (hf : Window n α (A*Real.sqrt (1-x)) b K F) (μ : FinitePrior Alt)
    {z : ℝ} (hz : |z| ≤ 200*r) :
    continued n A μ (F ∘ shift x) (x+(z:ℂ)) = realValue n α A μ (x+z) := by
  have h := shift_mem hx hr (z := (z:ℂ)) (by simpa [mem_closedBall] using hz)
  have he : shift x (x+(z:ℂ)) = ↑(z/(1-x)) := by
    rw [shift,add_sub_cancel_left, Complex.ofReal_div]
  rw [he,mem_closedBall_zero_iff,Complex.norm_real,Real.norm_eq_abs] at h
  have hs : (A * Real.sqrt (1-x))^2 * (1-z/(1-x)) = A^2*(1-(x+z)) := by
    rw [mul_pow,Real.sq_sqrt (sub_pos.mpr hx).le]
    have hp := sub_pos.mpr hx
    field_simp
    ring
  rw [continued,Function.comp_apply,he,hf.real _ h,hs,realValue,Complex.ofReal_add]

variable {n : ℕ} {α ξ τ : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}
  {μ : ℕ → FinitePrior Alt} {A : ℕ → ℝ}

/-- Exponential smallness from the origin to a given endpoint. -/
private def Reached (n : ℕ) (α : ℝ) (μ : ℕ → FinitePrior Alt) (A : ℕ → ℝ) (u : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, ∀ w ∈ Icc (0:ℝ) u,
    ‖realValue n α (A j) (μ j) w‖ ≤ Real.exp (-δ*(A j)^2)

private theorem begin_interval (hv : Vanishing n hα ξ τ μ A)
    (ht : Tiny n (axisCut n α) μ A) :
    ∃ u ∈ Ioc (0:ℝ) (1/2), Reached n α μ A u := by
  obtain ⟨u,δ,hu,hδ,hs⟩ := ht
  obtain ⟨L,hL⟩ := eventually_atTop.mp (axisCut_eventually n hα)
  have hg := ((tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).comp hv.growth).atTop_mul_const
    (by norm_num : (0:ℝ) < 1/2)
  refine ⟨min u (1/2),⟨by positivity,min_le_right _ _⟩,δ,hδ,?_⟩
  filter_upwards [hs,hg.eventually (eventually_ge_atTop L)] with j hj hA
  rintro w ⟨hl,hr⟩
  rcases le_min_iff.mp hr with ⟨hwu,hw⟩
  have hx : L ≤ A j^2*(1-w) := hA.trans (mul_le_mul_of_nonneg_left
    (by linarith : 1/2 ≤ 1-w) (sq_nonneg _))
  let c := axisCut n α (A j^2*(1-w))
  have hc : 0 < c := (hL _ hx).1
  have he := Real.sq_sqrt (mul_nonneg hl hc.le)
  have hz : (↑(Real.sqrt (w*c)) : ℂ)^2 = w*(c:ℂ) := by exact_mod_cast he
  unfold realValue
  rw [Tavg_root _ _ _ _ _ hz]
  exact hj w ⟨hl,hwu⟩ _ he


private theorem extend_interval (hv : Vanishing n hα ξ τ μ A) (hτ : 0 < τ)
    {b K : ℝ} (hK : 1 ≤ K) (hw : ∀ᶠ a : ℝ in atTop, ∃ F, Window n α a b K F)
    {x r : ℝ} (hr : 0 < r) (hl : 200*r ≤ x) (hu : 200*r ≤ 1-x) (hb : 200*r ≤ b*(1-x))
    (hs : Reached n α μ A x) : Reached n α μ A (x+r) := by
  obtain ⟨δ,hδ,hsmall⟩ := hs
  have hx : x < 1 := by linarith
  have hx' : 0 ≤ x := by linarith
  have hg := hv.growth.atTop_mul_const (Real.sqrt_pos_of_pos (sub_pos.mpr hx))
  refine ⟨2*δ/9,by positivity,?_⟩
  filter_upwards [hsmall,hg.eventually hw,
    hv.growth.eventually (comparison_global (0 : Fin (n+2)) (K := K) hδ hτ)]
    with j hj hF hbig
  obtain ⟨F,hF⟩ := hF
  let f := fun z : ℂ => continued n (A j) (μ j) (F ∘ shift x) (x+z)
  have hd : DifferentiableOn ℂ f (closedBall 0 (200*r)) := by
    intro z hz
    have hg' : AnalyticAt ℂ (shift x) (x+z) := by unfold shift; fun_prop
    have hf := shift_mem hx hb hz
    have ha := comparison_differentiableAt (0 : Fin (n+2)) (A j) (μ j)
      ((hF.analytic _ hf).comp hg') (hF.ne _ hf)
    exact (ha.comp z (show DifferentiableAt ℂ (fun z : ℂ => ↑x+z) z by fun_prop)).differentiableWithinAt
  have ht (t : ℝ) (ht : t ∈ Icc r (2*r)) :
      ‖f (-t)‖ ≤ Real.exp (-(δ/2)*A j^2) := by
    unfold f
    rw [← Complex.ofReal_neg,shift_real hx hb hF _ (by
      rw [abs_neg,abs_of_pos (hr.trans_le ht.1)]; linarith [ht.2])]
    exact (hj _ ⟨by linarith [ht.2],by linarith [ht.1]⟩).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)))
  have hm (z : ℂ) (hz : z ∈ closedBall (0:ℂ) (200*r)) :
      ‖f z‖ ≤ Real.exp ((δ/8)*A j^2) := by
    have h₁ : ‖(x:ℂ)+z‖ ≤ 1 := by
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real,Real.norm_of_nonneg hx']
      linarith [mem_closedBall_zero_iff.mp hz]
    have h₂ : ‖1-((x:ℂ)+z)‖ ≤ 1 := by
      rw [← sub_sub,← Complex.ofReal_one,← Complex.ofReal_sub]
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_real,Real.norm_of_nonneg (sub_pos.mpr hx).le]
      linarith [mem_closedBall_zero_iff.mp hz]
    have h₃ := hF.bound _ (shift_mem hx hb hz)
    exact hbig _ (hv.scale j) _ _ _ (h₂.trans (le_add_of_nonneg_right (by positivity)))
      (h₁.trans hK) h₃ (root_bound hK h₁ h₃)
  rintro w ⟨h₀,h₁⟩
  by_cases h : w ≤ x
  · exact (hj w ⟨h₀,h⟩).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)))
  have hwr : |w-x| ≤ r := by rw [abs_of_pos (by linarith : 0 < w-x)]; linarith
  have he := comparison_interp hr hδ f hd ht hm (↑(w-x))
    (by rwa [Complex.norm_real,Real.norm_eq_abs])
  unfold f at he
  rwa [shift_real hx hb hF _ (by linarith : |w-x| ≤ 200*r),add_sub_cancel] at he


private theorem shrink {u v : ℝ} (hs : Reached n α μ A u) (h : v ≤ u) :
    Reached n α μ A v := by
  obtain ⟨δ,hδ,he⟩ := hs
  refine ⟨δ,hδ,?_⟩
  filter_upwards [he] with j hj
  exact fun w hw => hj w (Icc_subset_Icc_right h hw)

/-- `eq:tiny-interior`. The rate can depend on the endpoint, but neither
the exponential rate nor the starting index depends on w in [0,u]. -/
theorem Vanishing.interior (hv : Vanishing n hα ξ τ μ A) (hτ : 0 < τ)
    (ht : Tiny n (axisCut n α) μ A) {u : ℝ} (hu : u < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, ∀ w ∈ Icc (0:ℝ) u,
      ‖realValue n α (A j) (μ j) w‖ ≤ Real.exp (-δ*(A j)^2) := by
  obtain ⟨b,K,hb,hK,hw⟩ := calibration_window n hα
  obtain ⟨x,hx,hs⟩ := begin_interval hv ht
  let r := min x (min (1-u) (b*(1-u))) / 200
  have hu' := sub_pos.mpr hu
  have hx' := hx.1
  have hr : 0 < r := by unfold r; positivity
  have hr' : 200*r ≤ x ∧ 200*r ≤ 1-u ∧ 200*r ≤ b*(1-u) := by
    rw [show 200*r = min x (min (1-u) (b*(1-u))) by unfold r; ring]
    exact ⟨min_le_left _ _,(min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have h (m : ℕ) : Reached n α μ A u ∨ Reached n α μ A (x+m*r) := by
    induction m with
    | zero => right; simpa
    | succ m ih =>
      rcases ih with h|h
      · exact Or.inl h
      by_cases h' : u ≤ x+m*r
      · exact Or.inl (shrink h h')
      right
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
      have hm : 0 ≤ (m:ℝ)*r := by positivity
      exact extend_interval hv hτ hK hw hr (by linarith [hr'.1]) (by linarith [hr'.2.1])
        (hr'.2.2.trans (mul_le_mul_of_nonneg_left (by linarith) hb.le)) h
  obtain ⟨m,hm⟩ := exists_nat_gt ((u-x)/r)
  exact (h m).elim id fun he => shrink he (by linarith [(div_lt_iff₀ hr).mp hm])

end CLRT.Scale
