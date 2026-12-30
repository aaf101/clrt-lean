module

public import CLRT.AngularKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The bounded-nuisance limit at the pole

At κ = 0 the two arguments are exact squares, with displacements from
A R of order one for bounded b. We take moving complex arguments before
passing to a uniform bound.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Metric Filter Topology
namespace CLRT.Scale

variable {k : ℕ} {ι : Type*} {l : Filter ι}

private theorem sphere_grows (i : Fin k) :
    Tendsto (fun t : ℝ => sphereF i (t^2)) atTop atTop := by
  have hp : 0 < sphereCoeff k 1 := by
    have hk : 0 < k := Nat.pos_of_ne_zero (Fin.neZero i).out
    simp only [sphereCoeff,rising,Finset.prod_range_one]
    positivity
  refine tendsto_atTop_mono (f := fun t : ℝ => sphereCoeff k 1 * t^2) (fun t => ?_)
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop hp)
  have h := sphereF_hasSum i (sq_nonneg t)
  have hc := h.summable.le_tsum 1 (by intro j _; unfold sphereCoeff rising; positivity)
  simpa only [pow_one,h.tsum_eq] using hc

private def shift (A : ℝ) (r : ℂ) (x : Alt) : ℂ :=
  (↑(-(x.b^2)/((radius x/A)*(1+x.a/radius x)) : ℝ) : ℂ) + r*x.b*Complex.I

private theorem pole_argument {A : ℝ} (hA : 0 < A) (r : ℂ) (x : Alt) :
    Yzero A 1 (r^2) x + x.a*step A 1 r x =
      (↑(A*radius x) + shift A r x)^2 := by
  have hp := radius_pos x
  have ha := x.ha
  have h : -(x.b^2)/((radius x/A)*(1+x.a/radius x)) = A*x.a - A*radius x := by
    have hr : radius x^2 = x.a^2+x.b^2 := Real.sq_sqrt (by positivity)
    field_simp
    linear_combination hr
  rw [shift,h,Yzero,step]
  push_cast
  linear_combination -(r^2*(x.b:ℂ)^2)*Complex.I_sq

private def shifted (k : ℕ) (A : ℝ) (r : ℂ) (x : Alt) :=
  sphereEntire k ((↑(A*radius x) + shift A r x)^2) / sphereEntire k ((↑(A*radius x) : ℂ)^2)

private def baseline (i : Fin k) (A : ℝ) (r : ℂ) (x : Alt) :=
  sphereEntire k (-(r^2) * (x.b:ℂ)^2) * ↑((sphereF i ((A*radius x)^2))⁻¹)

private def normal (i : Fin k) (A : ℝ) (x : Alt) :=
  (x.a/radius x)^2 * (radius x/A) / 2 *
    (deriv (sphereF i) ((A*radius x)^2) * (2*(A*radius x))/sphereF i ((A*radius x)^2))

private theorem pole_formula (i : Fin k) {A : ℝ} (hA : 0 < A) (r : ℂ) (x : Alt) :
    J i A 1 (r^2) r x =
      ((shifted k A r x + shifted k A (-r) x)/2 - baseline i A r x) /
        (normal i A x : ℂ) := by
  have hp := radius_pos x
  have ha := x.ha
  have hf := sphereF_pos i (sq_nonneg (A*radius x))
  have hd := sphereF_deriv_pos i (sq_pos_of_pos (mul_pos hA hp))
  have hn : normal i A x = x.a^2 * deriv (sphereF i) ((A*radius x)^2) /
      sphereF i ((A*radius x)^2) := by unfold normal; field_simp
  rw [J,comparison,hn]
  dsimp only
  rw [pole_argument hA r x, show Yzero A 1 (r^2) x + x.a*step A 1 (-r) x =
      (↑(A*radius x)+shift A (-r) x)^2 by simpa only [neg_sq] using pole_argument hA (-r) x]
  simp only [shifted,baseline,Yzero,sub_self,zero_mul,zero_sub,neg_mul,
    ← Complex.ofReal_pow (A*radius x),sphereEntire_real i (sq_nonneg _)]
  push_cast
  rw [mul_pow] at hf hd
  field_simp

variable {A : ι → ℝ} {r : ι → ℂ} {x : ι → Alt} {τ b : ℝ} {r₀ : ℂ}

private theorem pole_angle (hτ : 0 < τ) (hA : Tendsto A l atTop)
    (hR : Tendsto (fun j => radius (x j)/A j) l (𝓝 (1/τ)))
    (hb : Tendsto (fun j => (x j).b) l (𝓝 b)) :
    Tendsto (fun j => (x j).a/radius (x j)) l (𝓝 1) := by
  have h := (hb.div_atTop hA).div hR (by positivity)
  rw [zero_div] at h
  have he : Tendsto (fun j => (x j).b/radius (x j)) l (𝓝 0) := by
    refine h.congr' ?_
    filter_upwards [hA.eventually (eventually_gt_atTop 0)] with j hj
    exact div_div_div_cancel_right₀ hj.ne' _ _
  have hf := ((he.pow 2).const_sub 1).sqrt
  norm_num at hf
  refine hf.congr fun j => ?_
  rw [← complement_sqrt,Real.sq_sqrt (sub_nonneg.mpr (angle_mem _).2),
    sub_sub_cancel,angle_sqrt]

private theorem shifted_limit (i : Fin k) (hτ : 0 < τ) (hA : Tendsto A l atTop)
    (hR : Tendsto (fun j => radius (x j)/A j) l (𝓝 (1/τ)))
    (hb : Tendsto (fun j => (x j).b) l (𝓝 b)) (hr : Tendsto r l (𝓝 r₀)) :
    Tendsto (fun j => shifted k (A j) (r j) (x j)) l
      (𝓝 (Complex.exp (↑(-τ*b^2/2 : ℝ) + r₀*b*Complex.I))) := by
  have ha := pole_angle hτ hA hR hb
  have he := (hb.pow 2).neg.div (hR.mul (ha.const_add 1)) (by positivity)
  rw [show -(b^2)/(1/τ*(1+1)) = -τ*b^2/2 by field_simp; ring] at he
  have hs : Tendsto (fun j => shift (A j) (r j) (x j)) l
      (𝓝 (↑(-τ*b^2/2 : ℝ) + r₀*b*Complex.I)) :=
    he.ofReal.add ((hr.mul hb.ofReal).mul_const _)
  let K := ‖(↑(-τ*b^2/2 : ℝ) + r₀*b*Complex.I)‖ + 1
  refine hs.cexp.congr_dist ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(signal_atTop (by positivity : 0 < 1/τ) hA hR).eventually
    (tendstoUniformlyOn_iff.mp (SphereLimit.displacement i K) ε hε),
    hs.norm.eventually (gt_mem_nhds (lt_add_one _))] with j hj hK
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
  exact hj _ (mem_closedBall_zero_iff.mpr hK.le)

private theorem baseline_limit (i : Fin k)
    (hT : Tendsto (fun j => A j * radius (x j)) l atTop)
    (hb : Tendsto (fun j => (x j).b) l (𝓝 b)) (hr : Tendsto r l (𝓝 r₀)) :
    Tendsto (fun j => baseline i (A j) (r j) (x j)) l (𝓝 0) := by
  have hc := (sphereEntire_hasDerivAt i (-(r₀^2)*(b:ℂ)^2)).continuousAt
  have h := (hc.tendsto.comp ((hr.pow 2).neg.mul (hb.ofReal.pow 2))).mul
    (tendsto_inv_atTop_zero.comp ((sphere_grows i).comp hT)).ofReal
  rw [Complex.ofReal_zero,mul_zero] at h
  exact h

private theorem normal_limit (i : Fin k) (hτ : 0 < τ) (hA : Tendsto A l atTop)
    (hR : Tendsto (fun j => radius (x j)/A j) l (𝓝 (1/τ)))
    (hb : Tendsto (fun j => (x j).b) l (𝓝 b)) :
    Tendsto (fun j => normal i (A j) (x j)) l (𝓝 (1/τ/2)) := by
  have ha := pole_angle hτ hA hR hb
  have h := (((ha.pow 2).mul hR).div_const 2).mul
    ((SphereLimit.derivative_limit i).comp (signal_atTop (by positivity : 0 < 1/τ) hA hR))
  rw [one_pow,one_mul,mul_one] at h
  exact h

private theorem pole_limit (i : Fin k) (hτ : 0 < τ) (hA : Tendsto A l atTop)
    (hR : Tendsto (fun j => radius (x j)/A j) l (𝓝 (1/τ)))
    (hb : Tendsto (fun j => (x j).b) l (𝓝 b)) (hr : Tendsto r l (𝓝 r₀)) :
    Tendsto (fun j => J i (A j) 1 ((r j)^2) (r j) (x j)) l
      (𝓝 (2*(τ:ℂ)*↑(Real.exp (-τ*b^2/2))*Complex.cos (r₀*b))) := by
  have hp := shifted_limit i hτ hA hR hb hr
  have hm := shifted_limit i hτ hA hR hb hr.neg
  have hz := baseline_limit i (signal_atTop (by positivity : 0 < 1/τ) hA hR) hb hr
  have h := (((hp.add hm).div_const 2).sub hz).div (normal_limit i hτ hA hR hb).ofReal
    (Complex.ofReal_ne_zero.mpr (by positivity))
  rw [sub_zero,Complex.exp_add,Complex.exp_add,← Complex.ofReal_exp,
    Complex.exp_mul_I, Complex.exp_mul_I,neg_mul r₀,Complex.cos_neg,Complex.sin_neg] at h
  have h' := h.congr' (f₂ := fun j => J i (A j) 1 ((r j)^2) (r j) (x j)) (by
    filter_upwards [hA.eventually (eventually_gt_atTop 0)] with j hj
    exact (pole_formula i hj (r j) (x j)).symm)
  convert h' using 2
  push_cast
  field_simp
  ring

/-- Appendix E, `sec:derivative`. Uniform approximation of the kernel in
`eq:J` at κ = 0 for bounded b and complex r, with c = r². -/
theorem J_pole_uniform (i : Fin k) {τ : ℝ} (hτ : 0<τ) (U K : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ A : ℝ in atTop, ∀ (x : Alt) (r : ℂ), x.b ≤ U → ‖r‖ ≤ K →
      |radius x/A - 1/τ| < δ →
      ‖J i A 1 (r^2) r x - (2*(τ:ℂ)*↑(Real.exp (-τ*x.b^2/2))*Complex.cos (r*x.b))‖ < ε := by
  by_contra! h
  have bad (m : ℕ) : ∃ A ≥ (m:ℝ), ∃ (x : Alt) (r : ℂ), x.b ≤ U ∧ ‖r‖ ≤ K ∧
      |radius x/A - 1/τ| < 1/((m:ℝ)+1) ∧
      ε ≤ ‖J i A 1 (r^2) r x - (2*(τ:ℂ)*↑(Real.exp (-τ*x.b^2/2))*Complex.cos (r*x.b))‖ := by
    obtain ⟨A,ha,hb⟩ := ((h (1/((m:ℝ)+1)) (by positivity)).and_eventually
      (eventually_ge_atTop (m:ℝ))).exists
    exact ⟨A,hb,ha⟩
  choose A hA x r hx hr hR hbad using bad
  have ht : Tendsto A atTop atTop := tendsto_atTop_mono hA tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun m => radius (x m)/A m) atTop (𝓝 (1/τ)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => dist_nonneg)
      (fun m => (Real.dist_eq _ _).trans_le (hR m).le)
  have hu : ∀ m, ((x m).b, r m) ∈ Icc (0:ℝ) U ×ˢ closedBall (0:ℂ) K :=
    fun m => ⟨⟨(x m).hb,hx m⟩,mem_closedBall_zero_iff.mpr (hr m)⟩
  obtain ⟨⟨b,r₀⟩,_,e,he,hbr⟩ := (isCompact_Icc.prod (isCompact_closedBall _ _)).tendsto_subseq hu
  have hb : Tendsto (fun j => (x (e j)).b) atTop (𝓝 b) := (continuous_fst.tendsto _).comp hbr
  have hr' : Tendsto (r ∘ e) atTop (𝓝 r₀) := (continuous_snd.tendsto _).comp hbr
  have h₁ := pole_limit i (x := x ∘ e) hτ (ht.comp he.tendsto_atTop)
    (hs.comp he.tendsto_atTop) hb hr'
  have h₂ := (((Real.continuous_exp.tendsto _).comp (((hb.pow 2).const_mul (-τ)).div_const 2)).ofReal.const_mul
    (2*(τ:ℂ))).mul ((Complex.continuous_cos.tendsto _).comp (hr'.mul hb.ofReal))
  have h₃ := (h₁.sub h₂).norm
  rw [sub_self,norm_zero] at h₃
  obtain ⟨j,hj⟩ := (h₃.eventually (gt_mem_nhds hε)).exists
  exact (hbad (e j)).not_gt hj

end CLRT.Scale
