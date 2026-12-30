module

public import CLRT.AngularRay
public import CLRT.AngularTransformed
public import CLRT.AngularContour
import CLRT.AngularLagRow
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform exponential error in the angular integral

The scale may vary over any bounded set at positive distance from
the imaginary axis. Both the Taylor majorant and the vertical
contour correction are uniform over that set.
-/

@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace CLRT.Kummer

variable {v ε a S W T : ℝ}

private theorem vertical_bound (hv : 0 < v) (ha : 0 < a) (S : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s l : ℂ, ‖s+1/2‖ ≤ 1 → a ≤ l.re → ‖l‖ ≤ S →
      l.re^(s.re-1) * Real.exp (Real.pi * |s.im|) * v^s.re * ‖l - (l.re:ℂ)‖ ≤ C := by
  let V := closedBall (0:ℂ) S ∩ {l : ℂ | a ≤ l.re}
  have hV : IsCompact V := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const Complex.continuous_re)
  let f := fun p : ℂ × ℂ => p.1.re^(p.2.re-1) * Real.exp (Real.pi * |p.2.im|) *
    v^p.2.re * ‖p.1 - (p.1.re:ℂ)‖
  have hc : ContinuousOn f (V ×ˢ closedBall (0:ℂ) 2) := by
    intro p hp
    have h₁ : p.1.re ≠ 0 := (ha.trans_le hp.1.2).ne'
    apply ContinuousAt.continuousWithinAt
    unfold f
    refine ContinuousAt.mul (ContinuousAt.mul (ContinuousAt.mul ?_ (by fun_prop)) ?_) (by fun_prop)
    · exact ContinuousAt.rpow (by fun_prop) (by fun_prop) (Or.inl h₁)
    · exact ContinuousAt.rpow continuousAt_const (by fun_prop) (Or.inl hv.ne')
  obtain ⟨C,hC⟩ := (hV.prod (isCompact_closedBall _ _)).exists_bound_of_continuousOn hc
  refine ⟨max 1 C,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro s l hs hl hS
  refine (le_abs_self _).trans ((hC (l,s) ⟨⟨?_,hl⟩,?_⟩).trans (le_max_right _ _))
  · simpa only [mem_closedBall,dist_zero_right] using hS
  · simpa only [mem_closedBall,dist_zero_right] using Volterra.shift_norm hs


private theorem density_uniform (hv : 0 < v) (he : v*(1+Real.exp ε)<1)
    (ha : 0 < a) (S W : ℝ) (hT : 0 ≤ T) :
    ∃ D : ℝ, 0 < D ∧ ∀ {s l c : ℂ} {w : ℕ → ℂ}, ‖s+1/2‖ ≤ 1 → a ≤ l.re →
      ‖l‖ ≤ S → ‖l*c/2‖ ≤ T → (∀ m : ℕ, ‖w m‖ ≤ W*Real.exp (ε*m)) →
      ∀ z ∈ closedBall (0:ℂ) (v*‖l‖), ‖density s l c w z‖ ≤ D := by
  obtain ⟨H,hH,hh⟩ := Volterra.cpow_uniform ha S
  obtain ⟨ρ,hρ,K,hK,h⟩ := B_terms hv he (Real.sqrt_nonneg T) hH W ha
  have hu := (summable_geometric_of_lt_one hρ.1.le hρ.2).mul_left K
  refine ⟨K*(1-ρ)⁻¹,mul_pos hK (inv_pos.mpr (sub_pos.mpr hρ.2)),?_⟩
  intro s l c w hs hl hS hx hw z hz
  rw [mem_closedBall,dist_zero_right] at hz
  have hb (j : ℕ) := (h hs (hl.trans (Complex.re_le_norm _)) (hh s l hs hl hS)
    (hx.trans_eq (Real.sq_sqrt hT).symm) hw z hz j).1
  have ht := (Summable.of_norm_bounded hu hb).hasSum.norm_le_of_bounded hu.hasSum hb
  rwa [tsum_mul_left,tsum_geometric_of_lt_one hρ.1.le hρ.2] at ht


private theorem angular_vertical (hv : 0 < v) (he : v*(1+Real.exp ε)<1)
    (ha : 0 < a) (S W : ℝ) (hT : 0 ≤ T) :
    ∃ D : ℝ, 0 < D ∧ ∀ {s l c : ℂ} {w : ℕ → ℂ}, ‖s+1/2‖ ≤ 1 →
      -1 < s.re → s.re < 0 → a ≤ l.re →
      ‖l‖ ≤ S → ‖l*c/2‖ ≤ T → (∀ m : ℕ, ‖w m‖ ≤ W*Real.exp (ε*m)) →
      ∀ U : ℝ, ‖ray s l c w v U - transformed s l c w v U‖ ≤
        D * Real.exp (-(v*U*l.re)/2) := by
  obtain ⟨C,hC,hb⟩ := vertical_bound hv ha S
  obtain ⟨K,hK,h⟩ := density_uniform hv he ha S W hT
  refine ⟨C*K,mul_pos hC hK,?_⟩
  intro s l c w hs h₀ h₁ hl hS hT' hw U
  have hl' := ha.trans_le hl
  have hn : l ≠ 0 := by intro he'; simp [he'] at hl'
  have hz := (density_regular hv he hs hn c hw).1
  have hr := finitePart_contour h₀ h₁ hv hl' (U/2) hz (h hs hl hS hT' hw)
  rw [show -(U/2)*v*l.re = -(v*U*l.re)/2 by ring] at hr
  simp only [Complex.ofReal_div,Complex.ofReal_ofNat,← neg_div] at hr
  exact hr.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hb s l hs hl hS) hK.le) (Real.exp_pos _).le)


private theorem exponent_le {U M C : ℝ} {l : ℂ} (hU : 0 ≤ U)
    (hl : ‖l‖ ≤ S) (hM : 0 < M) (hC : M*Real.sqrt S ≤ C) :
    -((U:ℂ)/2*l).re*v + M*Real.sqrt ‖(U:ℂ)/2*l‖ ≤
      -(v*U*l.re)/2 + C*Real.sqrt U := by
  have h : ((U:ℂ)/2*l).re = U/2*l.re := by
    rw [← Complex.ofReal_ofNat,← Complex.ofReal_div,Complex.re_ofReal_mul]
  have hb : ‖(U:ℂ)/2*l‖ ≤ S*U := by
    rw [norm_mul,norm_div,Complex.norm_two,Complex.norm_of_nonneg hU,mul_comm S]
    exact mul_le_mul (by linarith) hl (norm_nonneg _) hU
  rw [h,show -(U/2*l.re)*v = -(v*U*l.re)/2 by ring]
  apply add_le_add le_rfl
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hb) hM.le).trans ?_
  rw [Real.sqrt_mul ((norm_nonneg _).trans hl),← mul_assoc]
  exact mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _)

/-- Appendix `sec:logproof`, `lem:angular`. The finite-part
angular transform with uniform exponential error. Both scale and
trial cutoff may be complex. The bound is simultaneous in U and
all admissible angular weights. See `density_regular` for convergence
including the first derivative on the closed disk. -/
theorem lemma_angular (hv : 0 < v) (he : v*(1+Real.exp ε)<1)
    (ha : 0 < a) (S : ℝ) (hW : 0 ≤ W) (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ {s l c : ℂ} {w : ℕ → ℂ}, ‖s+1/2‖ ≤ 1 →
      -1 < s.re → s.re < 0 → a ≤ l.re →
      ‖l‖ ≤ S → ‖l*c/2‖ ≤ T → (∀ m : ℕ, ‖w m‖ ≤ W*Real.exp (ε*m)) →
      ∀ U : ℝ, 0 ≤ U →
      ‖angularIntegral s l c w v U - transformed s l c w v U‖ ≤
        C * Real.exp (-(v*U*l.re)/2 + C*Real.sqrt U) := by
  obtain ⟨M,hM,hm⟩ := angular_ray hv he hW hT
  obtain ⟨D,hD,hd⟩ := angular_vertical hv he ha S W hT
  let C := M+D+M*Real.sqrt S
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro s l c w hs h₀ h₁ hl hS hx hw U hU
  have hn : l ≠ 0 := by
    intro h
    have h' := ha.trans_le hl
    simp [h] at h'
  have h₁' := hm hs h₀ h₁ hn hx hw U
  have h₂' := hd hs h₀ h₁ hl hS hx hw U
  have hc : M*Real.sqrt S ≤ C := le_add_of_nonneg_left (by positivity)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (ray s l c w v U) _).trans
    ((add_le_add h₁' h₂').trans ?_)
  refine le_trans (b := (M+D)*Real.exp (-(v*U*l.re)/2+C*Real.sqrt U)) ?_
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (Real.exp_pos _).le)
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (exponent_le hU hS hM hc)) hM.le)
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (le_add_of_nonneg_right (by positivity))) hD.le)

end CLRT.Kummer
