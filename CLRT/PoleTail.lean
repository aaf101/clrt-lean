module

public import CLRT.AngularKernelTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform Gaussian bound for the pole kernel

Appendix E uses a disk in κ = 1 − w. On a small disk in the angular
coordinate a/R we use the analytic second difference from Appendix C.
At larger angles we bound the two values directly. A fixed translation
of the reference signal absorbs the linear cross term.
-/

@[expose] public section
noncomputable section
open Set Filter Metric Topology

namespace CLRT.Scale

variable {k : ℕ}

private theorem pole_ratio (i : Fin k) {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ T : ℝ in atTop, ∀ (z : ℂ) (D : ℝ), 0 ≤ D → D ≤ T/2 →
      ‖(T:ℂ)^2 + 2*T*z‖ ≤ (T+C-D)^2 →
      ‖ratio k T z‖ ≤ (Real.exp C + 1) * Real.exp (-D/2) := by
  filter_upwards [(tendstoUniformlyOn_iff.mp (SphereLimit.displacement i C)) 1 one_pos,
    (tendsto_atTop_add_const_right atTop C tendsto_id).eventually (ratio_decay i),
    eventually_gt_atTop (0:ℝ)] with T hp he ht
  intro z D hd hd' hz
  have hu : 0 < T+C := by positivity
  have hv : ((T+C : ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  let v : ℂ := ((T:ℂ)^2 + 2*T*z - ↑(T+C)^2)/(2*↑(T+C))
  have hw : (↑(T+C):ℂ)^2 + 2*↑(T+C)*v = (T:ℂ)^2 + 2*T*z := by
    unfold v
    rw [mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hv)]
    ring
  simp only [id_eq] at he
  have hr := he v D hd (by linarith) (by rw [hw]; exact hz)
  have h₀ : (C:ℂ) ∈ closedBall 0 C := by
    rw [mem_closedBall_zero_iff,Complex.norm_real,Real.norm_of_nonneg hC]
  have hx := hp _ h₀
  rw [dist_eq_norm] at hx
  have hs := (abs_le.mp ((abs_norm_sub_norm_le _ _).trans hx.le)).1
  rw [Complex.norm_exp,Complex.ofReal_re,← Complex.ofReal_add] at hs
  have hh : ‖sphereEntire k (↑(T+C)^2) / sphereEntire k ((T:ℂ)^2)‖ ≤ Real.exp C + 1 := by
    linarith only [hs]
  have hn : sphereEntire k (↑(T+C)^2) ≠ 0 := by
    rw [← Complex.ofReal_pow,sphereEntire_real i (sq_nonneg _)]
    exact Complex.ofReal_ne_zero.mpr (sphereF_pos i (sq_nonneg _)).ne'
  refine le_trans ?_ (mul_le_mul hh hr (norm_nonneg _) (by positivity))
  rw [← norm_mul,ratio,ratio,hw,mul_comm (_ / _) (_ / _),div_mul_div_cancel₀ hn]


private theorem pole_pair (i : Fin k) {T B : ℝ} {U V W z : ℂ} (hz : z ≠ 0)
    (hb : ∀ w : ℂ, ‖w‖ ≤ 1/2 ∨ w = z ∨ w = -z →
      ‖ratio k T (U + V*w^2 + W*w*Complex.I)‖ ≤ B) :
    ‖(evenPair (ratio k T) U V W z - ratio k T U) / z^2‖ ≤ 8*B := by
  rcases le_total ‖z‖ (1/2) with h|h
  · exact pair_bound i le_rfl hz h (fun w hw => hb w (.inl hw))
  have h₀ : ‖ratio k T U‖ ≤ B := by simpa using hb 0 (.inl (by simp))
  have h₁ := hb z (.inr (.inl rfl))
  have h₂ := hb (-z) (.inr (.inr rfl))
  rw [neg_sq,mul_neg,neg_mul,← sub_eq_add_neg] at h₂
  have hp : ‖evenPair (ratio k T) U V W z‖ ≤ B := by
    rw [evenPair,norm_div,Complex.norm_ofNat]
    linarith only [(norm_add_le _ _).trans (add_le_add h₁ h₂)]
  rw [norm_div,norm_pow,div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hz))]
  refine (norm_sub_le _ _).trans ((add_le_add hp h₀).trans ?_)
  have hB := (norm_nonneg _).trans h₀
  linarith only [mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) h 2) hB]


private theorem pole_core {A : ℝ} (x : Alt) {κ w : ℂ} (hκ : ‖κ‖ ≤ 1/2)
    (hw : ‖w‖ ≤ 1/2 ∨ w = ↑(x.a/radius x) ∨ w = -↑(x.a/radius x)) :
    ‖w‖ ≤ 1 ∧ ‖(↑(A*radius x):ℂ)^2 * (κ + (1-κ)*w^2)‖ ≤
      (A*radius x)^2 - A^2*x.b^2/8 := by
  have hr := radius_pos x
  have hs : radius x ^ 2 = x.a^2+x.b^2 := Real.sq_sqrt (by positivity)
  have h₀ : x.b^2 ≤ radius x^2 := by rw [hs]; exact le_add_of_nonneg_left (sq_nonneg _)
  rcases hw with hw|hw
  · refine ⟨hw.trans (by norm_num),?_⟩
    have h₁ := (norm_sub_le 1 κ).trans (show ‖(1:ℂ)‖ + ‖κ‖ ≤ 3/2 by rw [norm_one]; linarith)
    have h₂ : ‖κ+(1-κ)*w^2‖ ≤ 7/8 := by
      apply (norm_add_le _ _).trans
      rw [norm_mul,norm_pow]
      linarith only [hκ,mul_le_mul h₁ (pow_le_pow_left₀ (norm_nonneg _) hw 2)
        (sq_nonneg _) (by norm_num)]
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    linarith only [mul_le_mul_of_nonneg_left h₂ (sq_nonneg (A*radius x)),
      mul_le_mul_of_nonneg_left h₀ (sq_nonneg A)]
  · have hw' : w^2 = (↑(x.a/radius x):ℂ)^2 := sq_eq_sq_iff_eq_or_eq_neg.mpr hw
    have hz : ‖(↑(x.a/radius x):ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real,Real.norm_of_nonneg (div_pos x.ha hr).le]
      exact (sq_le_sq₀ (div_pos x.ha hr).le zero_le_one).mp
        (by rw [one_pow]; exact (angle_mem x).2)
    refine ⟨by rcases hw with rfl|rfl; exact hz; rwa [norm_neg],?_⟩
    have he : (↑(A*radius x):ℂ)^2 * (κ + (1-κ)*w^2) =
        ↑(A^2*x.a^2) + κ * ↑(A^2*x.b^2) := by
      rw [hw']
      push_cast
      have hh : (radius x:ℂ)^2 = (x.a:ℂ)^2+(x.b:ℂ)^2 := by exact_mod_cast hs
      field_simp
      rw [hh]
      ring
    rw [he]
    apply (norm_add_le _ _).trans
    rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity),mul_pow,hs]
    linarith only [mul_le_mul_of_nonneg_right hκ (show 0 ≤ A^2*x.b^2 by positivity),
      mul_nonneg (sq_nonneg A) (sq_nonneg x.b)]


private theorem pole_room {A R b K τ : ℝ} (hτ : 0 < τ) (hA : 0 < A) (hR : 0 < R)
    (hK : 32*K ≤ A^2) (hb : b^2 ≤ R^2) (hρ : R/A ≤ 2/τ) :
    τ*b^2/128 ≤ (A*R)/2 ∧
    (A*R)^2 - A^2*b^2/8 + K*b^2 + 2*(A*R)*K*b ≤
      (A*R + 16*(K^2/τ) - τ*b^2/128)^2 := by
  have h₁ : τ*R ≤ 2*A := by
    linarith only [(div_le_div_iff₀ hA hτ).mp hρ]
  have h₂ : τ*R^2 ≤ 2*A*R := by
    linarith only [mul_le_mul_of_nonneg_right h₁ hR.le]
  have h₃ : R^2 * K^2 ≤ 2*(A*R)*(K^2/τ) := by
    rw [← mul_div_assoc,le_div_iff₀ hτ]
    linarith only [mul_le_mul_of_nonneg_right h₂ (sq_nonneg K)]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hb hτ.le,h₂,mul_pos hA hR]
  · linarith only [mul_le_mul_of_nonneg_right hK (sq_nonneg b),
      mul_le_mul_of_nonneg_right h₁ (mul_nonneg hA.le (sq_nonneg b)),h₃,
      sq_nonneg (A*b-16*R*K),sq_nonneg (16*(K^2/τ)-τ*b^2/128)]


private theorem pole_argument (A : ℝ) (hA : 0 < A) (x : Alt) (κ c r w : ℂ) :
    let T : ℂ := ↑(A*radius x)
    let d := (1-κ)*(A:ℂ)^2
    let g := r*A
    let u : ℂ := ↑(radius x/A)
    let y : ℂ := ↑(x.b/radius x)
    let U := -(d+c*y^2)*u/2
    let V := d*u/2
    let W := g*y*u
    T^2 + 2*T*(U+V*w^2+W*w*Complex.I) =
      T^2 * (κ+(1-κ)*w^2) - c*(x.b:ℂ)^2 + 2*T*r*x.b*w*Complex.I := by
  have hr := radius_pos x
  dsimp only
  push_cast
  field_simp
  ring

private theorem pole_arg_bound {A K : ℝ} (hA : 0 < A) (x : Alt) {κ c r w : ℂ}
    (hκ : ‖κ‖ ≤ 1/2) (hc : ‖c‖ ≤ K) (hr : ‖r‖ ≤ K)
    (hw : ‖w‖ ≤ 1/2 ∨ w = ↑(x.a/radius x) ∨ w = -↑(x.a/radius x)) :
    let T : ℝ := A*radius x
    let d := (1-κ)*(A:ℂ)^2
    let g := r*A
    let u : ℂ := ↑(radius x/A)
    let y : ℂ := ↑(x.b/radius x)
    let U := -(d+c*y^2)*u/2
    let V := d*u/2
    let W := g*y*u
    ‖(T:ℂ)^2 + 2*T*(U+V*w^2+W*w*Complex.I)‖ ≤
      T^2 - A^2*x.b^2/8 + K*x.b^2 + 2*T*K*x.b := by
  have hR := radius_pos x
  have hT := mul_pos hA hR
  obtain ⟨hw',hz⟩ := pole_core (A := A) x hκ hw
  dsimp only
  rw [pole_argument A hA]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hz ?_)) ?_)
  · rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg x.hb]
    exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)
  · simp only [norm_mul,Complex.norm_I,mul_one,Complex.norm_ofNat,Complex.norm_real,
      Real.norm_of_nonneg hT.le,Real.norm_of_nonneg x.hb]
    refine (mul_le_of_le_one_right (by have hb := x.hb; positivity) hw').trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hr (by positivity)) x.hb


/-- Appendix E, `sec:derivative`. Uniform Gaussian damping on the closed
half-radius disk in κ, for both choices of root and even for independent
bounded c and r. No lower bound on the first mean a is imposed. -/
theorem J_pole_bound (i : Fin k) {τ : ℝ} (hτ : 0 < τ) (K : ℝ) :
    ∃ B γ : ℝ, 0 < B ∧ 0 < γ ∧ ∀ᶠ A : ℝ in atTop, ∀ (κ c r : ℂ) (x : Alt),
      ‖κ‖ ≤ 1/2 → ‖c‖ ≤ K → ‖r‖ ≤ K → radius x/A ∈ Icc (1/(2*τ)) (2/τ) →
      ‖J i A (1-κ) c r x‖ ≤ B * Real.exp (-γ*x.b^2) := by
  let C := 16*(K^2/τ)
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨64*τ*(Real.exp C+1), τ/256, by positivity, by positivity, ?_⟩
  obtain ⟨L,hL⟩ := eventually_atTop.mp ((pole_ratio i hC).and
    ((SphereLimit.derivative_limit i).eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))))
  have ht : Tendsto (fun A : ℝ => A^2) atTop atTop := by
    simp only [sq]
    exact tendsto_id.atTop_mul_atTop₀ tendsto_id
  filter_upwards [(ht.atTop_mul_const (by positivity : 0 < 1/(2*τ))).eventually
    (eventually_ge_atTop L),ht.eventually (eventually_ge_atTop (32*K)),
    eventually_gt_atTop (0:ℝ)] with A hl hK hA
  intro κ c r x hκ hc hr hρ
  have hR := radius_pos x
  have hρ' := div_pos hR hA
  have h₀ : L ≤ A*radius x := hl.trans ((mul_le_mul_of_nonneg_left hρ.1
    (sq_nonneg A)).trans_eq (by field_simp))
  obtain ⟨he,hp⟩ := hL _ h₀
  have hb : x.b^2 ≤ radius x^2 := by
    rw [show radius x^2 = x.a^2+x.b^2 from Real.sq_sqrt (by positivity)]
    exact le_add_of_nonneg_left (sq_nonneg _)
  obtain ⟨hd,hu⟩ := pole_room hτ hA hR hK hb hρ.2
  let q := deriv (sphereF i) ((A*radius x)^2) * (2*(A*radius x)) / sphereF i ((A*radius x)^2)
  change 1/2 < q at hp
  have hq : 0 < q := by linarith
  have hk : (2/(radius x/A))/q ≤ 8*τ := by
    rw [div_right_comm]
    refine (div_le_div_of_nonneg_right
      ((div_le_iff₀ hq).mpr (by linarith : (2:ℝ) ≤ 4*q)) hρ'.le).trans ?_
    rw [div_le_iff₀ hρ']
    exact (le_of_eq (show (4:ℝ) = 8*τ*(1/(2*τ)) by field_simp; ring)).trans
      (mul_le_mul_of_nonneg_left hρ.1 (by positivity))
  let d := (1-κ)*(A:ℂ)^2
  let g := r*A
  have ha : (A:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA.ne'
  have hh := J_angular i hA c d g x
  dsimp only at hh
  rw [show d/(A:ℂ)^2 = 1-κ from mul_div_cancel_right₀ _ (pow_ne_zero _ ha),
      show g/A = r from mul_div_cancel_right₀ _ ha] at hh
  rw [hh,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (show 0 ≤ 2/(radius x/A)/q by positivity)]
  refine (mul_le_mul (d := 8 * ((Real.exp C+1)*Real.exp (-(τ*x.b^2/128)/2))) hk ?_
    (norm_nonneg _) (by positivity)).trans_eq ?_
  · refine pole_pair i (Complex.ofReal_ne_zero.mpr (div_pos x.ha hR).ne') ?_
    intro w hw
    exact he _ _ (by positivity) hd ((pole_arg_bound hA x hκ hc hr hw).trans hu)
  · rw [show -(τ*x.b^2/128)/2 = -(τ/256)*x.b^2 by ring]
    ring

end CLRT.Scale
