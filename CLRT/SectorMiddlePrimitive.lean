module

public import CLRT.SectorContourPrimitive
public import CLRT.SectorRoots
public import CLRT.SectorMiddleGeometry
import Mathlib.Tactic.FieldSimp

/-!
# Evaluating the primitive on the middle segments

The path avoids both branch points. Its lift to the conic therefore
has differentiable coordinates, including at each endpoint.
-/

@[expose] public section
noncomputable section
open Complex Set
namespace CLRT.Sector.Contour

private theorem slit_of_nonneg {u : ℂ} (hr : 0 ≤ u.re) (hu : u ≠ 0) :
    u ∈ slitPlane := by
  apply mem_slitPlane_iff.mpr
  exact or_iff_not_imp_right.mpr fun h =>
    lt_of_le_of_ne hr fun he => hu (Complex.ext he.symm (not_ne_iff.mp h))

variable {T : ℝ → ℂ} {t : ℝ} {v : ℂ}

private theorem middle_lift (hT : HasDerivAt T v t)
    (hi : (T t).im ≤ 0) (h₀ : T t ≠ 0) (h₁ : T t ≠ 1) :
    DifferentiableAt ℝ (fun s => low (T s)) t ∧
    DifferentiableAt ℝ (fun s => high (1-T s)) t ∧
    low (T t) ≠ 0 ∧ high (1-T t) ≠ 0 := by
  have hu := sub_ne_zero.mpr h₁.symm
  have hx : I * T t ∈ slitPlane :=
    slit_of_nonneg (by simpa using hi) (mul_ne_zero I_ne_zero h₀)
  have hy : -I * (1 - T t) ∈ slitPlane :=
    slit_of_nonneg (by simpa using hi) (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hu)
  refine ⟨?_,?_,?_,?_⟩
  · exact (((Complex.hasDerivAt_sqrt hx).comp t (hT.const_mul I)).const_mul
      (Complex.sqrt (-I))).differentiableAt
  · exact (((Complex.hasDerivAt_sqrt hy).comp t ((hT.const_sub 1).const_mul (-I))).const_mul
      (Complex.sqrt I)).differentiableAt
  · exact fun h => h₀ (by rw [← low_sq (T t),h]; norm_num)
  · exact fun h => hu (by rw [← high_sq (1 - T t),h]; norm_num)

private theorem low_deriv (hT : HasDerivAt T v t)
    (hx : DifferentiableAt ℝ (fun s => low (T s)) t) (hn : low (T t) ≠ 0) :
    HasDerivAt (fun s => low (T s)) (v / (2 * low (T t))) t := by
  have h := hx.hasDerivAt.pow 2
  have he : (fun s => low (T s)) ^ 2 = T := funext fun s => low_sq (T s)
  rw [he] at h
  have hd := h.unique hT
  norm_num at hd
  rw [show v / (2 * low (T t)) = deriv (fun s => low (T s)) t by
    rw [div_eq_iff (mul_ne_zero two_ne_zero hn),mul_comm]; exact hd.symm]
  exact hx.hasDerivAt

variable {n : ℕ} {g : ℂ → ℂ} {z w : ℂ} {P : ℂ → ℂ}

private theorem middle_deriv (hP : Primitive n g z w P)
    (hT : HasDerivAt T v t) (hi : (T t).im ≤ 0) (h₀ : T t ≠ 0) (h₁ : T t ≠ 1) :
    HasDerivAt (fun s => P (angle (low (T s)) (high (1-T s))))
      (v * middle n g z w (T t)) t := by
  obtain ⟨hx,hy,hxn,hyn⟩ := middle_lift hT hi h₀ h₁
  have hc (s : ℝ) : low (T s) ^ 2 + high (1 - T s) ^ 2 = 1 := by
    rw [low_sq,high_sq,add_sub_cancel]
  have hs := chart_slit (hc t) (low_sign hi).2 (high_sign (by simpa using hi)).1
  have h := hP.derivX (X := fun s => low (T s)) (Y := fun s => high (1-T s))
    hc hs (low_deriv hT hx hxn) hy hyn
  have he : weight n g z w (low (T t)) (high (1-T t)) *
      (v / (2 * low (T t)) / high (1-T t)) = v * middle n g z w (T t) := by
    rw [weight,middle,low_sq,high_sq,pow_succ _ (n+1)]
    field_simp
  rw [he] at h
  exact h

private theorem middle_cont (hg : Differentiable ℂ g) (z w : ℂ) (n : ℕ)
    (hT : HasDerivAt T v t) (hi : (T t).im ≤ 0) (h₀ : T t ≠ 0) (h₁ : T t ≠ 1) :
    ContinuousAt (fun s => v * middle n g z w (T s)) t := by
  obtain ⟨hx,hy,hxn,_⟩ := middle_lift hT hi h₀ h₁
  have he : ContinuousAt (fun s => cexp (-(z^2)*T s/2)) t :=
    ((hT.continuousAt.const_mul _).div_const _).cexp
  have hf : ContinuousAt (fun s => g (w^2*(1-T s))) t :=
    hg.continuous.continuousAt.comp (f := fun s => w^2*(1-T s))
      ((hT.const_sub 1).continuousAt.const_mul _)
  exact (((he.mul (hy.continuousAt.pow _)).mul hf).div
    (hx.continuousAt.const_mul _) (mul_ne_zero two_ne_zero hxn)).const_mul v

/-- Each straight segment in the proof of `eq:continuation-sectors` contributes
a difference of the same primitive in the logarithmic coordinate on the conic. -/
theorem middle_line {d a b : ℂ}
    (hg : Differentiable ℂ g) (hP : Primitive n g z w P) (hd : ‖d‖ = 1/4)
    (hi : d.im ≤ 0) (hab : middleEdge d a b) :
    line (middle n g z w) a b =
      P (angle (low b) (high (1-b))) - P (angle (low a) (high (1-a))) := by
  let T (t : ℝ) := a + t * (b-a)
  let F (t : ℝ) := P (angle (low (T t)) (high (1 - T t)))
  have hT (t : ℝ) : HasDerivAt T (b-a) t := by
    have h := (((hasDerivAt_id' t).ofReal_comp).mul_const (b-a)).const_add a
    rw [ofReal_one,one_mul] at h
    exact h
  have h₀ : F 0 = P (angle (low a) (high (1-a))) := by simp [F,T]
  have h₁ : F 1 = P (angle (low b) (high (1-b))) := by simp [F,T]
  rw [line,← h₀,← h₁]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F)
  · rw [uIcc_of_le zero_le_one]
    intro t ht
    obtain ⟨him,hne,hone⟩ := middle_geometry hd hi hab ht
    exact middle_deriv hP (hT t) him hne hone
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    intro t ht
    obtain ⟨him,hne,hone⟩ := middle_geometry hd hi hab ht
    exact (middle_cont hg z w n (hT t) him hne hone).continuousWithinAt

end CLRT.Sector.Contour
