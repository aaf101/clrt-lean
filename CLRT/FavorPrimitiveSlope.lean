module

public import CLRT.FavorDefs
public import CLRT.ReserveComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform estimates for the angular primitive integrand in `sec:angular`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
namespace CLRT.Favor
open Real

variable {n : ℕ} {a B d r x z D : ℝ}

/-- `sec:angular`. Hyperbolic sine changes by a bounded factor under
bounded additive perturbations no larger than the initial argument. -/
theorem sinh_compare {s t E : ℝ} (ht : 0 ≤ t) (h : t ≤ s) (he : t ≤ E) :
    sinh (s+t) ≤ 2*exp E*sinh s := by
  have h₀ := sinh_nonneg_iff.mpr (sub_nonneg.mpr h)
  have h₁ := sinh_nonneg_iff.mpr (ht.trans h)
  have h₂ : cosh t ≤ exp E := by
    rw [cosh_eq]
    linarith only [exp_le_exp.mpr he,exp_le_exp.mpr ((neg_le_self ht).trans he)]
  rw [sinh_add]
  rw [sinh_sub] at h₀
  linarith only [h₀,mul_le_mul_of_nonneg_left h₂ h₁]


/-- `sec:angular`. A common parameter range for upper and lower
bounds on the primitive. -/
structure Range (a B d r z D : ℝ) : Prop where
  positive : 0 < a
  base : 18 ≤ B
  small : a ≤ B
  band : d ∈ Icc (1:ℝ) 2
  target : 0 < z
  slack : 0 < D
  perturb : |r-z| ≤ D/B
  cap : 2*((D+2*z)/B) ≤ z

theorem primitive_range (hz : 0 < z) (hD : 0 < D) (ha : 0 < a)
    (hB : 18 + 2*(D+2*z)/z ≤ B) (haB : a^2 ≤ 18*B)
    (hd : d ∈ Icc (1:ℝ) 2) (hr : |r-z| ≤ D/B) : Range a B d r z D := by
  have h : 18 ≤ B := (le_add_of_nonneg_right (by positivity)).trans hB
  have hp : 0 < B := by linarith
  refine ⟨ha,h,by nlinarith,hd,hz,hD,hr,?_⟩
  rw [← mul_div_assoc,div_le_iff₀ hp]
  linarith only [(div_le_iff₀ hz).mp (show 2*(D+2*z)/z ≤ B by linarith)]


theorem Range.bpos (h : Range a B d r z D) : 0 < B := by linarith [h.base]

theorem Range.rpos (h : Range a B d r z D) : 0 < r := by
  have hh := div_le_div_of_nonneg_right (show D ≤ D+2*z by linarith [h.target]) h.bpos.le
  linarith only [hh,(abs_le.mp h.perturb).1,h.cap,h.target]

private theorem Range.shift (h : Range a B d r z D) :
    let E := D+2*z
    let δ := a*(E/B)
    0 ≤ δ ∧ 2*δ ≤ a*z ∧ δ ≤ E := by
  intro E δ
  have ha := h.positive
  have hb := h.bpos
  have hE : 0 < E := add_pos h.slack (mul_pos (by norm_num) h.target)
  refine ⟨by unfold δ; positivity,?_,?_⟩
  · unfold δ E
    linarith only [mul_le_mul_of_nonneg_left h.cap ha.le]
  · unfold δ
    rw [← mul_div_assoc,div_le_iff₀ hb]
    linarith only [mul_le_mul_of_nonneg_right h.small hE.le]


private theorem Range.sinh_upper (h : Range a B d r z D) (hx : x ∈ Icc (-1:ℝ) 1) :
    |sinh (a*r*x)| ≤ 2*exp (D+2*z)*sinh (a*z) := by
  obtain ⟨hδ,h₁,h₂⟩ := h.shift
  refine le_trans ?_ (sinh_compare hδ (by linarith only [hδ,h₁] :
    a*((D+2*z)/B) ≤ a*z) h₂)
  rw [Real.abs_sinh, Real.sinh_le_sinh,abs_mul,abs_of_pos (mul_pos h.positive h.rpos)]
  refine (mul_le_of_le_one_right (mul_pos h.positive h.rpos).le
    (abs_le.mpr hx)).trans ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ h.positive.le
  linarith only [(abs_le.mp h.perturb).2,div_le_div_of_nonneg_right
    (show D ≤ D+2*z by linarith [h.target]) h.bpos.le]


private theorem Range.sinh_lower (h : Range a B d r z D) (hx : x ∈ Icc (1-2/B) 1) :
    sinh (a*z) ≤ 2*exp (D+2*z)*sinh (a*r*x) := by
  have hb := h.bpos
  have hD := h.slack
  have h₀ : 0 ≤ x := le_trans
    (sub_nonneg.mpr ((div_le_iff₀ hb).mpr (by linarith [h.base]))) hx.1
  have he : z ≤ r*x + (D+2*z)/B := by
    have hl : z - D/B ≤ r := by linarith only [(abs_le.mp h.perturb).1]
    rw [add_div,mul_comm 2 z,mul_div_assoc]
    linarith only [mul_le_mul_of_nonneg_right hl h₀,
      mul_le_mul_of_nonneg_left hx.1 h.target.le,
      mul_le_mul_of_nonneg_left hx.2 (show 0 ≤ D/B by positivity)]
  have hle : a*z ≤ a*r*x + a*((D+2*z)/B) := by
    linarith only [mul_le_mul_of_nonneg_left he h.positive.le]
  obtain ⟨hδ,h₁,h₂⟩ := h.shift
  exact (sinh_le_sinh.mpr hle).trans (sinh_compare hδ (by linarith only [hle,h₁]) h₂)


private theorem sphereF_upper (n : ℕ) (h : Range a B d r z D) (haB : a^2 ≤ 18*B)
    (hx : x ∈ Icc (-1:ℝ) 1) :
    sphereF (0:Fin (n+3)) (a^2*d*(1-x^2)) ≤ exp (36+B/2*(1-x)) := by
  have h₀ : 0 ≤ 1-x^2 := by nlinarith [hx.1,hx.2]
  have hd : 0 < d := zero_lt_one.trans_le h.band.1
  have hb := h.bpos
  have h₁ : 0 ≤ 1-x := sub_nonneg.mpr hx.2
  have hs : a^2*d*(1-x^2) ≤ 72*(B*(1-x)) := by
    calc
      _ ≤ 18*B*2*(2*(1-x)) := mul_le_mul (mul_le_mul haB h.band.2 hd.le
        (by positivity)) (by nlinarith [sq_nonneg (x-1)]) h₀ (by positivity)
      _ = _ := by ring
  have hu : √(a^2*d*(1-x^2)) ≤ √0 + (36+B/2*(1-x)) := by
    rw [Real.sqrt_zero,Real.sqrt_le_iff]
    exact ⟨by positivity,by linarith only [hs,sq_nonneg (36-B/2*(1-x))]⟩
  have he : sphereF (0:Fin (n+3)) 0 = 1 := by simp [sphereF]
  exact (Reserve.sphereF_shift 0 le_rfl (by positivity) (by positivity) hu).trans_eq
    (by rw [he,one_mul])


theorem slope_upper (n : ℕ) (h : Range a B d r z D) (haB : a^2 ≤ 18*B)
    (hx : x ∈ Icc (-1:ℝ) 1) :
    |exp (B*x) * slope n a d r x| ≤
      (4*exp (D+2*z)*exp 36) * (a*sinh (a*z)) * exp (B-B/2*(1-x)) := by
  have ha := h.positive
  have hd : 0 < d := zero_lt_one.trans_le h.band.1
  have hs : √d ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith [h.band.2]⟩
  have hu : 0 ≤ 1-x^2 := by nlinarith [hx.1,hx.2]
  have hf := sphereF_pos (0:Fin (n+3)) (show 0 ≤ a^2*d*(1-x^2) by positivity)
  have h₁ := (div_le_self hf.le (show 1 ≤ (n:ℝ)+1 by simp)).trans
    (sphereF_upper n h haB hx)
  rw [slope,abs_mul,abs_of_pos (exp_pos _),abs_mul,abs_of_pos (div_pos hf (by positivity)),
    abs_mul,abs_of_pos (mul_pos ha (sqrt_pos_of_pos hd))]
  have hz := sinh_pos_iff.mpr (mul_pos ha h.target)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul (mul_le_mul_of_nonneg_left hs ha.le) (h.sinh_upper hx)
      (abs_nonneg _) (by positivity)) h₁ (by positivity) (by positivity))
    (exp_pos _).le).trans_eq ?_
  rw [Real.exp_add 36,show B-B/2*(1-x) = B*x+B/2*(1-x) by ring,Real.exp_add (B*x)]
  ring


theorem slope_lower (n : ℕ) (h : Range a B d r z D) (hx : x ∈ Icc (1-2/B) 1) :
    (exp (-2) / (2 * exp (D+2*z) * ((n:ℝ)+1))) * (a*sinh (a*z)) * exp B ≤
      exp (B*x) * slope n a d r x := by
  have ha := h.positive
  have hb := h.bpos
  have hd : 0 < d := zero_lt_one.trans_le h.band.1
  have hx' : B-2 ≤ B*x := by
    have hu := mul_le_mul_of_nonneg_left hx.1 hb.le
    rw [mul_sub,mul_div_cancel₀ _ hb.ne'] at hu
    simpa using hu
  have h₀ : 0 ≤ x := nonneg_of_mul_nonneg_right (by linarith [h.base] : 0 ≤ B*x) hb
  have hu : 0 ≤ 1-x^2 := by nlinarith [hx.2]
  have hf : 1 ≤ sphereF (0:Fin (n+3)) (a^2*d*(1-x^2)) := by
    have he : sphereF (0:Fin (n+3)) 0 = 1 := by simp [sphereF]
    exact he.symm.trans_le (sphereF_monotone _ (by positivity))
  have h₁ := (div_le_iff₀' (by positivity : 0 < 2 * exp (D+2*z))).mpr (h.sinh_lower hx)
  have hz := sinh_pos_iff.mpr (mul_pos ha h.target)
  have hs := sinh_nonneg_iff.mpr (mul_nonneg (mul_pos ha h.rpos).le h₀)
  rw [slope]
  refine le_trans ?_ (mul_le_mul (exp_le_exp.mpr hx') (mul_le_mul
    (mul_le_mul (le_mul_of_one_le_right ha.le (Real.one_le_sqrt.mpr h.band.1)) h₁
      (by positivity) (by positivity)) (div_le_div_of_nonneg_right hf
        (by positivity : 0 ≤ (n:ℝ)+1)) (by positivity) (by positivity))
      (by positivity) (exp_pos _).le)
  rw [sub_eq_add_neg B 2, Real.exp_add B]
  exact le_of_eq (by field_simp)

end CLRT.Favor
