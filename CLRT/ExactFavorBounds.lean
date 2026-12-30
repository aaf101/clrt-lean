module

public import CLRT.ExactFavorDefs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform bounds and comparability of the tangent field in `sec:angular`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff
namespace CLRT.ExactFavor
open Real

open Favor
variable {x y a b B r t z : ℝ} {n ν J : ℕ}

private theorem compare_one (ht : 2 ≤ t) (hx : x ∈ Icc (-1:ℝ) 1) :
    scale t + P 1 t x ≤ envelope 1 t x ∧ envelope 1 t x ≤ scale t + 4 * P 1 t x := by
  have hd := width_pos ht hx
  have hs := (scale_mem ht).1
  have he : ridge t x = h 1 t x + 1 := by rw [ridge,h];ring
  have hh := h_one ht hx
  have hp := zero_lt_one.trans_le hh
  rw [P,envelope,he]
  constructor
  · have h₁ : 1 / (width t x * (h 1 t x + 1)^2) ≤ 1 / (width t x * h 1 t x ^ 2) := by
      gcongr;linarith
    have h₂ : scale t / (width t x ^ 2 * (h 1 t x + 1)) ≤
        scale t / (width t x ^ 2 * h 1 t x) := by gcongr;linarith
    linarith only [mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hs.le]
  · have h₁ : 1 / (width t x * h 1 t x ^ 2) ≤
        4 * (1 / (width t x * (h 1 t x + 1)^2)) := by
      field_simp; nlinarith
    have h₂ : scale t / (width t x ^ 2 * h 1 t x) ≤
        4 * (scale t / (width t x ^ 2 * (h 1 t x+1))) := by
      field_simp; linarith
    linarith only [mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hs.le]


theorem envelope_mem (n : ℕ) (ht : 2 ≤ t) (hx : x ∈ Icc (-1:ℝ) 1) :
    envelope n t x ∈ Ioc (0:ℝ) 9 := by
  have hr := P_mem n ht hx
  rcases n with _|_|n
  · exact ⟨hr.1,hr.2.trans (by norm_num)⟩
  · obtain ⟨h₁,h₂⟩ := compare_one ht hx
    constructor <;> linarith [hr.1,hr.2,(scale_mem ht).1,(scale_mem ht).2]
  · exact ⟨hr.1,hr.2.trans (by norm_num)⟩


/-- Pointwise profile comparability from `sec:angular`. -/
theorem envelope_compare (n : ℕ) {N u : Fin (n+2) → ℝ} (ht : 2 ≤ t)
    (hN : colSq N = 1) (hu : colSq u = 1) :
    envelope n t (N 0) ≤ 32*(1+t*√(colSq (N-u)))^6*envelope n t (u 0) := by
  let Q := (1+t*√(colSq (N-u)))^6
  have ht' : 0 < t := by linarith
  have hq : 1 ≤ Q := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  have hp := P_compare n ht hN hu
  have hi := mul_nonneg (zero_le_one.trans hq) (P_mem n ht (first_mem hu)).1.le
  change envelope n t _ ≤ 32*Q*envelope n t _
  change P n t _ ≤ 8*Q*P n t _ at hp
  rcases n with _|_|n
  · rw [envelope,envelope];linarith only [hp,hi]
  · obtain ⟨hl,_⟩ := compare_one ht (first_mem hu)
    obtain ⟨_,hb⟩ := compare_one ht (first_mem hN)
    linarith only [hb,hp,mul_le_mul_of_nonneg_left hl (zero_le_one.trans hq),
      le_mul_of_one_le_left (scale_mem ht).1.le hq,(scale_mem ht).1]
  · rw [envelope,envelope];linarith only [hp,hi]


/-- All three prescribed rates in the preferred direction in `sec:angular`. -/
theorem envelope_axis (n : ℕ) (ht : 2 ≤ t) (hl : 1 ≤ Real.log t) :
    envelope n t 1 ∈ Icc (axisRate n t/5) (9*axisRate n t) := by
  obtain ⟨h₁,h₂⟩ := P_axis n ht hl
  rcases n with _|_|n
  · rw [envelope];exact ⟨h₁,by linarith⟩
  · obtain ⟨ha,hb⟩ := compare_one ht (show (1:ℝ) ∈ Icc (-1:ℝ) 1 by norm_num)
    have hc : scale t ≤ axisRate 1 t := by
      simp only [scale,axisRate,one_ne_zero,ite_false,ite_true]
      apply one_div_le_one_div_of_le (zero_lt_one.trans_le hl)
      nlinarith [Real.log_le_sub_one_of_pos (show 0<t by linarith)]
    constructor <;> linarith [(scale_mem ht).1]
  · rw [envelope];exact ⟨h₁,by linarith⟩


/-- Exact squared field for the logarithmic auxiliary function in `sec:angular`. -/
theorem G_sq_one (ht : 2 ≤ t) (hx : x ∈ Icc (-1:ℝ) 1) :
    G 1 t x ^ 2 * (1-x^2) =
      4*scale t*(1-x^2)*x^2/(width t x^2*h 1 t x^2) := by
  have hd := width_pos ht hx
  have hh := zero_lt_one.trans_le (h_one ht hx)
  have hp : 0 < t := by linarith
  rw [G,g,scale]
  field_simp

  ring

theorem G_sq (n : ℕ) (ht : 2 ≤ t) (hx : x ∈ Icc (-1:ℝ) 1) :
    G n t x ^ 2 * (1-x^2) ≤ 4*envelope n t x := by
  have hd := width_pos ht hx
  have hs := (scale_mem ht).1
  have hr := sub_nonneg.mpr (sq_le hx)
  have hg := g_sq n ht hx
  rcases n with _|_|n
  · have hh := (h_zero ht hx).1
    have hp := (by norm_num : (0:ℝ) < 1/2).trans_le hh
    rw [G,envelope,div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    refine hg.trans ?_
    nlinarith only [mul_le_mul_of_nonneg_left
      (show 1 ≤ 4*h 0 t x^2 by nlinarith) (P_mem 0 ht hx).1.le]
  · have hh := zero_lt_one.trans_le (h_one ht hx)
    rw [G_sq_one ht hx,envelope]
    have he : (1-x^2)*x^2 ≤ width t x :=
      (mul_le_of_le_one_right hr (sq_le hx)).trans (residual_le_width ht x)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (show 1/(width t x*h 1 t x^2) ≤ _ from
        (le_add_of_nonneg_left zero_le_one).trans
          (le_add_of_nonneg_right (by positivity))) hs.le) (by norm_num))
    field_simp
    simpa only [mul_comm] using he
  · rw [G,envelope];linarith [(P_mem (n+2) ht hx).1]


theorem field_tangent (n : ℕ) (t : ℝ) {N : Fin (n+2) → ℝ} (hN : colSq N = 1) :
    colDot (field n (G n t) N) N = 0 := by
  have he : axis n - N 0 • N = fitColumn (axis n) N 1 (-(N 0)) := by
    ext i; simp [fitColumn,sub_eq_add_neg]
  have h₁ : colDot (axis n) N = N 0 := by simp [colDot,axis,Pi.single_apply]
  rw [field,he]
  unfold colDot
  simp only [fitColumn,Pi.smul_apply,smul_eq_mul,one_mul,mul_assoc,add_mul,
    ← Finset.mul_sum,Finset.sum_add_distrib]
  simp only [colDot] at h₁
  simp only [colSq,sq] at hN
  simp [h₁,hN]

private theorem div_zero (ht : 2 ≤ t) (hx : x ∈ Icc (-1:ℝ) 1) :
    t^2*envelope 0 t x/2 - 12 ≤ t*negDiv 0 (G 0 t) x := by
  have hp : 0 < t := by linarith
  obtain ⟨ha,hb⟩ := h_zero ht hx
  have hh := (by norm_num : (0:ℝ) < 1/2).trans_le ha
  have he : negDiv 0 (deriv (h 0 t)) x = t*negDiv 0 (g 0 t) x := by
    rw [(laplacian ht hx).1,negDiv_zero ht hx,mul_comm (scale t)]
  have hq := mul_le_mul_of_nonneg_left (negDiv_lower 0 ht hx) hp.le
  rw [mul_sub,mul_div_cancel₀ _ hp.ne',Nat.cast_zero] at hq
  rw [divergence 0 zero_le_one ht hx,he,envelope]
  refine le_add_of_nonneg_of_le
    (mul_nonneg (by positivity) (sub_nonneg.mpr (sq_le hx))) ?_
  rw [le_div_iff₀ hh]
  linarith only [hq,ha,mul_le_mul_of_nonneg_left hb
    (mul_nonneg (sq_nonneg t) (P_mem 0 ht hx).1.le)]


private theorem div_one_expansion (ht : 2 ≤ t) (hx : x ∈ Icc (-1:ℝ) 1) :
    t*negDiv 1 (G 1 t) x =
      4*x^2*scale t/(width t x^2*h 1 t x) +
      4*x^2*(1-x^2)/(width t x^2*h 1 t x^2) - 2*(1-x^2)/(width t x*h 1 t x) := by
  have hd := width_pos ht hx
  have hh := zero_lt_one.trans_le (h_one ht hx)
  have hp : 0 < t := by linarith
  rw [divergence 1 le_rfl ht hx,(laplacian ht hx).2,mul_assoc (t^2),G_sq_one ht hx,scale]
  field_simp
  ring


private theorem div_one (ht : 2 ≤ t) (hx : x ∈ Icc (-1:ℝ) 1) :
    t^2*envelope 1 t x/2 - 16 ≤ t*negDiv 1 (G 1 t) x := by
  have hd := width_pos ht hx
  have hh := h_one ht hx
  have hh' := zero_lt_one.trans_le hh
  have hp : 0 < t := by linarith
  have hs := (scale_mem ht).1
  have hr := sub_nonneg.mpr (sq_le hx)
  have hc : h 1 t x ≤ ridge t x := by rw [h,ridge];linarith
  have h₁ : 2*x^2*scale t/(width t x^2*ridge t x) ≤
      2*x^2*scale t/(width t x^2*h 1 t x) := by gcongr
  have h₂ : 2*x^2*(1-x^2)/(width t x^2*ridge t x^2) ≤
      2*x^2*(1-x^2)/(width t x^2*h 1 t x^2) := by gcongr
  have h₃ : (1-x^2)/(width t x*h 1 t x) ≤ 1 :=
    (div_le_one (by positivity)).mpr
      ((residual_le_width ht x).trans (le_mul_of_one_le_right hd.le hh))
  have h₄ : 0 ≤ (1-x^2)/(width t x*ridge t x) := by
    have h' := hh'.trans_le hc
    positivity
  have he := mul_le_mul_of_nonneg_left (compare_one ht hx).2 (sq_nonneg t)
  have hn : t^2*scale t = 1 := by rw [scale]; field_simp
  have hq := mul_le_mul_of_nonneg_left (negDiv_lower 1 ht hx) hp.le
  rw [mul_sub,mul_div_cancel₀ _ hp.ne',Nat.cast_one,negDiv_one ht hx] at hq
  rw [div_one_expansion ht hx]
  simp only [div_eq_mul_inv] at h₁ h₂ h₃ h₄ hq ⊢
  linarith only [h₁,h₂,h₃,h₄,hq,hn,he]


/-- Identity and lower bound for ν≥3 in `sec:angular`. -/
theorem div_high (n : ℕ) (ht : 2 ≤ t) (hx : x ∈ Icc (-1:ℝ) 1) :
    negDiv (n+2) (G (n+2) t) x = t*envelope (n+2) t x *
      (((n:ℝ)+4)*x^2-1-2*x^2*(1-x^2)/width t x) ∧
    ((n:ℝ)+1)*t*envelope (n+2) t x - ((n:ℝ)+2)/t ≤ negDiv (n+2) (G (n+2) t) x := by
  have hd := width_pos ht hx
  have hp : 0 < t := by linarith
  have hs := (scale_mem ht).1
  have he : t*(t*envelope (n+2) t x) = 1/width t x := by
    rw [envelope,P,scale];field_simp
  rw [show G (n+2) t = g (n+2) t from rfl]
  constructor
  · apply mul_left_cancel₀ hp.ne'
    rw [negDiv_high n ht hx,← mul_assoc,he]
    field_simp
    unfold width;ring
  · apply le_of_mul_le_mul_left _ hp
    rw [mul_sub,mul_div_cancel₀ _ hp.ne',negDiv_high n ht hx]
    rw [show t*(((n:ℝ)+1)*t*envelope (n+2) t x) = ((n:ℝ)+1)*(t*(t*envelope (n+2) t x)) by ring,he]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left (residual_le_width ht x)
      (show 0 ≤ ((n:ℝ)+2)*width t x by positivity),
      mul_nonneg (sq_nonneg x) hs.le]


/-- The simultaneous field, size and divergence bounds in `sec:angular` for the
particular logarithmic fields in dimensions two and three, and rational field above. -/
theorem field_bounds (n : ℕ) (ht : 2 ≤ t) {N : Fin (n+2) → ℝ} (hN : colSq N = 1) :
    0 < envelope n t (N 0) ∧ colSq (field n (G n t) N) ≤ 4*envelope n t (N 0) ∧
    4*envelope n t (N 0) ≤ 36 ∧
    t*envelope n t (N 0)/2 - ((n:ℝ)+16)/t ≤ negDiv n (G n t) (N 0) := by
  have hx := first_mem hN
  have hp : 0 < t := by linarith
  obtain ⟨ha,hb⟩ := envelope_mem n ht hx
  refine ⟨ha,(field_identity n hN _).trans_le (G_sq n ht hx),by linarith,?_⟩
  apply le_of_mul_le_mul_left _ hp
  rw [mul_sub,mul_div_cancel₀ _ hp.ne']
  rcases n with _|_|n
  · push_cast;linarith only [div_zero ht hx]
  · push_cast;linarith only [div_one ht hx]
  · have he := mul_le_mul_of_nonneg_left (div_high n ht hx).2 hp.le
    rw [mul_sub,mul_div_cancel₀ _ hp.ne'] at he
    push_cast
    linarith only [he,mul_pos (sq_pos_of_pos hp) ha,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (mul_pos (sq_pos_of_pos hp) ha).le]

end CLRT.ExactFavor
