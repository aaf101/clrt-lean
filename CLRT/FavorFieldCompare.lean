module

public import CLRT.FavorFieldBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Comparability and behavior at the preferred direction for the tangent field in `sec:angular`. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace CLRT.Favor
open Real

variable {n k : ℕ} {x y t a b d w h : ℝ}

variable {N u : Fin (n+2) → ℝ} {R : ℝ}

theorem first_mem (hN : colSq N = 1) : N 0 ∈ Icc (-1:ℝ) 1 := by
  have h₀ : N 0 ^ 2 ≤ colSq N := Finset.single_le_sum (f:=fun i => N i ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  constructor <;> nlinarith

theorem field_identity (n : ℕ) {N : Fin (n+2) → ℝ} (hN : colSq N = 1)
    (f : ℝ → ℝ) : colSq (field n f N) = f (N 0)^2*(1-(N 0)^2) := by
  have he : axis n - N 0 • N = fitColumn (axis n) N 1 (-(N 0)) := by
    ext i
    simp [fitColumn,sub_eq_add_neg]
  have h₀ : colSq (axis n) = 1 := by simp [colSq,axis,Pi.single_apply]
  have h₁ : colDot (axis n) N = N 0 := by simp [colDot,axis,Pi.single_apply]
  rw [field,colSq_smul,he,fitColumn_sq,hN,h₀,h₁]
  ring

theorem field_sq (n : ℕ) {N : Fin (n+2) → ℝ} (ht : 2 ≤ t) (hN : colSq N = 1) :
    colSq (field n (g n t) N) ≤ P n t (N 0) := by
  rw [field_identity n hN]
  exact g_sq n ht (first_mem hN)

private theorem residual_compare (hN : colSq N = 1) (hu : colSq u = 1) :
    1-(u 0)^2 ≤ 2*(1-(N 0)^2)+2*colSq (N-u) := by
  have he (v : Fin (n+2) → ℝ) (hv : colSq v = 1) :
      1-(v 0)^2 = ∑ i : Fin (n+1), v i.succ^2 := by
    unfold colSq at hv
    rw [Fin.sum_univ_succ] at hv
    linarith
  rw [he N hN,he u hu]
  have h : (∑ i : Fin (n+1), (N-u) i.succ^2) ≤ colSq (N-u) := by
    unfold colSq
    rw [Fin.sum_univ_succ (fun i : Fin (n+2) => (N-u) i ^ 2)]
    exact le_add_of_nonneg_left (sq_nonneg _)
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by norm_num)))
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ => by
    simp only [Pi.sub_apply];nlinarith [sq_nonneg (u i.succ-2*N i.succ)])

private theorem width_compare (ht : 2 ≤ t) (hN : colSq N = 1) (hu : colSq u = 1) :
    width t (u 0) ≤ 2*(1+t*√(colSq (N-u)))^2 * width t (N 0) := by
  have ht' : 0 < t := by linarith
  have hn : 0 ≤ colSq (N-u) := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have he : t^2*colSq (N-u)*scale t = colSq (N-u) := by
    rw [scale];field_simp
  have hi := mul_le_mul_of_nonneg_left (width_ge t (first_mem hN))
    (show 0 ≤ t^2*colSq (N-u) by positivity)
  rw [he] at hi
  have hd := width_pos ht (first_mem hN)
  have hs := (scale_mem ht).1
  have hr := residual_compare hN hu
  have h₁ : 1+t^2*colSq (N-u) ≤ (1+t*√(colSq (N-u)))^2 := by
    rw [add_sq,mul_pow,sq_sqrt hn]
    linarith [show 0 ≤ 2*1*(t*√(colSq (N-u))) by positivity]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 2)) hd.le)
  linarith only [hi,hr,hs,
    show width t (u 0) = 1-(u 0)^2+scale t from rfl,
    show width t (N 0) = 1-(N 0)^2+scale t from rfl]


private theorem ridge_compare (ht : 2 ≤ t) (hx : x ∈ Icc (-1:ℝ) 1)
    (hy : y ∈ Icc (-1:ℝ) 1) (hR : 1 ≤ R) (hw : width t x ≤ R*width t y) :
    ridge t y ≤ R*ridge t x := by
  have hp := (width_pos ht hx)
  have hq := (width_pos ht hy)
  have hm := Real.log_le_sub_one_of_pos (div_pos hp hq)
  rw [Real.log_div hp.ne' hq.ne'] at hm
  have hk := (div_le_iff₀ hq).mpr hw
  have h₁ := mul_le_mul_of_nonneg_left (ridge_ge ht hx) (sub_nonneg.mpr hR)
  unfold ridge at h₁ ⊢
  linarith only [hm,hk,h₁]

private theorem ratio (h₀ : 0 ≤ a) (hp : 0 < x) (hq : 0 < y) (h : y ≤ R*x) :
    a/x ≤ R*(a/y) := by
  rw [← mul_div_assoc,div_le_div_iff₀ hp hq,mul_assoc]
  exact (mul_le_mul_of_nonneg_left h h₀).trans_eq (by ring)

private theorem P_compare_aux (n : ℕ) (ht : 2 ≤ t) (hx : x ∈ Icc (-1:ℝ) 1)
    (hy : y ∈ Icc (-1:ℝ) 1) (hR : 1 ≤ R)
    (hw : width t x ≤ R*width t y) (hw' : width t y ≤ R*width t x) :
    P n t x ≤ R^3*P n t y := by
  have hp := width_pos ht hx
  have hq := width_pos ht hy
  have hm := zero_lt_one.trans_le (ridge_ge ht hx)
  have hk := zero_lt_one.trans_le (ridge_ge ht hy)
  have hh := ridge_compare ht hx hy hR hw
  have hr := zero_lt_one.trans_le hR
  have hr₃ : R ≤ R^3 := le_self_pow₀ hR (by norm_num)
  have hr' := hR.trans hr₃
  have hs := (scale_mem ht).1
  rcases n with _|_|n
  · rw [P,P,mul_left_comm (R^3),mul_add (R^3),mul_one]
    refine mul_le_mul_of_nonneg_left (add_le_add hr' (ratio hs.le
      (by positivity) (by positivity) ?_)) hs.le
    have hr₂ : R ≤ R^2 := le_self_pow₀ hR (by norm_num)
    have hv : √(width t y) ≤ R*√(width t x) := by
      rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt hp.le]
      exact ⟨by positivity,hw'.trans (mul_le_mul_of_nonneg_right hr₂ hp.le)⟩
    exact (mul_le_mul hw' hv (by positivity) (by positivity)).trans
      ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hR (show 2 ≤ (3:ℕ) by decide))
        (show 0 ≤ width t x*√(width t x) by positivity)))
  · rw [P,P,mul_left_comm (R^3),mul_add (R^3)]
    refine mul_le_mul_of_nonneg_left (add_le_add
      (ratio zero_le_one (by positivity) (by positivity) ?_)
      (ratio hs.le (by positivity) (by positivity) ?_)) hs.le
    · exact (mul_le_mul hw' (pow_le_pow_left₀ hk.le hh 2)
        (by positivity) (by positivity)).trans_eq (by ring)
    · exact (mul_le_mul (pow_le_pow_left₀ hq.le hw' 2) hh hk.le
        (by positivity)).trans_eq (by ring)
  · rw [P,P]
    exact ratio hs.le hp hq (hw'.trans (mul_le_mul_of_nonneg_right hr₃ hp.le))

theorem P_compare (n : ℕ) {N u : Fin (n+2) → ℝ} (ht : 2 ≤ t) (hN : colSq N = 1)
    (hu : colSq u = 1) :
    P n t (N 0) ≤ 8*(1+t*√(colSq (N-u)))^6*P n t (u 0) := by
  have he : colSq (u-N) = colSq (N-u) := by
    simp only [colSq,Pi.sub_apply,sub_sq_comm]
  have hw := width_compare ht hu hN
  rw [he] at hw
  have ht' : 0 < t := by linarith
  have hR : 1 ≤ 2*(1+t*√(colSq (N-u)))^2 := by
    nlinarith [show 0 ≤ t*√(colSq (N-u)) by positivity]
  exact (P_compare_aux n ht (first_mem hN) (first_mem hu) hR hw
    (width_compare ht hN hu)).trans_eq (by ring)

end CLRT.Favor
