module

public import CLRT.ChartTube
public import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Geometry of the real coordinate chart in `eq:complex`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Metric
namespace CLRT.Chart
open DirectionUpper Rates Upper FirstOrder
variable {k n : ℕ}

private theorem sin_lower {t : ℝ} (ht : |t| ≤ 1) : t^2 / 4 ≤ Real.sin t^2 := by
  have hh := (abs_le.mp (Real.sin_bound (show |(|t|)| ≤ 1 by simpa))).1
  rw [abs_abs] at hh
  have h₁ (m : ℕ) (hm : 1 ≤ m) : |t|^m ≤ |t| := by
    simpa using pow_le_pow_of_le_one (abs_nonneg t) ht hm
  have h₂ : |t| / 2 ≤ Real.sin |t| := by
    linarith [h₁ 3 (by decide),h₁ 5 (by decide),abs_nonneg t]
  have h₃ := pow_le_pow_left₀ (by positivity) h₂ 2
  have he : Real.sin |t|^2 = Real.sin t^2 := by
    rcases le_total 0 t with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,Real.sin_neg,neg_sq]
  rw [he,div_pow,sq_abs] at h₃
  norm_num at h₃
  exact h₃

private theorem angle_bounds {x y : ℝ} (hx : |x| ≤ 1/2) (hy : |y| ≤ 1/2) :
    (x-y)^2 / 4 ≤ (Real.sin x-Real.sin y)^2 + (Real.cos x-Real.cos y)^2 ∧
    (Real.sin x-Real.sin y)^2 + (Real.cos x-Real.cos y)^2 ≤ 2*(x-y)^2 ∧
    Real.cos x * Real.cos y ∈ Icc (1/4:ℝ) 1 := by
  have h₁ : |(x-y)/2| ≤ 1 := by
    rw [abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num)]
    linarith [abs_sub x y]
  have h₂ {t : ℝ} (ht : |t| ≤ 1/2) : 1/2 ≤ Real.cos t := by
    have h := pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [sq_abs] at h
    linarith [Real.one_sub_sq_div_two_le_cos (x:=t)]
  refine ⟨?_,?_,?_,?_⟩
  · rw [Real.sin_sub_sin,Real.cos_sub_cos]
    linarith only [sin_lower h₁,congrArg (fun u => Real.sin ((x-y)/2)^2*u)
      (Real.sin_sq_add_cos_sq ((x+y)/2))]
  · have h := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_sub_sin_le x y) 2
    have h' := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_cos_sub_cos_le x y) 2
    rw [sq_abs,sq_abs] at h h'
    linarith
  · nlinarith [h₂ hx,h₂ hy]
  · nlinarith [Real.cos_le_one x,Real.cos_le_one y,h₂ hx,h₂ hy]


private def r (x : Fin n → ℝ) := reCol (spin n (fun i => (x i:ℂ)))

private theorem r_unit (x : Fin n → ℝ) : colSq (r x) = 1 := by
  have h := spin_spread (z := (fun i => (x i:ℂ))) (fun _ => by simp)
  have hh : colSq (imCol (spin n fun i => (x i:ℂ))) = 0 := by
    refine le_antisymm (h.trans ?_) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    simp [imCol,colSq]
  exact (split_sq (spin_sq (fun i => (x i:ℂ)))).1.trans (by rw [hh,add_zero])

private theorem sq_sub (u v : Fin k → ℝ) :
    colSq (u-v) = colSq u - 2*colDot u v + colSq v := by
  unfold colSq colDot
  rw [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp [sub_sq,mul_assoc]

private theorem r_step (x y : Fin (n+1) → ℝ) :
    colSq (r x - r y) = (Real.sin (x 0)-Real.sin (y 0))^2 +
      (Real.cos (x 0)-Real.cos (y 0))^2 + Real.cos (x 0) * Real.cos (y 0) *
        colSq (r (fun i => x i.succ) - r (fun i => y i.succ)) := by
  let a := r (fun i : Fin n => x i.succ)
  let b := r (fun i : Fin n => y i.succ)
  have ht : (fun i : Fin (n+1) => (r x-r y) i.succ) =
      fitColumn a b (Real.cos (x 0)) (-Real.cos (y 0)) := by
    ext i
    simp [r,spin,a,b,fitColumn,reCol,Complex.mul_re,← Complex.ofReal_cos,sub_eq_add_neg]
  have he : colSq (r x - r y) = ((r x - r y) 0)^2 +
      colSq (fun i : Fin (n+1) => (r x-r y) i.succ) := Fin.sum_univ_succ _
  have hf : (r x - r y) 0 = Real.sin (x 0) - Real.sin (y 0) := by
    simp [r,spin,reCol,← Complex.ofReal_sin]
  rw [he,ht,hf,fitColumn_sq,sq_sub]
  unfold a b
  rw [r_unit,r_unit]
  ring


private theorem r_bounds {x y : Fin n → ℝ}
    (hx : ∀ i, |x i| ≤ 1/2) (hy : ∀ i, |y i| ≤ 1/2) :
    colSq (x-y) ≤ 4^n * colSq (r x - r y) ∧
    colSq (r x - r y) ≤ 2*colSq (x-y) := by
  induction n with
  | zero =>
    have he : x = y := Subsingleton.elim _ _
    simp [he,colSq]
  | succ n ih =>
    let a := fun i : Fin n => x i.succ
    let b := fun i : Fin n => y i.succ
    have ht : colSq (x-y) = (x 0-y 0)^2 + colSq (a-b) := Fin.sum_univ_succ _
    have hp : 0 ≤ colSq (r a-r b) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    obtain ⟨h₀,h₁,h₂,h₃⟩ := angle_bounds (hx 0) (hy 0)
    obtain ⟨ha,hb⟩ := ih (x:=a) (y:=b) (fun i => hx i.succ) (fun i => hy i.succ)
    rw [ht,r_step]
    constructor
    · rw [mul_add,pow_succ (4:ℝ) n]
      apply add_le_add
      · have he : (x 0 - y 0)^2 ≤ 4^n * (x 0 - y 0)^2 :=
          le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by norm_num))
        linarith only [he,mul_le_mul_of_nonneg_left h₀ (show 0 ≤ (4:ℝ)^n by positivity)]
      · apply ha.trans
        rw [mul_assoc ((4:ℝ)^n)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith only [mul_le_mul_of_nonneg_right h₂ hp]
    · rw [mul_add]
      exact add_le_add h₁ ((mul_le_of_le_one_left hp h₃).trans hb)


def mapped (H : Vec (n+1) ≃ₗᵢ[ℝ] Vec (n+1)) (B : ℝ) (x : Vec n) :=
  realChart H B x.ofLp

theorem mapped_cont (H : Vec (n+1) ≃ₗᵢ[ℝ] Vec (n+1)) (B : ℝ) :
    Continuous (mapped H B) :=
  (realChart_cont H B).comp (PiLp.continuous_ofLp 2 _)

theorem mapped_unit (H : Vec (n+1) ≃ₗᵢ[ℝ] Vec (n+1)) (B : ℝ) (x : Vec n) :
    colSq (mapped H B x) = 1 := realChart_unit H B x.ofLp

private theorem map_eq (H : Vec (n+1) ≃ₗᵢ[ℝ] Vec (n+1)) (B : ℝ) (x : Vec n) :
    mapped H B x = rotate H (r (B⁻¹ • x.ofLp)) := by
  rw [mapped,realChart,scaled,point,lift_re]
  have he : (fun i => (x i:ℂ)/(B:ℂ)) = (fun i => ((B⁻¹ • x.ofLp) i:ℂ)) := by
    ext i
    simp [div_eq_inv_mul]
  rw [he]
  rfl

private theorem coordinates {B : ℝ} (hb : 0 < B) {x : Vec n}
    (hx : x ∈ closedBall (0:Vec n) (B/2)) (i : Fin n) :
    |(B⁻¹ • x.ofLp) i| ≤ 1/2 := by
  have hh : ‖x‖ ≤ B/2 := by simpa using hx
  rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hb),
    inv_mul_le_iff₀ hb]
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le x i).trans (by linarith)

/-- The rescaled real rotation chart is bi-Lipschitz on the ball used
in `sec:fisher`. In particular a cap of chord radius h has a chart
preimage of diameter O(Bh) uniformly over the choice of pole. -/
theorem mapped_bounds (H : Vec (n+1) ≃ₗᵢ[ℝ] Vec (n+1)) {B : ℝ} (hb : 0 < B)
    {x y : Vec n} (hx : x ∈ closedBall (0:Vec n) (B/2))
    (hy : y ∈ closedBall (0:Vec n) (B/2)) :
    dist x y ^ 2 ≤ 4^n * (B^2*colSq (mapped H B x - mapped H B y)) ∧
    B^2*colSq (mapped H B x - mapped H B y) ≤ 2*dist x y ^ 2 := by
  have hr (s t : Fin (n+1) → ℝ) : colSq (rotate H s - rotate H t) = colSq (s-t) := by
    rw [sq_sub,sq_sub,rotate_dot,rot_sq,rot_sq]
  rw [map_eq,map_eq,hr,dist_eq_norm_sub]
  have he : colSq (B⁻¹ • x.ofLp - B⁻¹ • y.ofLp) = ‖x-y‖^2 / B^2 := by
    rw [← smul_sub,colSq_smul,← norm_sq_col,inv_pow,div_eq_inv_mul]
    rfl
  have ht := r_bounds (coordinates hb hx) (coordinates hb hy)
  rw [he] at ht
  constructor
  · rw [mul_left_comm (4^n:ℝ)]
    exact (div_le_iff₀' (by positivity : 0 < B^2)).mp ht.1
  · exact (le_div_iff₀' (by positivity : 0 < B^2)).mp
      (ht.2.trans_eq (mul_div_assoc' _ _ _))

end CLRT.Chart
