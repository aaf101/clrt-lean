module

public import CLRT.AngularWeightedCoeff
public import CLRT.AngularAmplitude
public import CLRT.AngularInterior
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The transformed series as an analytic function

In `lem:angular` the Euler derivative acts diagonally on Taylor
coefficients. Summing the resulting multipliers restores the
Kummer function with parameter s+n. We then use the single-mode
calculation to identify the sum on the whole disk.
-/

@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace CLRT.Kummer

/-- The factor in the jth term before applying the Euler derivative. -/
def payload (s X : ℂ) (w : ℕ → ℂ) (j : ℕ) (x : ℂ) :=
  amplitude s w x * Complex.exp (X*x) * (X*(1-x))^j

variable {s X l c : ℂ} {R W ε v T : ℝ} {w : ℕ → ℂ}

theorem payload_bound (hR : 0 < R) (he : R*(1+Real.exp ε)<1)
    (hW : 0 ≤ W) (hT : 0 ≤ T) :
    ∃ C L : ℝ, 0 < C ∧ 0 < L ∧
      ∀ {s X : ℂ} {w : ℕ → ℂ}, ‖s+1/2‖ ≤ 1 → ‖X‖ ≤ T →
        (∀ m : ℕ, ‖w m‖ ≤ W*Real.exp (ε*m)) →
        (∀ j, AnalyticOnNhd ℂ (payload s X w j) (closedBall 0 R)) ∧
        ∀ j, ∀ x ∈ closedBall (0:ℂ) R, ‖payload s X w j x‖ ≤ C*L^j := by
  obtain ⟨K,hK,hb⟩ := amplitude_bound ε R W hR he hW
  refine ⟨K*Real.exp (T*R),T*(1+R)+1,by positivity,by positivity,?_⟩
  intro s X w hs hx hw
  obtain ⟨ha,h⟩ := hb s w hs hw
  constructor
  · intro j x h'
    exact ((ha x h').mul (analyticAt_const.mul analyticAt_id).cexp).mul
      ((analyticAt_const.mul (analyticAt_const.sub analyticAt_id)).pow j)
  intro j x h'
  have hr := h x h'
  rw [mem_closedBall,dist_zero_right] at h'
  rw [payload,norm_mul,norm_mul,Complex.norm_exp,norm_pow,norm_mul]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · exact mul_le_mul hr (Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans
      (by rw [norm_mul]; exact mul_le_mul hx h' (norm_nonneg _) hT)))
      (Real.exp_pos _).le hK.le
  · apply pow_le_pow_left₀ (by positivity)
    exact (mul_le_mul hx ((norm_sub_le _ _).trans (by rw [norm_one]; gcongr))
      (norm_nonneg _) hT).trans (le_add_of_nonneg_right zero_le_one)


private theorem euler_coeff (j n : ℕ)
    (hf : AnalyticAt ℂ (payload s X w j) 0) :
    Singularity.coeff (interior s (payload s X w) j) 0 n =
      Singularity.coeff (fun x => coeff (s+n) j * payload s X w j x) 0 n := by
  unfold CLRT.Kummer.interior
  rw [Singularity.coeff_div,iterD_coeff s j hf,Singularity.coeff_const_mul,coeff]
  ring

private theorem euler_sum {C L : ℝ} (hR : 0 < R)
    (hf : ∀ j, AnalyticOnNhd ℂ (payload s X w j) (closedBall 0 R))
    (hb : ∀ j, ∀ x ∈ closedBall (0:ℂ) R, ‖payload s X w j x‖ ≤ C*L^j) (n : ℕ) :
    HasSum (fun j => Singularity.coeff (interior s (payload s X w) j) 0 n)
      (Singularity.coeff (fun x => amplitude s w x *
        (Complex.exp (X*x) * M (s+n) (X*(1-x)))) 0 n) := by
  simp_rw [fun j => euler_coeff j n (hf j _ (mem_closedBall_self hR.le))]
  have hu := ((summable_M (s+n) (L:ℂ)).norm).mul_right C
  apply Singularity.coeff_sum (F := fun j x => coeff (s+n) j * payload s X w j x)
    hR (fun j => analyticOnNhd_const.mul (hf j)) hu
  · intro j x hx
    rw [norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    have h := hb j x hx
    have hC := hb 0 x hx
    rw [pow_zero,mul_one] at hC
    have hC' := (norm_nonneg _).trans hC
    rw [mul_right_comm,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left
      (le_trans (le_abs_self _) (by rw [abs_pow])) hC')) (norm_nonneg _)
  · intro x _
    have h := (summable_M (s+n) (X*(1-x))).hasSum
    refine ((h.mul_left (Complex.exp (X*x))).mul_left (amplitude s w x)).congr_fun ?_
    intro j
    unfold payload
    ring


private theorem rescale_series {g : ℂ → ℂ} {x : ℂ} (hx : x ∈ ball (0:ℂ) R)
    (hg : DifferentiableOn ℂ g (ball 0 R))
    (he : ∀ n, Singularity.coeff g 0 n = l^s * (B s l c w n * l^n)) :
    g x = l^s * density s l c w (l*x) := by
  have h : HasSum (fun n => l^s * (B s l c w n * (l*x)^n)) (g x) := by
    apply (Complex.hasSum_taylorSeries_on_ball hg hx).congr_fun
    intro n
    simp only [sub_zero,smul_eq_mul,mul_pow]
    have h' := he n
    unfold Singularity.coeff at h'
    linear_combination -(x^n) * h'
  rw [← h.tsum_eq,tsum_mul_left,density]


/-- `lem:angular`. Resummation of the interior terms on the original
angular disk. The power of the scale accounts for the change t = l x. -/
theorem interior_series (hv : 0 < v) (hR : v < R) (he : R*(1+Real.exp ε)<1)
    (hW : 0 ≤ W) (hs : ‖s+1/2‖ ≤ 1) (hl : l ≠ 0)
    (hw : ∀ m : ℕ, ‖w m‖ ≤ W*Real.exp (ε*m)) (c : ℂ)
    (x : ℂ) (hx : x ∈ closedBall (0:ℂ) v) :
    HasSum (fun j => interior s (payload s (l*c/2) w) j x)
      (l^s * density s l c w (l*x)) := by
  obtain ⟨r,hv',hr⟩ := exists_between hR
  have hr' := hv.trans hv'
  obtain ⟨C,L,hC,hL,h⟩ := payload_bound (hv.trans hR) he hW (norm_nonneg (l*c/2))
  obtain ⟨ha,hb⟩ := h hs le_rfl hw
  obtain ⟨u,hu,hm⟩ := interior_bound hr' hr hC.le hL.le
  let f := interior s (payload s (l*c/2) w)
  let g := fun y => ∑' j, f j y
  have hf (j : ℕ) : AnalyticOnNhd ℂ (f j) (closedBall 0 r) :=
    fun y hy => interior_analytic s j (ha j y (closedBall_subset_closedBall hr.le hy))
  have hsum (y : ℂ) (hy : y ∈ closedBall (0:ℂ) r) : HasSum (fun j => f j y) (g y) :=
    (Summable.of_norm_bounded hu (fun j => hm hs ha hb j y hy)).hasSum
  have hg : DifferentiableOn ℂ g (ball 0 r) :=
    Complex.differentiableOn_tsum_of_summable_norm hu
      (fun j => (hf j).differentiableOn.mono ball_subset_closedBall) isOpen_ball
      (fun j _ hy => hm hs ha hb j _ (ball_subset_closedBall hy))
  have hx' := closedBall_subset_ball hv' hx
  have hcoeff (n : ℕ) : Singularity.coeff g 0 n = l^s * (B s l c w n * l^n) :=
    ((Singularity.coeff_sum hr' hf hu (hm hs ha hb) hsum n).unique
      (euler_sum (hv.trans hR) ha hb n)).trans
      (weighted_coeff (hv.trans hR) he hW hs hl hw c n)
  rw [← rescale_series hx' hg hcoeff]
  exact hsum x (ball_subset_closedBall hx')

end CLRT.Kummer
