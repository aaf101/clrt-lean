module

public import CLRT.AngularKernelTail
import all CLRT.AngularKernelTail
public import CLRT.ReserveComparison
import all CLRT.WeightedConcentrationKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Spherical derivatives and Taylor estimates in `eq:kernel-bounds`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff
namespace CLRT.Scale
open Metric

variable {k : ℕ} {A T D E C τ K m L : ℝ} {w c r : ℂ} {x : Alt}



private theorem table_ratio (i : Fin k) :
    ∀ᶠ T : ℝ in atTop, ∀ D E : ℝ, 0 ≤ D → D ≤ T/2 → 0 ≤ E →
      ∀ y : ℂ, ‖y‖ ≤ (T-D+E)^2 →
      ‖sphereEntire k y‖ ≤ Real.exp E * Real.exp (-D/2) * sphereF i (T^2) := by
  filter_upwards [sphere_ratio_decay i] with T h
  intro D E hd hd' he y hy
  have hu : 0 ≤ T-D := by linarith
  have hs : sphereF i ((T-D+E)^2) ≤ sphereF i ((T-D)^2) * Real.exp E := by
    apply Reserve.sphereF_shift i (sq_nonneg _) (sq_nonneg _)
      (pow_le_pow_left₀ hu (le_add_of_nonneg_right he) _)
    rw [Real.sqrt_sq (by positivity), Real.sqrt_sq hu]
  refine (entire_real_bound i y).trans ((sphereF_monotone i hy).trans (hs.trans ?_))
  have hc := (div_le_iff₀ (sphereF_pos i (sq_nonneg _))).mp (h D hd hd')
  exact (mul_le_mul_of_nonneg_right hc (Real.exp_pos E).le).trans_eq (by ring)


private theorem table_real (i : Fin k) :
    ∀ᶠ T : ℝ in atTop,
      sphereF i (T^2) ≤ 4*T*deriv (sphereF i) (T^2) ∧
      deriv (sphereF i) (T^2) ≤ sphereF i (T^2) / T := by
  filter_upwards [(SphereLimit.derivative_limit i).eventually
    (Ioo_mem_nhds (show (1:ℝ)/2 < 1 by norm_num) (show (1:ℝ) < 2 by norm_num)),
    eventually_gt_atTop (0:ℝ)] with T h hT
  have hp := sphereF_pos i (sq_nonneg T)
  rw [le_div_iff₀ hT]
  constructor
  · linarith only [(lt_div_iff₀ hp).mp h.1]
  · linarith only [(div_lt_iff₀ hp).mp h.2]



private theorem table_diff (i : Fin k) :
    ∀ᶠ T : ℝ in atTop, ∀ D E : ℝ, 0 ≤ D → D ≤ T/2 → 0 ≤ E →
      ∀ y : ℂ, ‖y‖ ≤ (T-D+E)^2 →
      ‖sphereEntire (k+2) y / ((2:ℂ)*k)‖ ≤
        Real.exp E * Real.exp (-D/2) * deriv (sphereF i) (T^2) := by
  filter_upwards [table_ratio (0:Fin (k+2)), eventually_gt_atTop (0:ℝ)] with T h hT
  intro D E hd hd' he y hy
  rw [(sphereF_hasDerivAt i 0 (sq_pos_of_pos hT)).deriv, ← mul_div_assoc,
    norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (h D E hd hd' he y hy) (by positivity)


theorem table_sphere (i : Fin k) :
    ∀ᶠ T : ℝ in atTop, ∀ D E : ℝ, 0 ≤ D → D ≤ T/2 → 0 ≤ E →
      ∀ y : ℂ, ‖y‖ ≤ (T-D+E)^2 →
      let F := Real.exp E * Real.exp (-D/2) * deriv (sphereF i) (T^2)
      ‖sphereEntire k y‖ ≤ 4*T*F ∧
      ‖sphereEntire (k+2) y / ((2:ℂ)*k)‖ ≤ F ∧
      ‖sphereEntire (k+4) y / ((2:ℂ)*(k+2)) / ((2:ℂ)*k)‖ ≤ F/T := by
  filter_upwards [table_ratio i,table_diff i,table_diff (0:Fin (k+2)),table_real i,
    table_real (0:Fin (k+2)),eventually_gt_atTop (0:ℝ)] with T h h' h'' h₁ h₂ hT
  intro D E hd hd' he y hy F
  refine ⟨(h D E hd hd' he y hy).trans ?_, h' D E hd hd' he y hy, ?_⟩
  · exact (mul_le_mul_of_nonneg_left h₁.1
      (show 0 ≤ Real.exp E * Real.exp (-D/2) by positivity)).trans_eq (by unfold F; ring)
  · unfold F
    rw [(sphereF_hasDerivAt i 0 (sq_pos_of_pos hT)).deriv, norm_div,
      norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
    have hq := h'' D E hd hd' he y hy
    push_cast at hq
    exact (div_le_div_of_nonneg_right
      (hq.trans (mul_le_mul_of_nonneg_left h₂.2 (by positivity)))
      (show 0 ≤ 2*(k:ℝ) by positivity)).trans_eq (by ring)



private theorem table_residual (i : Fin k) {M a : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    {Y d : ℂ} (hY : ‖Y‖ ≤ M^2) (hZ : ‖Y+a*d‖ ≤ M^2)
    (hb : ∀ y : ℂ, ‖y‖ ≤ M^2 →
      ‖sphereEntire (k+4) y / ((2:ℂ)*(k+2)) / ((2:ℂ)*k)‖ ≤ C) :
    ‖residual k Y a d‖ ≤ C * ‖d‖^2 := by
  let D₁ (z : ℂ) := sphereEntire (k+2) z / ((2:ℂ)*k)
  let g (z : ℂ) := sphereEntire k z - D₁ Y * (z-Y)
  let e := (a:ℂ)*d
  have hg (z : ℂ) : HasDerivAt g (D₁ z - D₁ Y) z := by
    simpa only [mul_one] using! (sphereEntire_hasDerivAt i z).sub
      (((hasDerivAt_id' z).sub_const Y).const_mul (D₁ Y))
  have hD (z : ℂ) : HasDerivAt D₁
      (sphereEntire (k+4) z / ((2:ℂ)*(k+2)) / ((2:ℂ)*k)) z := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using!
      (sphereEntire_hasDerivAt (0:Fin (k+2)) z).div_const ((2:ℂ)*k)
  let S := closedBall (0:ℂ) (M^2) ∩ closedBall Y ‖e‖
  have hs : Convex ℝ S := (convex_closedBall _ _).inter (convex_closedBall _ _)
  have h₁ : Y ∈ S := by simp [S,mem_closedBall,hY]
  have h₂ : Y+e ∈ S := by simp [S,mem_closedBall,hZ,dist_eq_norm,e]
  have hd (z : ℂ) (hz : z ∈ S) : ‖deriv D₁ z‖ ≤ C := by
    rw [(hD z).deriv]
    exact hb z (mem_closedBall_zero_iff.mp hz.1)
  have hq (z : ℂ) (hz : z ∈ S) : ‖deriv g z‖ ≤ C * ‖e‖ := by
    rw [(hg z).deriv]
    refine (hs.norm_image_sub_le_of_norm_deriv_le (fun z _ => (hD z).differentiableAt)
      hd h₁ hz).trans (mul_le_mul_of_nonneg_left ?_ hC)
    simpa [mem_closedBall, dist_eq_norm] using hz.2
  have h := hs.norm_image_sub_le_of_norm_deriv_le (fun z _ => (hg z).differentiableAt) hq h₁ h₂
  rw [residual,norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg ha.le,
    div_le_iff₀ (sq_pos_of_pos ha)]
  have he : ‖sphereEntire k (Y+e) - sphereEntire k Y - D₁ Y * e‖ ≤ C * ‖e‖^2 := by
    simpa [g, sub_right_comm, sq, mul_assoc] using h
  unfold e at he
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ha.le] at he
  exact he.trans_eq (by ring)



theorem table_taylor (i : Fin k) :
    ∀ᶠ T : ℝ in atTop, ∀ D E : ℝ, 0 ≤ D → D ≤ T/2 → 0 ≤ E →
      ∀ (A : ℝ) (x : Alt) (w c r : ℂ) (C : ℝ), T = A*radius x →
        ‖Yzero A w c x‖ ≤ (T-D+E)^2 →
        (∀ u ∈ ({r, -r} : Set ℂ), ‖Yzero A w c x + x.a * step A w u x‖ ≤ (T-D+E)^2 ∧
          ‖step A w u x‖^2 / T ≤ C) →
        let f := Real.exp E * Real.exp (-D/2)
        ‖J i A w c r x‖ ≤ 8*T/x.a^2*f ∧ ‖J i A w c r x‖ ≤ (A^2*‖w‖ + C)*f := by
  filter_upwards [table_sphere i,eventually_gt_atTop (0:ℝ)] with T h hT
  intro D E hd hd' he A x w c r C ht hy hb f
  let F := f * deriv (sphereF i) (T^2)
  have hp := sphereF_deriv_pos i (sq_pos_of_pos hT)
  have hF : 0 ≤ F := by unfold F f; positivity
  have hS := h D E hd hd' he
  have hv := hS _ hy
  have h₁ := hb r (by simp)
  have h₂ := hb (-r) (by simp)
  have h₃ {u : ℂ} (hu : u ∈ ({r, -r} : Set ℂ)) :
      ‖residual k (Yzero A w c x) x.a (step A w u x)‖ ≤ F*C := by
    have hm := hb u hu
    refine (table_residual i x.ha (div_nonneg hF hT.le) hy hm.1
      (fun y h => (hS y h).2.2)).trans ?_
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hm.2 hF
  rw [J, norm_div, ← ht, Complex.norm_real,Real.norm_of_nonneg hp.le]
  constructor
  · rw [div_le_iff₀ hp]
    unfold comparison
    dsimp only
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg x.ha.le,
      div_le_iff₀ (sq_pos_of_pos x.ha)]
    apply (norm_sub_le _ _).trans
    rw [norm_div, Complex.norm_ofNat]
    apply (add_le_add (div_le_div_of_nonneg_right ((norm_add_le _ _).trans
      (add_le_add (hS _ h₁.1).1 (hS _ h₂.1).1)) zero_le_two) hv.1).trans
    apply le_of_eq
    change (4*T*F+4*T*F)/2 + 4*T*F = _
    unfold F
    have ha := x.ha
    field_simp
    ring
  · rw [div_le_iff₀ hp, decompose]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul ((A:ℂ)^2), norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      norm_div _ (2:ℂ), Complex.norm_ofNat]
    refine (add_le_add (mul_le_mul_of_nonneg_right hv.2.1 (by positivity))
      (div_le_div_of_nonneg_right ((norm_add_le _ _).trans
        (add_le_add (h₃ (u:=r) (by simp)) (h₃ (u:=-r) (by simp)))) zero_le_two)).trans ?_
    apply le_of_eq
    change F * (A^2 * ‖w‖) + (F*C+F*C)/2 = _
    unfold F
    ring

end CLRT.Scale

