module

public import CLRT.AngularDensityBound
public import CLRT.KummerGrowthM
import CLRT.SectorContourDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform growth in the index of the Kummer function

Only an upper bound is needed in `lem:angular`, so the approximation
by the free solution in `eq:Kummerbound` applies even on the imaginary
axis. Compactness absorbs the finitely many small indices.
-/

@[expose] public section
noncomputable section
open Set Metric Filter
namespace CLRT.Kummer

variable {S T C D v ε W : ℝ}

private theorem upper_free (hS : 0 ≤ S) (hT : 0 ≤ T) :
    ∀ᶠ m : ℕ in atTop, ∀ s t : ℂ, ‖s‖ ≤ S → ‖t‖ ≤ T → 0 ≤ t.re →
      ‖V (s+m) t‖ ≤ 2 * Real.exp (2*T*Real.sqrt m) := by
  obtain ⟨C,hC,h⟩ := growth_V S T hS hT
  filter_upwards [h,(Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop C)] with m hm hm'
  intro s t hs ht hr
  have hb := hm s t hs ht hr
  have h₁ := div_le_one_of_le₀ hm' (Real.sqrt_nonneg _)
  let b := 2 * Real.sqrt m
  have hcos := cosh_bound (b := b) (by unfold b; positivity) hr
  rw [show 2 * (Real.sqrt m : ℂ) = (b:ℂ) by simp [b]] at hb
  have h₂ : ‖V (s+m) t - Complex.cosh (b*t)‖ ≤ Real.exp (b*t.re) :=
    hb.trans (mul_le_of_le_one_left (Real.exp_pos _).le h₁)
  have h₃ : b*t.re ≤ 2*T*Real.sqrt m := by
    unfold b
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans ht) (by norm_num))
      (Real.sqrt_nonneg _)
  linarith only [h₂,hcos,norm_sub_norm_le (V (s+m) t) (Complex.cosh (b*t)),
    Real.exp_le_exp.mpr h₃]

private theorem upper_arg (hS : 0 ≤ S) (hT : 0 ≤ T) :
    ∀ᶠ m : ℕ in atTop, ∀ s x : ℂ, ‖s‖ ≤ S → ‖x‖ ≤ T^2 →
      ‖M (s+m) x‖ ≤ 2*Real.exp (T^2/2) * Real.exp (2*T*Real.sqrt m) := by
  filter_upwards [upper_free hS hT] with m hm
  intro s x hs hx
  have ht : ‖Complex.sqrt x‖ ≤ T := by
    apply le_of_sq_le_sq _ hT
    rw [← norm_pow,Sector.sqrt_sq]
    exact hx
  have hr : 0 ≤ (Complex.sqrt x).re := by
    rw [Complex.sqrt,Complex.cpow_inv_two_re]
    exact Real.sqrt_nonneg _
  have h := hm s (Complex.sqrt x) hs ht hr
  rw [V, Sector.sqrt_sq, norm_mul, Complex.norm_exp,
    neg_div, Complex.neg_re, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h
  have h₁ : (x/2).re ≤ T^2/2 := by
    apply (Complex.re_le_norm _).trans
    rw [norm_div,Complex.norm_two]
    exact div_le_div_of_nonneg_right hx (by norm_num)
  apply h.trans
  rw [mul_left_comm, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h₁) (by norm_num)) (Real.exp_pos _).le

/-- `lem:angular`. Uniform subexponential upper bound on arbitrary
bounded sets of the two complex arguments, including index zero. -/
theorem M_upper (hS : 0 ≤ S) (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ s x : ℂ, ‖s‖ ≤ S → ‖x‖ ≤ T^2 →
      ∀ m : ℕ, ‖M (s+m) x‖ ≤ C*Real.exp (C*Real.sqrt (m+1)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (upper_arg hS hT)
  have hc := (isCompact_closedBall (0:ℂ) (S+N)).prod
    (isCompact_closedBall (0:ℂ) (T^2))
  obtain ⟨K,hK⟩ := hc.exists_bound_of_continuousOn continuous_M.continuousOn
  let C := max (2*Real.exp (T^2/2)) (max K (2*T))
  have h₁ : 2*Real.exp (T^2/2) ≤ C := le_max_left _ _
  have h₂ : K ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : 2*T ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hC := lt_of_lt_of_le (by positivity) h₁
  refine ⟨C,hC,?_⟩
  intro s x hs hx m
  rcases le_total N m with hm|hm
  · exact (hN _ hm s x hs hx).trans (mul_le_mul h₁
      (Real.exp_le_exp.mpr (mul_le_mul h₃
        (Real.sqrt_le_sqrt (le_add_of_nonneg_right zero_le_one)) (Real.sqrt_nonneg _)
        hC.le)) (Real.exp_pos _).le hC.le)
  · refine le_trans ?_ (le_mul_of_one_le_right hC.le (Real.one_le_exp_iff.mpr (by positivity)))
    apply le_trans _ h₂
    apply hK (s+m,x)
    simp only [mem_prod, mem_closedBall, dist_zero_right]
    refine ⟨(norm_add_le _ _).trans ?_,hx⟩
    rw [Complex.norm_natCast]
    exact add_le_add hs (Nat.cast_le.mpr hm)

private theorem M_weight (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ {s l c : ℂ} {w : ℕ → ℂ}, ‖s+1/2‖ ≤ 1 → ‖l*c/2‖ ≤ T^2 →
      (∀ m : ℕ, ‖w m‖ ≤ W*Real.exp (ε*m)) →
      ∀ m : ℕ, ‖M (s+m) (l*c/2) * w m‖ ≤ C*Real.exp (C*Real.sqrt (m+1)+ε*m) := by
  obtain ⟨A,hA,hb⟩ := M_upper (by norm_num : (0:ℝ) ≤ 2) hT
  let C := max (A*W) A
  have h₁ : A * W ≤ C := le_max_left _ _
  have h₂ : A ≤ C := le_max_right _ _
  refine ⟨C,hA.trans_le h₂,?_⟩
  intro s l c w hs harg hw m
  have hs' : ‖s‖ ≤ 2 := by
    have h := norm_sub_le (s+1/2) (1/2)
    rw [add_sub_cancel_right,norm_div,norm_one,Complex.norm_two] at h
    linarith
  rw [norm_mul]
  apply (mul_le_mul (hb s _ hs' harg m) (hw m) (norm_nonneg _) (by positivity)).trans
  rw [mul_mul_mul_comm, ← Real.exp_add]
  exact mul_le_mul h₁ (Real.exp_le_exp.mpr (add_le_add_left
    (mul_le_mul_of_nonneg_right h₂ (Real.sqrt_nonneg _)) _)) (Real.exp_pos _).le
      (hA.trans_le h₂).le

/-- `lem:angular`. The sum of the absolute terms in every coefficient
of the angular density has uniform geometric decay after multiplication
by the radius to that order. The estimate includes one factor n+1. -/
theorem B_geometric (hv : 0 < v) (ht : v*(1+Real.exp ε) < 1)
    (hT : 0 ≤ T) (hD : 0 < D) (W : ℝ) :
    ∃ ρ ∈ Ioo (0:ℝ) 1, ∃ K : ℝ, 0 < K ∧ ∀ {s l c : ℂ} {w : ℕ → ℂ},
      ‖s+1/2‖ ≤ 1 → l ≠ 0 → ‖l^(-s)‖ ≤ D → ‖l*c/2‖ ≤ T^2 →
      (∀ m : ℕ, ‖w m‖ ≤ W*Real.exp (ε*m)) →
      ∀ n : ℕ, ((n:ℝ)+1)*rowNorm s l (fun m => M (s+m) (l*c/2) * w m) n *
        (v*‖l‖)^n ≤ K*ρ^n := by
  obtain ⟨C,hC,hb⟩ := M_weight (W := W) (ε := ε) hT
  obtain ⟨ρ,hρ,K,hK,h⟩ := act_geometric hv ht hC hD
  exact ⟨ρ,hρ,K,hK,fun hs hl hD' harg hw => h hs hl hD' (hb hs harg hw)⟩

end CLRT.Kummer
