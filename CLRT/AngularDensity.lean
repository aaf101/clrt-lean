module

public import CLRT.AngularDensityGrowth
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# First derivatives in the angular expansion

The geometric estimates in `lem:angular` are uniform on the full
closed disk of the intended radius. A slightly larger disk justifies
differentiation even at a boundary point.
-/

@[expose] public section
noncomputable section
open Metric Set
namespace CLRT.Kummer

/-- `lem:angular`. The angular density after the power of t is removed. -/
def density (s l c : ℂ) (w : ℕ → ℂ) (t : ℂ) := ∑' n, B s l c w n * t^n

variable {s l c z : ℂ} {v ε T D L W : ℝ} {w : ℕ → ℂ}

/-- `lem:angular`. Bounding the terms and their derivatives by the sums
of the absolute contributions, for any input sequence. -/
theorem act_terms {b : ℕ → ℂ} {n : ℕ} {A R : ℝ} (hR : 0 < R) (hL : 0 < L)
    (hl : L ≤ R) (hz : ‖z‖ ≤ R)
    (h : ((n:ℝ)+1)*rowNorm s l b n * R^n ≤ A) :
    ‖act (entry s l) b n * z^n‖ ≤ A ∧
    ‖act (entry s l) b n * n * z^(n-1)‖ ≤ A / L := by
  have ha : ‖act (entry s l) b n‖ ≤ rowNorm s l b n := norm_sum_le _ _
  have hpos := (norm_nonneg _).trans ha
  constructor
  · rw [norm_mul,norm_pow]
    apply le_trans _ h
    exact mul_le_mul (ha.trans (le_mul_of_one_le_left hpos
      (le_add_of_nonneg_left (by positivity))))
      (pow_le_pow_left₀ (norm_nonneg _) hz _) (by positivity) (by positivity)
  · rw [le_div_iff₀ hL]
    apply le_trans _ h
    rw [norm_mul,norm_mul,Complex.norm_natCast,norm_pow]
    rcases n with _|n
    · simp [hpos]
    · rw [Nat.succ_sub_one, pow_succ R, mul_assoc _ (‖z‖^n),
        mul_comm _ ((n+1:ℕ):ℝ)]
      exact mul_le_mul
        (mul_le_mul (le_add_of_nonneg_right zero_le_one) ha (norm_nonneg _) (by positivity))
        (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz _) hl hL.le (by positivity))
        (by positivity) (by positivity)

/-- `lem:angular`. A uniform geometric bound on the terms and their
first derivatives, provided the scale is bounded away from zero. -/
theorem B_terms (hv : 0 < v) (ht : v*(1+Real.exp ε) < 1)
    (hT : 0 ≤ T) (hD : 0 < D) (W : ℝ) (hL : 0 < L) :
    ∃ ρ ∈ Ioo (0:ℝ) 1, ∃ K : ℝ, 0 < K ∧
      ∀ {s l c : ℂ} {w : ℕ → ℂ}, ‖s+1/2‖ ≤ 1 → L ≤ ‖l‖ →
      ‖l^(-s)‖ ≤ D → ‖l*c/2‖ ≤ T^2 → (∀ m : ℕ, ‖w m‖ ≤ W*Real.exp (ε*m)) →
      ∀ z : ℂ, ‖z‖ ≤ v*‖l‖ → ∀ n : ℕ,
        ‖B s l c w n * z^n‖ ≤ K*ρ^n ∧
        ‖B s l c w n * n * z^(n-1)‖ ≤ (K/(v*L))*ρ^n := by
  obtain ⟨ρ,hρ,K,hK,h⟩ := B_geometric hv ht hT hD W
  refine ⟨ρ,hρ,K,hK,?_⟩
  intro s l c w hs hl hD' harg hw z hz n
  have hl' := hL.trans_le hl
  rw [div_mul_eq_mul_div]
  exact act_terms (mul_pos hv hl') (mul_pos hv hL)
    (mul_le_mul_of_nonneg_left hl hv.le) hz
    (h hs (norm_pos_iff.mp hl') hD' harg hw n)

/-- `lem:angular`. Analyticity and absolute convergence of the density
and its differentiated power series up to the prescribed endpoint. -/
theorem density_regular (hv : 0 < v) (ht : v*(1+Real.exp ε) < 1)
    (hs : ‖s+1/2‖ ≤ 1) (hl : l ≠ 0) (c : ℂ)
    (hw : ∀ m : ℕ, ‖w m‖ ≤ W*Real.exp (ε*m)) :
    AnalyticOnNhd ℂ (density s l c w) (closedBall 0 (v*‖l‖)) ∧
    ∀ z ∈ closedBall (0:ℂ) (v*‖l‖),
      Summable (fun n => ‖B s l c w n * z^n‖) ∧
      HasSum (fun n : ℕ => B s l c w n * n * z^(n-1)) (deriv (density s l c w) z) ∧
      Summable (fun n : ℕ => ‖B s l c w n * n * z^(n-1)‖) := by
  have hl' := norm_pos_iff.mpr hl
  have he : 0 < 1+Real.exp ε := by positivity
  obtain ⟨v',hvv',hv'⟩ := exists_between ((lt_div_iff₀ he).mpr ht)
  obtain ⟨ρ,hρ,K,hK,h⟩ := B_terms (hv.trans hvv') ((lt_div_iff₀ he).mp hv')
    (Real.sqrt_nonneg ‖l*c/2‖) (show 0 < ‖l^(-s)‖+1 by positivity) W hl'
  have hb := h hs (le_refl ‖l‖) (le_add_of_nonneg_right zero_le_one)
    (Real.sq_sqrt (norm_nonneg (l*c/2))).ge hw
  let F := fun n : ℕ => fun z : ℂ => B s l c w n * z^n
  let U := ball (0:ℂ) (v'*‖l‖)
  have sub : closedBall (0:ℂ) (v*‖l‖) ⊆ U :=
    closedBall_subset_ball (mul_lt_mul_of_pos_right hvv' hl')
  have hd (n : ℕ) : DifferentiableOn ℂ (F n) U := by unfold F; fun_prop
  have hu (n : ℕ) (z : ℂ) (hz : z ∈ U) : ‖F n z‖ ≤ K*ρ^n :=
    (hb z (by simpa only [U,mem_ball,dist_zero_right] using (mem_ball.mp hz).le) n).1
  have hgeo := (summable_geometric_of_lt_one hρ.1.le hρ.2).mul_left K
  have han := Complex.differentiableOn_tsum_of_summable_norm hgeo hd isOpen_ball hu
  refine ⟨(han.analyticOnNhd isOpen_ball).mono sub,?_⟩
  intro z hz
  have hz' := sub hz
  have hder : HasSum (fun n : ℕ => B s l c w n * n * z^(n-1))
      (deriv (density s l c w) z) := by
    apply (Complex.hasSum_deriv_of_summable_norm hgeo hd isOpen_ball hu hz').congr_fun
    intro n
    simpa only [F,mul_assoc] using ((hasDerivAt_pow n z).const_mul (B s l c w n)).deriv.symm
  exact ⟨(Summable.of_norm_bounded hgeo (fun n => hu n z hz')).norm,hder,hder.summable.norm⟩

end CLRT.Kummer
