module

public import CLRT.AngularAmplitudeBound
public import CLRT.AngularCoeffSeries
public import CLRT.AngularDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recovering all the angular weights

In `lem:angular`, taking a coefficient at the origin kills every
mode of strictly higher degree. The remaining finite triangle is the
matrix P acting on the Kummer values times the original weights.
-/

@[expose] public section
noncomputable section
open Set Metric Filter Topology Finset
namespace CLRT.Kummer

private def mode (s : ℂ) (w : ℕ → ℂ) (m : ℕ) (x : ℂ) :=
  (1-x)^(-s-1/2) * (w m * (x/(1-x))^m)

private theorem slit {x : ℂ} (hx : x ∈ ball (0:ℂ) 1) :
    1-x ∈ Complex.slitPlane := by
  left
  rw [Complex.sub_re,Complex.one_re]
  exact sub_pos.mpr ((Complex.re_le_norm x).trans_lt (by simpa using hx))

private theorem power_analytic (s : ℂ) :
    AnalyticOnNhd ℂ (fun x : ℂ => (1-x)^(-s-1/2)) (ball (0:ℂ) 1) := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_ball
  intro x hx
  exact (((hasDerivAt_id' x).const_sub 1).cpow_const
    (c := -s-1/2) (slit hx)).differentiableAt.differentiableWithinAt

private theorem mode_analytic (s : ℂ) (w : ℕ → ℂ) (m : ℕ) :
    AnalyticOnNhd ℂ (mode s w m) (ball 0 1) := by
  intro x hx
  have h : AnalyticAt ℂ (fun z : ℂ => z/(1-z)) x :=
    analyticAt_id.div (analyticAt_const.sub analyticAt_id) (Complex.slitPlane_ne_zero (slit hx))
  exact (power_analytic s x hx).mul (analyticAt_const.mul (h.pow _))


private theorem mode_coeff {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (s : ℂ) (w : ℕ → ℂ) (m n : ℕ) :
    Singularity.coeff (fun x => mode s w m x * f x) 0 n =
      if m ≤ n then w m * Singularity.coeff
        (fun x : ℂ => (1-x)^(-(s+m)-1/2) * f x) 0 (n-m) else 0 := by
  let g := fun x : ℂ => (1-x)^(-(s+m)-1/2) * f x
  have ha : AnalyticAt ℂ g 0 := (power_analytic (s+m) _ (mem_ball_self zero_lt_one)).mul hf
  have he : (fun x => mode s w m x * f x) =ᶠ[𝓝 0]
      (fun x => x^m * (w m * g x)) := by
    filter_upwards [ball_mem_nhds (0:ℂ) zero_lt_one] with x hx
    dsimp only [g,mode]
    rw [show -(s+m)-1/2 = -s-1/2-m by ring,Complex.cpow_sub (-s-1/2) (m:ℂ)
      (Complex.slitPlane_ne_zero (slit hx)),Complex.cpow_natCast,div_pow]
    ring
  rw [Singularity.coeff,he.iteratedDeriv_eq n,← Singularity.coeff,
    Singularity.coeff_monomial (f := fun x => w m * g x) (analyticAt_const.mul ha),Singularity.coeff_const_mul]


private theorem amplitude_sum (s : ℂ) (w : ℕ → ℂ) (f : ℂ → ℂ) {x : ℂ}
    (h : Summable (fun m => mode s w m x)) :
    HasSum (fun m => mode s w m x * f x) (amplitude s w x * f x) := by
  unfold amplitude
  rw [← tsum_mul_left]
  exact h.hasSum.mul_right _

private theorem mode_product (s : ℂ) (w : ℕ → ℂ) {f : ℂ → ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 R))
    (hR : R ∈ Ioo (0:ℝ) 1) {b : ℕ → ℝ} (hb : Summable b)
    (h : ∀ m, ∀ x ∈ closedBall (0:ℂ) R, ‖mode s w m x‖ ≤ b m) (n : ℕ) :
    Singularity.coeff (fun x => amplitude s w x * f x) 0 n =
      ∑ m ∈ range (n+1), w m * Singularity.coeff
        (fun x : ℂ => (1-x)^(-(s+m)-1/2) * f x) 0 (n-m) := by
  obtain ⟨K,hK⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hf.continuousOn
  have ha (m : ℕ) : AnalyticOnNhd ℂ (fun x => mode s w m x * f x) (closedBall 0 R) :=
    ((mode_analytic s w m).mono (closedBall_subset_ball hR.2)).mul hf
  have hs := Singularity.coeff_sum hR.1 ha (hb.mul_right K)
    (fun m x hx => by
      rw [norm_mul]
      exact mul_le_mul (h m x hx) (hK x hx) (norm_nonneg _)
        ((norm_nonneg _).trans (h m x hx)))
    (fun x hx => amplitude_sum s w f (Summable.of_norm_bounded hb (fun m => h m x hx))) n
  simp_rw [mode_coeff (hf _ (mem_closedBall_self hR.1.le))] at hs
  have he := hs.tsum_eq.symm
  rw [tsum_eq_sum (s := range (n+1))] at he
  · exact he.trans (sum_congr rfl fun m hm => ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hm)))
  · intro m hm
    exact ite_eq_right (fun hmn => hm (mem_range.mpr (Nat.lt_succ_of_le hmn)))


private theorem mode_reduce (s X : ℂ) {m n : ℕ} (hm : m ≤ n) :
    Singularity.coeff (fun x : ℂ => (1-x)^(-(s+m)-1/2) *
      (Complex.exp (X*x) * M (s+n) (X*(1-x)))) 0 (n-m) =
      binom s m (n-m) * M (s+m) X := by
  have h := angular_coeff (s+m) X (n-m)
  simpa only [mul_assoc,add_assoc s (m:ℂ),← Nat.cast_add, Nat.add_sub_of_le hm,
    binom,Nat.cast_zero,add_zero] using h


/-- `lem:angular`. All modes together give exactly the rescaled
coefficient B_n after the Kummer transformation. -/
theorem weighted_coeff {s l : ℂ} {w : ℕ → ℂ} {R W ε : ℝ}
    (hR : 0 < R) (he : R*(1+Real.exp ε) < 1) (hW : 0 ≤ W)
    (hs : ‖s+1/2‖ ≤ 1) (hl : l ≠ 0) (hw : ∀ m : ℕ, ‖w m‖ ≤ W*Real.exp (ε*m))
    (c : ℂ) (n : ℕ) :
    Singularity.coeff (fun x : ℂ => amplitude s w x *
      (Complex.exp (l*c/2*x) * M (s+n) (l*c/2*(1-x)))) 0 n =
      l^s * (B s l c w n * l^n) := by
  obtain ⟨u,hu,hb⟩ := amplitude_majorant ε R W hR he hW
  let X := l*c/2
  have hf : AnalyticOnNhd ℂ
      (fun x : ℂ => Complex.exp (X*x) * M (s+n) (X*(1-x))) (closedBall 0 R) := by
    intro x _
    exact (analyticAt_const.mul analyticAt_id).cexp.mul (analytic_M analyticAt_const
      (analyticAt_const.mul (analyticAt_const.sub analyticAt_id)))
  rw [mode_product s w hf ⟨hR,amplitude_radius hR he⟩ hu (hb s w hs hw),
    B,act,Finset.sum_mul,Finset.mul_sum]
  refine sum_congr rfl fun m hm => ?_
  have hm' := Nat.le_of_lt_succ (mem_range.mp hm)
  rw [mode_reduce s X hm',entry,Nat.add_sub_of_le hm',Complex.cpow_sub (-s) (n:ℂ) hl,
    Complex.cpow_natCast,Complex.cpow_neg]
  change w m * (binom s m (n-m) * M (s+m) X) = _
  have hn := Complex.cpow_ne_zero_iff.mpr (Or.inl hl : l ≠ 0 ∨ s = 0)
  unfold X
  field_simp

end CLRT.Kummer
