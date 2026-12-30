module

public import CLRT.CriticalLossDefs
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology CLRT.Volterra
namespace CLRT.ABC
variable {U : Set ℂ} {s F : ℂ → ℂ} {w : ℂ → ℕ → ℝ → ℂ}
  {ν ε D v t q ξ c d p : ℝ}

variable {n k i : ℕ} {α x η σ R : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}
  {ψ : Test (Columns (n+2))} {z : ℂ}

variable {P Q a K : ℝ}

private theorem exp_pair {y z : ℂ} {B : ℝ} (hy : ‖Complex.exp y‖ ≤ B)
    (hz : ‖Complex.exp z‖ ≤ B) :
    ‖Complex.exp y - Complex.exp z‖ ≤ 2 * ‖y-z‖ * B := by
  have hb := (norm_nonneg _).trans hz
  rcases le_total ‖y-z‖ 1 with h|h
  · have H : Complex.exp y - Complex.exp z = (Complex.exp (y-z) - 1)*Complex.exp z := by
      rw [sub_mul,← Complex.exp_add,sub_add_cancel,one_mul]
    rw [H,norm_mul]
    exact mul_le_mul (Complex.norm_exp_sub_one_le h) hz (norm_nonneg _) (by positivity)
  · exact (norm_sub_le _ _).trans ((add_le_add hy hz).trans
      (by nlinarith [mul_le_mul_of_nonneg_right h hb]))

private theorem exp_shift_bound {l : ℂ} (hl : ‖l‖ ≤ 3)
    (h : l.re ≤ a) (ha : 0 ≤ a) (hp : 0 ≤ P) (hq : 0 ≤ Q) :
    ‖Complex.exp (l*P)‖ ≤ Real.exp (a*P) ∧
    ‖Complex.exp (l*P) - Complex.exp (l*Q)‖ ≤ 6 * |P-Q| * Real.exp (a*max P Q) := by
  have he (p : ℝ) (hp : 0 ≤ p) : ‖Complex.exp (l*p)‖ ≤ Real.exp (a*p) := by
    rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h hp)
  refine ⟨he _ hp,(exp_pair ((he _ hp).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (le_max_left P Q) ha))) ((he _ hq).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_right P Q) ha)))).trans ?_⟩
  rw [← mul_sub,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  linarith [mul_le_mul_of_nonneg_right hl (abs_nonneg (P-Q))]

theorem loss_mul_diff {a b c d : ℂ} {A B C D : ℝ} (hac : ‖a-c‖ ≤ A) (hb : ‖b‖ ≤ B)
    (hc : ‖c‖ ≤ C) (hbd : ‖b-d‖ ≤ D) : ‖a*b-c*d‖ ≤ A*B+C*D := by
  rw [show a*b-c*d=(a-c)*b+c*(b-d) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_mul hac hb (norm_nonneg _) ((norm_nonneg _).trans hac))
    (mul_le_mul hc hbd (norm_nonneg _) ((norm_nonneg _).trans hc))

private def lagJ (s : ℂ → ℂ) (w : ℂ → ℕ → ℝ → ℂ) (z : ℂ) (i : ℕ) (P x ξ : ℝ) :=
  A s w z ξ x * (z-ξ)^i * Complex.exp ((z-ξ)*P)

private theorem lagJ_bound (i : ℕ) (hK : 0 < K)
    (hz : 1/2 ≤ z.re) (hn : ‖z‖ ≤ 2) (hξ : ξ ∈ Icc (0:ℝ) 1)
    (hx : 0 ≤ x) (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (hA : ‖A s w z ξ x‖ ≤ K) (hB : ‖A s w z ξ 0‖ ≤ K)
    (hAB : ‖A s w z ξ x - A s w z ξ 0‖ ≤ K*x) :
    ‖lagJ s w z i P x ξ‖ ≤ K*3^i * Real.exp (z.re*P) ∧
    ‖lagJ s w z i P x ξ - lagJ s w z i Q 0 ξ‖ ≤
      K*3^i * (x+6*|P-Q|) * Real.exp (z.re*max P Q) := by
  have hu : 0 ≤ z.re := by linarith
  have hl : ‖z-(ξ:ℂ)‖ ≤ 3 := (norm_sub_le _ _).trans (by
    rw [Complex.norm_real,Real.norm_of_nonneg hξ.1]
    linarith [hξ.2])
  have h₁ : ‖(z-(ξ:ℂ))^i‖ ≤ 3^i := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hl _
  have h₂ := exp_shift_bound hl (by simp [hξ.1] : (z-ξ).re ≤ z.re) hu hp hq
  have h₃ := h₂.1.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_left P Q) hu))
  unfold lagJ
  constructor
  · rw [norm_mul,norm_mul]
    exact mul_le_mul (mul_le_mul hA h₁ (norm_nonneg _) hK.le)
      h₂.1 (norm_nonneg _) (by positivity)
  · refine (loss_mul_diff (A := K*x*3^i) ?_ h₃ (C := K*3^i) ?_ h₂.2).trans_eq (by ring)
    · rw [← sub_mul,norm_mul]
      exact mul_le_mul hAB h₁ (norm_nonneg _) (by positivity)
    · rw [norm_mul]
      exact mul_le_mul hB h₁ (norm_nonneg _) hK.le

private theorem lagJ_integrable (h : CriticalBranch U s) (hw : Solution U F s w 1 D ν ε)
    (hv : 0 < v) (he : v*(1+Real.exp ε)<1) (hd : 0 < D) (hν : 0 < ν)
    (i : ℕ) (P : ℝ) (hz : z ∈ U) (hr : D < z.re) (hx : x ∈ Icc (0:ℝ) v) :
    IntegrableOn (fun ξ : ℝ => (ξ:ℂ)^(exponent ν z-1) * lagJ s w z i P x ξ) (Ioc 0 D) := by
  have hp : -1 < (exponent ν z-1).re := by
    rw [Complex.sub_re,Complex.one_re]
    linarith [exponent_pos hν (hd.trans hr)]
  have hi := (intervalIntegral.intervalIntegrable_cpow' (a := 0) (b := D) hp).1
  refine hi.mul_continuousOn_of_subset ?_ measurableSet_Ioc isCompact_Icc Ioc_subset_Icc_self
  exact lag_base_cont_lag (Or.inr ⟨rfl,rfl,h⟩ : LagBranch U s 1 1) hw hv he
    (f := id) (G := fun y => y^i) (fun _ _ => analyticAt_id) (fun _ _ => analyticAt_id.pow i)
    (z := fun _ => z) (P := fun _ => P) (x := fun _ => x) (ξ := id)
    continuousOn_const continuousOn_const continuousOn_const continuousOn_id
    (fun _ _ => hz) (fun _ _ => hr) (fun _ _ => hx) (fun _ hy => hy)

private theorem critical_power_bound (hν : 0 < ν) (hd : D ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 1/2 ≤ z.re → ∀ g : ℝ → ℂ, ∀ B : ℝ, 0 ≤ B →
      (∀ ξ ∈ Ioc (0:ℝ) D, ‖g ξ‖ ≤ B) →
      ‖∫ ξ in Ioc (0:ℝ) D, (ξ:ℂ)^(exponent ν z-1) * g ξ‖ ≤ C * B := by
  let y := ν/4-1
  let T := ∫ ξ in Ioc (0:ℝ) D, ξ^y
  refine ⟨max T 1,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  intro z hz g B hB hb
  have hy : -1 < y := by unfold y; linarith
  have hy' : y ≤ (exponent ν z-1).re := by
    simp only [y,exponent,Complex.div_ofNat_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero,Complex.sub_re,Complex.one_re]
    nlinarith
  have hi := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := D) hy).1
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) hB)
  unfold T
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (hi.mul_const _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with ξ hξ
  rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hξ.1]
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_ge hξ.1 (hξ.2.trans hd) hy')
    (hb ξ hξ) (norm_nonneg _) (Real.rpow_nonneg hξ.1.le _)

/-- Uniform control including the change in the phase argument of the lag
integrals at the critical scale in `eq:ABC`. -/
theorem critical_Ji_bound (h : CriticalBranch U s) (hw : Solution U F s w 1 D ν ε)
    (hd : D ∈ Ioo (0:ℝ) 1) (hν : 0 < ν) (hv : 0 < v) (he : v*(1+Real.exp ε)<1) (i : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ z ∈ U, D < z.re → 1/2 ≤ z.re → ‖z‖ ≤ 2 →
      ∀ P Q : ℝ, 0 ≤ P → 0 ≤ Q → ∀ x ∈ Icc (0:ℝ) v,
        ‖Ji s w ν D z i P x‖ ≤ K * Real.exp (z.re*P) ∧
        ‖Ji s w ν D z i P x - Ji s w ν D z i Q 0‖ ≤
          K * (x+6*|P-Q|) * Real.exp (z.re*max P Q) := by
  obtain ⟨K,hK,hk⟩ := h.A_lipschitz hw hv he
  obtain ⟨C,hC,hc⟩ := critical_power_bound hν hd.2.le
  refine ⟨C*(K*3^i),by positivity,?_⟩
  intro z hz hr hu hn P Q hp hq x hx
  have hx₀ : (0:ℝ) ∈ Icc 0 v := ⟨le_rfl,hv.le⟩
  have hb (ξ : ℝ) (hξ : ξ ∈ Ioc (0:ℝ) D) :=
    lagJ_bound i hK hu hn ⟨hξ.1.le,hξ.2.trans hd.2.le⟩ hx.1 hp hq
      (hk z hz ξ (Ioc_subset_Icc_self hξ) x hx).1
      (hk z hz ξ (Ioc_subset_Icc_self hξ) 0 hx₀).1
      (hk z hz ξ (Ioc_subset_Icc_self hξ) x hx).2
  have heq (y t : ℝ) : Ji s w ν D z i y t =
      ∫ ξ in Ioc (0:ℝ) D, (ξ:ℂ)^(exponent ν z-1) * lagJ s w z i y t ξ :=
    lag_eq s w ν hd.1 id (fun y => y^i) z y t
  rw [heq,heq]
  constructor
  · rw [mul_assoc C]
    exact hc z hu _ _ (by positivity) (fun ξ hξ => (hb ξ hξ).1)
  · rw [← integral_sub (lagJ_integrable h hw hv he hd.1 hν i P hz hr hx)
      (lagJ_integrable h hw hv he hd.1 hν i Q hz hr hx₀)]
    simp_rw [← mul_sub]
    rw [mul_assoc C,mul_assoc C]
    have := hx.1
    exact hc z hu (fun ξ => lagJ s w z i P x ξ - lagJ s w z i Q 0 ξ) _
      (by positivity) (fun ξ hξ => (hb ξ hξ).2)

end CLRT.ABC

