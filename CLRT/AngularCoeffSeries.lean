module

public import CLRT.AngularCoeff
public import CLRT.LaplaceOrigin
public import CLRT.SingularitySeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Normal convergence and shifts for the infinite series in `lem:angular`. -/

@[expose] public section
noncomputable section
open Set Metric Filter Topology MeasureTheory Finset
namespace CLRT.Singularity

private theorem count_eq {f : ℕ → ℂ} (hi : Integrable f Measure.count) :
    (∫ i, f i ∂Measure.count) = ∑' i, f i := by
  rw [integral_countable hi]
  simp [Measure.real]

/-- Under a summable disk bound one may extract a given Taylor
coefficient term by term, including a series presented by its sum. -/
theorem coeff_sum {F : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {R : ℝ} {b : ℕ → ℝ}
    (hR : 0 < R) (ha : ∀ j, AnalyticOnNhd ℂ (F j) (closedBall 0 R))
    (hb : Summable b) (h : ∀ j, ∀ z ∈ closedBall (0:ℂ) R, ‖F j z‖ ≤ b j)
    (hg : ∀ z ∈ closedBall (0:ℂ) R, HasSum (fun j => F j z) (g z)) (n : ℕ) :
    HasSum (fun j => coeff (F j) 0 n) (coeff g 0 n) := by
  obtain ⟨hi,he⟩ := coeff_integral F (μ := Measure.count)
    (fun _ => (measurable_of_countable _).aestronglyMeasurable) hR ha
    (integrable_count_iff.mpr hb.norm) h n
  have hu : (fun z => ∫ j, F j z ∂Measure.count) =ᶠ[𝓝 0] g := by
    filter_upwards [closedBall_mem_nhds (0:ℂ) hR] with z hz
    have hs := hg z hz
    exact (count_eq (integrable_count_iff.mpr hs.summable.norm)).trans hs.tsum_eq
  rw [count_eq hi,coeff,hu.iteratedDeriv_eq n,← coeff] at he
  exact he ▸ (integrable_count_iff.mp hi).of_norm.hasSum


theorem coeff_monomial {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (m n : ℕ) :
    coeff (fun x : ℂ => x^m * f x) 0 n = if m ≤ n then coeff f 0 (n-m) else 0 := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    rcases n with _|n
    · simp [coeff]
    have h₁ : ((n:ℂ)+1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [coeff,Laplace.monomial_succ hf,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,
      mul_div_mul_left _ _ h₁,← coeff,ih]
    simp only [Nat.succ_le_succ_iff,Nat.succ_sub_succ_eq_sub]

theorem coeff_const_mul (c : ℂ) (f : ℂ → ℂ) (n : ℕ) :
    coeff (fun x => c * f x) 0 n = c * coeff f 0 n := by
  rw [coeff,iteratedDeriv_const_mul_field,coeff,mul_div_assoc]

theorem coeff_div (c : ℂ) (f : ℂ → ℂ) (n : ℕ) :
    coeff (fun x => f x / c) 0 n = coeff f 0 n / c := by
  simp_rw [div_eq_inv_mul,coeff_const_mul]

end CLRT.Singularity
