module

public import CLRT.AnnulusCriticalEuler
public import CLRT.AnnulusCriticalSeriesDefs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Global estimates for the squared-radius Taylor polynomial in `sec:rapid`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff
namespace CLRT.Annulus
open Real

variable {C x y a b B : ℝ} {ν J : ℕ} {U : ℝ → ℝ}

namespace Critical

variable {v l t Y : ℝ}

theorem bounded (h : RegularProfile ν U) : ∃ K : ℝ, 0 < K ∧ ∀ t, |U t| ≤ K := by
  obtain ⟨K,hK,hh⟩ := h.uniform 0
  simp only [iteratedDeriv_zero,Nat.add_zero] at hh
  refine ⟨K,hK,fun t => ?_⟩
  rcases le_or_gt t 1 with ht|ht
  · rw [h.left t ht,abs_zero]; exact hK.le
  exact (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ ht.le)).trans (hh t (by linarith))


theorem approx_outside (h : RegularProfile ν U) (N : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ x > 0, ∀ v Y : ℝ, 1 ≤ Y → |v| ≤ Y →
      |approximation U N x v| * x^ν ≤ K * Y^(N+1) := by
  choose D hD hd using fun j => (euler_regular h j).uniform 0
  simp only [iteratedDeriv_zero,Nat.add_zero] at hd
  let c := fun j => D j / j.factorial
  have hc (j : ℕ) : 0 < c j := div_pos (hD j) (by positivity)
  let A := ∑ j ∈ Finset.range (N+1), c j
  have hA : 0 ≤ A := Finset.sum_nonneg (fun j _ => (hc j).le)
  refine ⟨A+1,by positivity,fun x hx v Y hY hv => ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (pow_nonneg (by positivity) _))
  apply (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (pow_pos hx ν).le).trans
  unfold A
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  rw [abs_mul,abs_pow,abs_div,Nat.abs_cast]
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) hv j
  have h₂ := h₁.trans (pow_le_pow_right₀ hY (Finset.mem_range.mp hj).le)
  rw [mul_assoc,div_mul_eq_mul_div,mul_comm (c j)]
  exact mul_le_mul h₂ (div_le_div_of_nonneg_right (hd j x hx.le) (by positivity))
    (by positivity) (by positivity)


theorem approx_global (h : RegularProfile ν U) (N : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ B ≥ (2:ℝ), ∀ x ≥ (1/2:ℝ), ∀ l ≥ 2*x,
    ∀ v Y : ℝ, 1 ≤ Y → 2*|v| ≤ (1/(B*x))*Y →
      |scaled U B l (B*x*√(1+v)) - approximation U N x v| * x^ν ≤
        K * Y^(ν+(N+1)) * (1/(B*x))^(N+1) := by
  obtain ⟨K,hK,hk⟩ := approx_local h N
  obtain ⟨M,hM,hm⟩ := approx_outside h N
  obtain ⟨P,hP,hp⟩ := bounded h
  refine ⟨K+(P+M),by positivity,fun B hB x hx l hl v Y hY hv => ?_⟩
  have hx₀ : 0 < x := by linarith
  have hB₀ : 0 < B := by linarith
  have hl₀ : 0 < l := by linarith
  let z := 1/(B*x)*Y
  have hz : 0 < z := by unfold z; positivity
  have hz' : |v| ≤ z := by unfold z; linarith [abs_nonneg v]
  have he : (K+(P+M))*Y^(ν+(N+1))*(1/(B*x))^(N+1) =
      (K+(P+M))*Y^ν*z^(N+1) := by unfold z; rw [pow_add,mul_pow]; ring
  rw [he]
  rcases le_or_gt |v| (1/2) with hv₁|hv₁
  · have hr : √(1+v) ≤ 2 := sqrt_le_iff.mpr ⟨by norm_num,by linarith [(abs_le.mp hv₁).2]⟩
    have hr₁ : B*x*√(1+v) ≤ B*l := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hr hx₀.le).trans ((mul_comm _ _).trans_le hl)) hB₀.le
    rw [scaled,taper_eq_one (by positivity) hr₁,one_mul,mul_assoc,mul_div_cancel_left₀ _ hB₀.ne']
    apply (hk x hx₀ v hv₁).trans
    have hb : K ≤ (K+(P+M))*Y^ν := (le_add_of_nonneg_right (by positivity : 0 ≤ P+M)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hY))
    exact mul_le_mul hb (pow_le_pow_left₀ (abs_nonneg _) hz' _) (by positivity) (by positivity)
  · have hz₀ : 1 ≤ z := by unfold z; linarith
    have hxy : x ≤ Y := by
      have hh := hz₀
      unfold z at hh
      rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)] at hh
      nlinarith
    have hU : |scaled U B l (B*x*√(1+v))| ≤ P := by
      rw [scaled,abs_mul,abs_of_nonneg (taper_range _ _).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (taper_range _ _).2).trans (hp _)
    apply (mul_le_mul_of_nonneg_right (abs_sub _ _) (pow_pos hx₀ ν).le).trans
    rw [add_mul]
    have h₁ := mul_le_mul hU (pow_le_pow_left₀ hx₀.le hxy ν) (by positivity) hP.le
    apply (add_le_add h₁ (hm x hx₀ v z hz₀ hz')).trans
    have h₂ : P*Y^ν ≤ P*Y^ν*z^(N+1) :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ hz₀)
    have h₃ : M*z^(N+1) ≤ M*Y^ν*z^(N+1) := by
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hM.le (one_le_pow₀ hY)) (by positivity)
    nlinarith only [h₂,h₃,mul_nonneg (mul_nonneg hK.le (pow_nonneg (by positivity : 0 ≤ Y) ν))
      (pow_nonneg hz.le (N+1))]

end Critical
end CLRT.Annulus

