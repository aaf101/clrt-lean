module

public import CLRT.AnnulusQLinear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Truncating the quadratic expansion for each correction in Appendix F, `sec:rapid`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace CLRT.Annulus
open Finset (range)
open scoped ContDiff
variable {J : ℕ}

namespace Critical
variable {n m : ℕ}

variable {α : ℝ} {x B : ℝ}
  {G : ℕ → (ℝ → ℝ) → ℝ → ℝ} {f : ℝ → ℝ}

private theorem shrink_series (hB : 2 ≤ B) (hx : 1/2 ≤ x) {i : ℕ} (_hi : i ≤ J) :
    (1/(B*x)^2)^(J+1)*x^2 ≤ (4:ℝ)^J*(1/B^2)^(J+1-i) := by
  have hx' : 0 < x := by linarith
  have hB' : 1 ≤ B := by linarith
  have ht : (1:ℝ)/B^2 ≤ 1 :=
    div_le_one_of_le₀ (one_le_pow₀ hB') (sq_nonneg B)
  have hu : (1:ℝ)/x^2 ≤ 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have he : (1/(B*x)^2)^(J+1)*x^2 = (1/x^2)^J * (1/B^2)^(J+1) := by
    rw [mul_pow,div_mul_eq_div_div,div_pow _ (x^2),pow_succ (x^2)]
    field_simp
    rw [← mul_pow,mul_one_div_cancel (by positivity),one_pow]
  rw [he]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hu _)
    (pow_le_pow_of_le_one (by positivity) ht (Nat.sub_le _ _)) (by positivity) (by positivity)

private theorem row_tail {ν : ℕ} (hG : ∀ j, 0 < j → j ≤ J →
    RegularProfile (ν+2*j) (G j f)) {i : ℕ} (hi : i ≤ J) :
    ∃ K : ℝ, 0 < K ∧ ∀ B ≥ (2:ℝ), ∀ x ≥ (1/2:ℝ),
      |(∑ j ∈ range (J+1), (1/B^2)^j * G j f x) -
       (∑ j ∈ range (J+1-i), (1/B^2)^j * G j f x)| * x^(ν+2) ≤
      K * (1/B^2)^(J+1-i) := by
  let T := (range (J+1)).filter (fun j => J+1-i ≤ j)
  have h (j : ℕ) (hj : j ∈ T) :
      ∃ C : ℝ, 0 < C ∧ ∀ x ≥ (0:ℝ), |G j f x| * x^(ν+2) ≤ C := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hj
    have h₃ := Finset.mem_range.mp h₁
    have h₄ := (hG j (by omega) (by omega)).weaken (show ν+2 ≤ ν+2*j by omega)
    simpa only [Nat.add_zero,iteratedDeriv_zero] using h₄.uniform 0
  choose! C hC hc using h
  have hp : 0 ≤ ∑ j ∈ T, C j := Finset.sum_nonneg fun j hj => (hC j hj).le
  refine ⟨(∑ j ∈ T, C j) + 1,by positivity,?_⟩
  intro B hB x hx
  have hx' : 0 < x := by linarith
  have hB' : 1 ≤ B := by linarith
  have ht : (1:ℝ)/B^2 ≤ 1 :=
    div_le_one_of_le₀ (one_le_pow₀ hB') (sq_nonneg B)
  rw [Finset.sum_range_sub_sum_range (Nat.sub_le _ _)]
  apply (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (1/B^2)^j),mul_assoc,mul_comm (C j)]
  exact mul_le_mul (pow_le_pow_of_le_one (by positivity) ht (Finset.mem_filter.mp hj).2)
    (hc j hj x hx'.le) (by positivity) (by positivity)


private theorem row_estimate {F : (ℝ → ℝ) → ℝ → ℝ → ℝ → ℝ}
    (he : UniformExpansion n J F G)
    (hG : ∀ j, 0 < j → j ≤ J → RegularProfile (n+1+2*j) (G j f))
    (hf : RegularProfile (n+1) f) {i : ℕ} (hi : i ≤ J) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℝ in atTop, ∀ x ≥ (1/2:ℝ), ∀ l ≥ 2*x,
      |(1/B^2)^i * F f B l x -
       (∑ j ∈ range (J+1-i), (1/B^2)^(i+j) * G j f x)| * x^(n+1+2) ≤
      K * (1/B^2)^(J+1) := by
  obtain ⟨C,hC,hc⟩ := he f hf
  obtain ⟨D,hD,hd⟩ := row_tail hG hi
  refine ⟨C*4^J+D,by positivity,?_⟩
  filter_upwards [hc,eventually_ge_atTop (2:ℝ)] with B h₁ hB x hx l hl
  let H := ∑ j ∈ range (J+1), (1/B^2)^j * G j f x
  let T := ∑ j ∈ range (J+1-i), (1/B^2)^j * G j f x
  have hx' : 0 < x := by linarith
  have ht : |F f B l x - H| * x^(n+1+2) ≤ C*4^J * (1/B^2)^(J+1-i) := by
    rw [pow_add x,← mul_assoc]
    apply (mul_le_mul_of_nonneg_right (h₁ _ hx _ hl) (sq_nonneg x)).trans
    rw [mul_assoc,mul_assoc C]
    exact mul_le_mul_of_nonneg_left (shrink_series hB hx hi) hC.le
  have hu : |F f B l x - T| * x^(n+1+2) ≤ (C*4^J+D) * (1/B^2)^(J+1-i) := by
    rw [add_mul]
    apply (mul_le_mul_of_nonneg_right (abs_sub_le _ H _) (by positivity)).trans
    rw [add_mul]
    exact add_le_add ht (hd B hB x hx)
  have hT : (∑ j ∈ range (J+1-i), (1/B^2)^(i+j)*G j f x) = (1/B^2)^i*T := by
    simp only [T,pow_add,Finset.mul_sum,mul_assoc]
  rw [hT,← mul_sub,abs_mul,abs_of_nonneg (show 0 ≤ (1/B^2)^i by positivity),mul_assoc]
  exact (mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq (by
    rw [mul_left_comm,← pow_add,Nat.add_sub_of_le (by omega)])


/-- `sec:rapid`, F.3. After triangular cancellation, every omitted product
contains a strictly positive order of the differential operator. Thus its
spatial bound gains the two powers needed in the exterior integral. -/
theorem sum_error {F : (ℝ → ℝ) → ℝ → ℝ → ℝ → ℝ}
    (he : UniformExpansion n J F G)
    (hG : ∀ j, 0 < j → j ≤ J → ∀ f, RegularProfile (n+1) f →
      RegularProfile (n+1+2*j) (G j f))
    {A P : ℕ → ℝ → ℝ} (hp : ∀ j ≤ J, RegularProfile (n+1) (P j))
    (hz : ∀ j ≤ J, ∀ x > 0, A j x + ∑ i ∈ range (j+1), G (j-i) (P i) x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℝ in atTop, ∀ x ≥ (1/2:ℝ), ∀ l ≥ 2*x,
      |assembled J A B x + ∑ i ∈ range (J+1), (1/B^2)^i * F (P i) B l x| *
        x^(n+1+2) ≤ C * (1/B^2)^(J+1) := by
  have h (i : ℕ) (hi : i ∈ range (J+1)) :=
    row_estimate he (fun j hj hj' => hG _ hj hj' _ (hp i
      (Nat.le_of_lt_succ (Finset.mem_range.mp hi))))
      (hp i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
      (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  choose! K hK hk using h
  have ht : ∀ᶠ B : ℝ in atTop, ∀ i ∈ range (J+1),
      ∀ x ≥ (1/2:ℝ), ∀ l ≥ 2*x,
      |(1/B^2)^i * F (P i) B l x -
       (∑ j ∈ range (J+1-i), (1/B^2)^(i+j) * G j (P i) x)| * x^(n+1+2) ≤
      K i * (1/B^2)^(J+1) :=
    (eventually_all_finset _).mpr hk
  refine ⟨∑ i ∈ range (J+1), K i,Finset.sum_pos hK ⟨0,by simp⟩,?_⟩
  filter_upwards [ht] with B hB x hx l hl
  have hx' : 0 < x := by linarith
  have hsum : (∑ i ∈ range (J+1), ∑ j ∈ range (J+1-i),
      (1/B^2)^(i+j) * G j (P i) x) = -assembled J A B x := by
    rw [← Finset.sum_range_diag_flip (J+1)
      (fun i j => (1/B^2)^(i+j) * G j (P i) x), assembled,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hz' := hz j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) x hx'
    have he' : A j x = -∑ i ∈ range (j+1), G (j-i) (P i) x := eq_neg_of_add_eq_zero_left hz'
    rw [he',mul_neg,neg_neg,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  rw [add_comm,← sub_neg_eq_add,← hsum,← Finset.sum_sub_distrib]
  apply (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans
  rw [Finset.sum_mul,Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => hB i hi x hx l hl

end Critical
end CLRT.Annulus
