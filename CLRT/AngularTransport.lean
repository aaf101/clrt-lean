module

public import CLRT.AngularCoeffBinom
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Change of scale for the angular coefficients

All matrix calculations for `eq:transport` are finite. Indices are
the column m and offset j, so the row is m+j.
-/

@[expose] public section
noncomputable section
open Finset
namespace CLRT.Kummer

/-- Product formula for two successive generalized binomial factors. -/
theorem binom_split (s : ℂ) (m j : ℕ) {i : ℕ} (hi : i ≤ j) :
    binom s m i * binom s (m+i) (j-i) = binom s m j * (j.choose i : ℂ) := by
  have he : (j.choose i : ℂ) * (i.factorial : ℂ) * ((j-i).factorial : ℂ) =
      (j.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  have hf : (ascPochhammer ℂ i).eval (s+m+1/2) *
      (ascPochhammer ℂ (j-i)).eval (s+↑(m+i)+1/2) = (ascPochhammer ℂ j).eval (s+m+1/2) := by
    conv_rhs => rw [← Nat.add_sub_of_le hi,← ascPochhammer_mul,Polynomial.eval_mul,
      Polynomial.eval_comp]
    simp only [Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_natCast,Nat.cast_add]
    ring_nf
  unfold binom
  rw [div_mul_div_comm,hf,div_mul_eq_mul_div]
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  rw [← he]
  ring

/-- `eq:transport`. Entries of the transformation P at fixed scale. -/
def entry (s l : ℂ) (m j : ℕ) := l^(-s-↑(m+j) : ℂ) * binom s m j

/-- `eq:transport`. The change from scale l+r to l. -/
def transport (s l r : ℂ) (m j : ℕ) :=
  (l/(l+r))^(s+m : ℂ) * binom s m j * (-r/(l+r))^j

private theorem re_ne {l : ℂ} (h : 0 < l.re) : l ≠ 0 := by
  intro he
  simp [he] at h

private theorem ratio_pow {l L : ℂ} (hl : 0 < l.re) (hL : 0 < L.re) (s : ℂ) :
    (l/L)^s = l^s / L^s := by
  have h₁ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl hl))
  have h₂ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl hL))
  have hlog : Complex.log (l/L) = Complex.log l - Complex.log L := by
    have he : Complex.exp (Complex.log l - Complex.log L) = l/L := by
      rw [Complex.exp_sub,Complex.exp_log (re_ne hl),Complex.exp_log (re_ne hL)]
    rw [← he,Complex.log_exp] <;>
      simp only [Complex.sub_im,Complex.log_im] <;> linarith
  rw [Complex.cpow_def_of_ne_zero (div_ne_zero (re_ne hl) (re_ne hL)),
    Complex.cpow_def_of_ne_zero (re_ne hl),Complex.cpow_def_of_ne_zero (re_ne hL),
    hlog,sub_mul,Complex.exp_sub]

private theorem scale_factor {l r : ℂ} (hl : 0 < l.re) (hL : 0 < (l+r).re)
    (s : ℂ) (m j : ℕ) :
    l^(-s-↑(m+j) : ℂ) * (l/(l+r))^(s+m : ℂ) =
      (l+r)^(-s-↑(m+j) : ℂ) * ((l+r)/l)^j := by
  have he (z : ℂ) (hz : z ≠ 0) :
      z^(-s-↑(m+j) : ℂ) = (z^(s+m : ℂ) * z^j)⁻¹ := by
    rw [Nat.cast_add,show -s-((m:ℂ)+j) = -(s+m+j) by ring,Complex.cpow_neg,
      Complex.cpow_add _ _ hz,Complex.cpow_natCast]
  have hn := Complex.cpow_ne_zero_iff (x := l) (y := s+m) |>.mpr (.inl (re_ne hl))
  rw [he _ (re_ne hl),he _ (re_ne hL),ratio_pow hl hL,div_pow]
  have hne := re_ne hL
  simp only [div_eq_mul_inv,mul_inv_rev]
  rw [show (l^j)⁻¹ * (l^(s+m : ℂ))⁻¹ * (l^(s+m : ℂ) * ((l+r)^(s+m : ℂ))⁻¹) =
      (l^j)⁻¹ * ((l+r)^(s+m : ℂ))⁻¹ by rw [mul_assoc,inv_mul_cancel_left₀ hn]]
  field_simp

/-- `eq:transport` in product form. After multiplication by the
lower triangular matrix at l, the proposed transport gives exactly
the coefficient at scale l+r. -/
theorem transport_product {l r : ℂ} (hl : 0 < l.re) (hL : 0 < (l+r).re)
    (s : ℂ) (m j : ℕ) :
    ∑ i ∈ range (j+1), entry s l (m+i) (j-i) * transport s l r m i =
      entry s (l+r) m j := by
  let x := -r/(l+r)
  have he (i : ℕ) (hi : i ∈ range (j+1)) :
      entry s l (m+i) (j-i) * transport s l r m i =
        entry s (l+r) m j * ((l+r)/l)^j * (x^i * (1:ℂ)^(j-i) * (j.choose i : ℂ)) := by
    have hi' := Nat.lt_succ_iff.mp (mem_range.mp hi)
    unfold entry transport x
    rw [Nat.add_assoc,Nat.add_sub_of_le hi',one_pow]
    calc
      _ = (l^(-s-↑(m+j) : ℂ) * (l/(l+r))^(s+m : ℂ)) *
          (binom s m i * binom s (m+i) (j-i)) * (-r/(l+r))^i := by ring
      _ = _ := by rw [binom_split s m j hi',scale_factor hl hL s m j]; ring
  rw [sum_congr rfl he,← Finset.mul_sum,← add_pow,mul_assoc,← mul_pow]
  have hx : (l+r)/l * (x+1) = 1 := by
    have h := re_ne hl
    have h' := re_ne hL
    unfold x
    field_simp
    ring
  rw [hx,one_pow,mul_one]

/-- Apply a lower triangular array stored by column and offset. -/
def act (A : ℕ → ℕ → ℂ) (b : ℕ → ℂ) (n : ℕ) :=
  ∑ m ∈ range (n+1), A m (n-m) * b m

private theorem triangle_sum (f : ℕ → ℕ → ℂ) (n : ℕ) :
    ∑ k ∈ range (n+1), ∑ m ∈ range (k+1), f k m =
    ∑ m ∈ range (n+1), ∑ i ∈ range (n-m+1), f (m+i) m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    conv_rhs => rw [sum_range_succ]
    rw [sum_range_succ (fun m => f (n+1) m),← add_assoc,← sum_add_distrib]
    simp only [Nat.sub_self,zero_add,range_one,sum_singleton,add_zero]
    congr 1
    apply sum_congr rfl
    intro m hm
    rw [mem_range] at hm
    rw [show n+1-m = n-m+1 by omega,sum_range_succ _ (n-m+1),show m+(n-m+1) = n+1 by omega]

/-- `eq:transport` applied to an arbitrary sequence, without
a boundedness or summability assumption. -/
theorem transport_act {l r : ℂ} (hl : 0 < l.re) (hL : 0 < (l+r).re)
    (s : ℂ) (b : ℕ → ℂ) :
    act (entry s l) (act (transport s l r) b) = act (entry s (l+r)) b := by
  funext n
  unfold act
  simp_rw [Finset.mul_sum]
  rw [triangle_sum (fun k m => entry s l k (n-k) * (transport s l r m (k-m) * b m))]
  apply sum_congr rfl
  intro m hm
  rw [← transport_product hl hL s m (n-m),sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [← Nat.sub_sub,Nat.add_sub_cancel_left,mul_assoc]

/-- Invertibility in `eq:transport` uses only the nonzero diagonal. -/
theorem act_injective {l : ℂ} (hl : l ≠ 0) (s : ℂ) :
    Function.Injective (act (entry s l)) := by
  intro b c h
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have he := congrFun h n
    simp only [act,sum_range_succ,Nat.sub_self] at he
    have hf : ∑ m ∈ range n, entry s l m (n-m) * b m =
        ∑ m ∈ range n, entry s l m (n-m) * c m := by
      apply sum_congr rfl
      exact fun m hm => congrArg _ (ih m (mem_range.mp hm))
    rw [hf,add_right_inj] at he
    refine mul_left_cancel₀ ?_ he
    simp [entry,binom,Complex.cpow_ne_zero_iff.mpr (Or.inl hl)]

end CLRT.Kummer
