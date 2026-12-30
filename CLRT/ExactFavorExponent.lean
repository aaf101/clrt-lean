module

public import CLRT.ExactFavorShell
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The favorable exponent after subtracting both Gaussian costs in `sec:angular`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff
namespace CLRT.ExactFavor
open Real

open SlopeWindow Conditional
variable {x y d a b c C B r t z α H L E δ η ℓ l M R Q : ℝ} {n k : ℕ} {u : Fin (n+2) → ℝ}

/-- Rationalization step in `sec:angular`. -/
theorem rationalize (hℓ : 0 ≤ ℓ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : b + ℓ*a/2 ≤ r) :
    ℓ^2*a^2/2 ≤ r * (radius ℓ a b-b) := by
  obtain ⟨h₁,h₂⟩ := radius_mem hℓ ha hb
  have hm := mul_le_mul_of_nonneg_right
    (show radius ℓ a b + b ≤ 2*r by linarith) (sub_nonneg.mpr h₁)
  have he : radius ℓ a b ^ 2 = b^2 + ℓ^2*a^2 := sq_sqrt (by positivity)
  linarith only [hm,he]


/-- Uniform Gaussian cost on the one-unit window in `sec:angular`.
Putting L=0 recovers the stated 265/1152 coefficient. -/
theorem cost (hℓ : ℓ ∈ Icc (0:ℝ) (1/4)) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : 3*b ≤ a) (hL : 0 ≤ L)
    (hr : r ∈ Icc (b + ℓ*a/2) (b + ℓ*a/2 + L)) :
    ℓ^2*(r+1)^2/2 + (r+1-b)^2/2 ≤
      265/1152*ℓ^2*a^2 + (L+1)*a + (L+1)^2 := by
  obtain ⟨hl,hu⟩ := hℓ
  have hv := mul_le_mul_of_nonneg_right hu ha
  have hm := mul_nonneg hl ha
  have h₁ := pow_le_pow_left₀ (show 0 ≤ r+1 by linarith [hr.1])
    (show r+1 ≤ (11/24)*a + (L+1) by linarith [hr.2]) 2
  have h₂ := pow_le_pow_left₀ (show 0 ≤ r+1-b by linarith [hr.1])
    (show r+1-b ≤ ℓ*a/2 + (L+1) by linarith [hr.2]) 2
  have hs : ℓ^2 ≤ 1 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg ℓ),h₂,
      mul_le_mul_of_nonneg_right hs (show 0 ≤ a*(L+1) by positivity),
      mul_le_mul_of_nonneg_right hs (sq_nonneg (L+1)),
      mul_le_mul_of_nonneg_right hu (show 0 ≤ a*(L+1) by positivity),
      show 0 ≤ a*(L+1) by positivity]


theorem gainExp_lower (hℓ : ℓ ∈ Icc (0:ℝ) (1/4)) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : 3*b ≤ a) (hL : 0 ≤ L)
    (hr : r ∈ Icc (b + ℓ*a/2) (b + ℓ*a/2 + L)) :
    ℓ^2*a^2/4 - (L+1)*a - (L+1)^2 ≤ gainExp ℓ a b r := by
  have h₁ : r-b ≤ r+1-b := by linarith
  have h₂ : 0 ≤ r-b := by linarith only [hr.1,mul_nonneg hℓ.1 ha]
  unfold gainExp
  linarith only [cost hℓ ha hb hab hL hr,rationalize hℓ.1 ha hb hr.1,
    pow_le_pow_left₀ h₂ h₁ 2,mul_nonneg (sq_nonneg ℓ) (sq_nonneg a)]


/-- Polynomial losses on the selected shell in `sec:angular`. -/
theorem price_upper (n : ℕ) (hℓ : ℓ ∈ Icc (0:ℝ) (1/4)) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : 3*b ≤ a) (hL : 0 ≤ L)
    (hr : r ∈ Icc (b + ℓ*a/2) (b + ℓ*a/2 + L)) :
    (1+r^2)*price n ℓ a b r ≤ ((L+2)*(1+a))^(2*(n+7)) := by
  let D := (L+2)*(1+a)
  obtain ⟨hl,hu⟩ := hℓ
  have hD : 0 ≤ D := by unfold D; positivity
  have hv := mul_le_mul_of_nonneg_right hu ha
  have h₀ : r+2 ≤ D := by unfold D;linarith [hr.2,mul_nonneg hL ha]
  have hr' : 0 ≤ r := by linarith [hr.1,mul_nonneg hl ha]
  have h₁ : 1+r^2 ≤ D^2 := by nlinarith
  have h₂ : 1+ℓ^2*(r+1)^2 ≤ D^2 := by
    have hg : 0 ≤ ℓ*(r+1) := by positivity
    have hj : ℓ*(r+1) ≤ r+1 := mul_le_of_le_one_left (by positivity) (by linarith)
    nlinarith
  have h₃ : (r+1)^2 ≤ D^2 := by nlinarith
  have h₄ : 1+(r+1)*radius ℓ a b ≤ D^2 := by
    have hρ : radius ℓ a b ≤ D-1 := by
      refine (radius_mem hl ha hb).2.trans ?_
      unfold D; linarith [mul_nonneg hL ha]
    linarith [mul_le_mul_of_nonneg_left hρ (show 0 ≤ r+1 by positivity),
      mul_le_mul_of_nonneg_right h₀ hD]
  have hρ' : 0 ≤ radius ℓ a b := sqrt_nonneg _
  unfold price
  calc
    _ ≤ D^2*(D^2 * D^2 * (D^2)^(n+4)) := by gcongr
    _ = _ := by rw [pow_mul,show n+7=1+((1+1)+(n+4)) by omega];simp only [pow_add,pow_one];ring


private theorem square_linear (hℓ : 0 < ℓ) (D a : ℝ) :
    D*a ≤ ℓ^2*a^2/4 + D^2/ℓ^2 := by
  field_simp
  nlinarith only [sq_nonneg (ℓ^2*a-2*D)]


/-- The positive quadratic term pays for the polynomial loss and any
fixed linear exponent Q in `sec:angular`. -/
theorem absorb_price (n : ℕ) (hc : 0 < c) (hℓ : ℓ ∈ Ioo (0:ℝ) (1/4))
    (hL : 1 ≤ L) (Q : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 3*b ≤ a →
      let r := max L (b + ℓ*a/2)
      M * a^2 * exp (Q*a) ≤
        c * a^2 * exp (gainExp ℓ a b r) / ((1+r^2)*price n ℓ a b r) := by
  let p := 2*(n+7)
  let D := Q + (L+1) + (p:ℝ)
  let H := D^2/ℓ^2 + (L+1)^2
  have hL' := zero_le_one.trans hL
  refine ⟨c*exp (-H)/(L+2)^p,by positivity,?_⟩
  intro a b ha hb hab r
  have hr : r ∈ Icc (b + ℓ*a/2) (b + ℓ*a/2 + L) :=
    ⟨le_max_right _ _,max_le (le_add_of_nonneg_left
      (add_nonneg hb (div_nonneg (mul_nonneg hℓ.1.le ha) (by norm_num)))) (le_add_of_nonneg_right hL')⟩
  have hr' := hL.trans (le_max_left L (b + ℓ*a/2))
  have hr'' := price_pos n ℓ a b hr'
  have he : -H+Q*a + (p:ℝ)*a ≤ gainExp ℓ a b r := by
    refine le_trans ?_ (gainExp_lower ⟨hℓ.1.le,hℓ.2.le⟩ ha hb hab hL' hr)
    have hv := square_linear hℓ.1 D a
    unfold H D at *
    linarith only [hv]
  have hq : (1+r^2)*price n ℓ a b r ≤ (L+2)^p * exp ((p:ℝ)*a) := by
    refine le_trans (price_upper n ⟨hℓ.1.le,hℓ.2.le⟩ ha hb hab hL' hr) ?_
    rw [mul_pow,exp_natCast_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (show 1+a ≤ exp a by linarith [Real.add_one_le_exp a]) p) (by positivity)
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left hq (by positivity)) ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) (by positivity))
  rw [exp_add,exp_add]
  field_simp


/-- One conditional lower bound supplies a uniform global reserve in
the outer cone of `sec:angular`, including bounded signals. -/
theorem shell_gain (n : ℕ) (hc : 0 < c) (hℓ : ℓ ∈ Ioo (0:ℝ) (1/4))
    (hL : 1 ≤ L) (Q : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ a b : ℝ, 0 < a → 0 ≤ b → 3*b ≤ a →
    ∀ u : Fin (n+2) → ℝ, colSq u = 1 → ∀ f : ℝ → ℝ, Lower n ℓ L c a b f →
    Integrable (fun T => f (√(colSq T))) (gaussian (b • u)) →
    (∀ t, 0 ≤ f t) →
    M * a^2 * exp (Q*a) ≤ ∫ T, f (√(colSq T)) ∂gaussian (b • u) := by
  obtain ⟨K,hK,hf⟩ := favorable_shell n hc
  obtain ⟨M,hM,hm⟩ := absorb_price n hK hℓ hL Q
  refine ⟨M,hM,?_⟩
  intro a b ha hb hab u hu f h hi hp
  exact (hm a b ha.le hb hab).trans (hf hu hL (le_max_left _ _) h hi hp)

end CLRT.ExactFavor
