module
public import CLRT.AnnulusTailBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric Real WithLp
namespace CLRT.Annulus.Tail
open Conditional (gaussian)
open FirstOrder

variable {n k J : ℕ} {α a M R δ B : ℝ} {W : ℝ → ℝ}

variable {K : Columns (n+2) → ℝ} {m : ℕ} {A : ℝ}


/-- A squared logarithm in the Gaussian cost absorbs any polynomial
volume factor and any requested inverse power. -/
theorem log_absorb (P N : ℕ) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ B : ℝ in atTop, C * B^P * exp (-((log B)^2/4)/8) ≤ 1/B^N := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop C,
    tendsto_log_atTop.eventually (eventually_ge_atTop (32*((P:ℝ)+N+1)))] with B hB hh h
  have hb := zero_lt_one.trans_le hB
  rw [le_div_iff₀ (pow_pos hb N),← log_le_log_iff (by positivity) zero_lt_one,
    log_one,log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul hC.ne' (by positivity),log_pow,log_pow,log_exp]
  nlinarith only [log_le_log hC hh,mul_le_mul_of_nonneg_right h (log_nonneg hB)]

theorem tail_distance (hB : 1 ≤ B) {p : Columns (n+2)} {r t : ℝ}
    (hr : B ≤ r) (ht : r+B/2 ≤ t)
    (h : (log B)^2 ≤ colSq p.1 ∨ strength p.2 ≤ B/2 ∨ t ≤ strength p.2) :
    (log B)^2/4 ≤ colSq p.1 + (strength p.2-r)^2 := by
  have hs : 0 ≤ colSq p.1 := by rw [←strength_sq]; positivity
  have hh : log B/2 ≤ B/2 := by linarith only [log_le_sub_one_of_pos (zero_lt_one.trans_le hB)]
  have hl := div_nonneg (log_nonneg hB) (by norm_num : (0:ℝ)≤2)
  rcases h with h|h|h
  · linarith only [h,sq_nonneg (log B),sq_nonneg (strength p.2-r)]
  · have h₁ : log B/2 ≤ r - strength p.2 := by linarith only [hr,hh,h]
    nlinarith only [hs,pow_le_pow_left₀ hl h₁ 2]
  · have h₁ : log B/2 ≤ strength p.2-r := by linarith only [ht,hh,h]
    nlinarith only [hs,pow_le_pow_left₀ hl h₁ 2]

theorem exterior_generic (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (N D m : ℕ) (A : ℝ) (hM : 0 < M) :
    ∀ᶠ B : ℝ in atTop, ∀ W : ℝ → ℝ, ∀ K : Columns (n+2) → ℝ,
      Envelope K A W m → (∀ r, 0 ≤ r → W r ≤ M) →
      (∀ r, 0 ≤ r → W r ≠ 0 → r ∈ Icc B (2*B^D)) →
      ∀ t : ℝ, 2*B^D+B/2 ≤ t → ∀ E : Set (Columns (n+2)), MeasurableSet E →
        (∀ p ∈ E, (log B)^2 ≤ colSq p.1 ∨ strength p.2 ≤ B/2 ∨ t ≤ strength p.2) →
        (∫ p in E, cost K α p ∂reference (n+2)) ≤ 1/B^N := by
  let k := n+2+m
  have hc : 0 < exteriorConstant n α A * M * 2^k :=
    mul_pos (mul_pos (exteriorConstant_pos _ _ _) hM) (by positivity)
  filter_upwards [eventually_ge_atTop (1:ℝ),log_absorb (D*k) N hc] with B hB h W K hw hb hr t ht E he hE
  have hh := zero_lt_one.trans_le hB
  have hR : 0 < 2*B^D := by positivity
  apply (exterior_total hw hα he (δ := (log B)^2/4) _ hR hb _).trans
  · rw [mul_pow,← pow_mul,← mul_assoc]
    exact h
  · intro p hp r hu hn
    exact tail_distance hB (hr r hu hn).1 ((add_le_add_left (hr r hu hn).2 (B/2)).trans ht) (hE p hp)
  intro r hu
  by_contra hn
  exact hu.not_ge (hr r (hR.trans hu).le hn).2

/-- The quadratic mixture includes the taper annulus out to twice the
scale B^D. The error remains negligible beyond four times that scale. -/
theorem Q_exterior (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (N D : ℕ) (hD : 1 ≤ D)
    (hM : 0 < M) :
    ∀ᶠ B : ℝ in atTop, ∀ W : ℝ → ℝ, RadialWeight W →
      (∀ r, 0 ≤ r → W r ≤ M) → (∀ r, 0 ≤ r → W r ≠ 0 → r ∈ Icc B (2*B^D)) →
      ∀ E : Set (Columns (n+2)), MeasurableSet E →
        (∀ p ∈ E, (log B)^2 ≤ colSq p.1 ∨ strength p.2 ≤ B/2 ∨ 4*B^D ≤ strength p.2) →
        (∫ p in E, cost (quadratic W) α p ∂reference (n+2)) ≤ 1/B^N := by
  filter_upwards [exterior_generic n hα N D 2 5 hM,eventually_ge_atTop (1:ℝ)]
    with B h hB W hW hb hr
  apply h W _ (quadratic_env n hW) hb hr
  have hh := pow_le_pow_right₀ hB hD
  rw [pow_one] at hh
  linarith

end CLRT.Annulus.Tail
namespace CLRT.Annulus

variable {J : ℕ} {S : Finset ℝ} {f : ℝ → ℕ → ℝ → ℝ} {U : ℕ → ℝ → ℝ} {α : ℝ}

/-- For the linear mixture, the region beyond [B/2,3B] or with
squared S norm above the logarithmic cutoff costs less than any
inverse power. The bound holds uniformly on all measurable subsets. -/
theorem Profiles.L_exterior (h : Profiles J S f U) (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (a : ℝ) (ha : a ∈ S) (N : ℕ) :
    ∀ᶠ B : ℝ in atTop, ∀ E : Set (Columns (n+2)), MeasurableSet E →
      (∀ p ∈ E, (log B)^2 ≤ colSq p.1 ∨ strength p.2 ≤ B/2 ∨ 3*B ≤ strength p.2) →
      (∫ p in E, Tail.cost (tilted a (fun r => clipped J (f a) B (r/B))) α p
        ∂reference (n+2)) ≤ 1/B^N := by
  obtain ⟨M,hM,hm⟩ := h.clipped_bound a ha
  filter_upwards [Tail.exterior_generic n hα N 1 0 (exp (a^2)) hM,eventually_ge_atTop (1:ℝ)]
    with B he hB
  have hb := zero_lt_one.trans_le hB
  apply he _ _ (Tail.tilted_env n a (h.radial a ha hB))
    (fun r _ => hm B hB (r/B))
  · intro r _ hr
    have hh : r/B ∈ Ioo (1:ℝ) 2 := by_contra fun hx => hr (h.clipped_zero a ha B hx)
    rw [pow_one]
    exact ⟨(by simpa using ((lt_div_iff₀ hb).mp hh.1).le),((div_lt_iff₀ hb).mp hh.2).le⟩
  rw [pow_one]
  linarith

end CLRT.Annulus

