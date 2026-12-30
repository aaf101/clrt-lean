module

public import CLRT.AnnulusProfileBump
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Clipping the signed weights to nonnegative weights in `sec:rapid`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff
namespace CLRT.Annulus
open Real

variable {C x y a b B : ℝ} {ν J : ℕ} {U : ℝ → ℝ}

/-- A perturbation with the flatness needed for arbitrary-order clipping,
Appendix F.2 and F.3. -/
def Relative (P U : ℝ → ℝ) : Prop :=
  ∀ m : ℕ, ∃ A : ℝ, 0 < A ∧ ∀ x : ℝ, |U x|^(m+1) ≤ A * P x ^ m

theorem exponential_flat {d : ℝ} (hd : 0 < d) (n : ℕ) :
    exp (-d⁻¹) ≤ n.factorial * d^n := by
  have h := pow_div_factorial_le_exp d⁻¹ (by positivity) n
  rw [exp_neg]
  rw [inv_pow,div_eq_mul_inv,← mul_inv,inv_le_comm₀ (by positivity) (exp_pos _),
    mul_comm] at h
  exact h

theorem pole_relative {p u d K : ℝ} {j : ℕ} (hd : 0 < d) (hp : 0 ≤ p) (hK : 0 < K)
    (hu : |u| * d^j ≤ K*p) (hf : p ≤ exp (-d⁻¹)) (m : ℕ) :
    |u|^(m+1) ≤ K^(m+1) * (j*(m+1)).factorial * p^m := by
  apply le_of_mul_le_mul_right _ (pow_pos (pow_pos hd j) (m+1))
  rw [← mul_pow]
  apply (pow_le_pow_left₀ (by positivity) hu (m+1)).trans
  rw [mul_pow,pow_succ p,← pow_mul]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hf.trans (exponential_flat hd (j*(m+1)))) (pow_nonneg hp m))
    (pow_nonneg hK.le (m+1))).trans_eq (by ring)


theorem RegularBump.outside (hf : RegularBump U) (hx : x ∉ Ioo (1:ℝ) 2) :
    U x = 0 := by
  have h : ∀ t ∉ Icc (1:ℝ) 2, U t = 0 :=
    fun _ ht => Classical.byContradiction fun h => ht (hf.support h)
  rcases le_or_gt x 1 with hl|hl
  · exact tendsto_nhds_unique (hf.smooth.continuous.continuousWithinAt
      (x := x) (s := Iio x))
      (tendsto_const_nhds.congr'
        (Filter.Eventually.mono self_mem_nhdsWithin fun _ hy => (h _ fun hu =>
          (lt_of_lt_of_le hy hl).not_ge hu.1).symm))
  · have hu : 2 ≤ x := le_of_not_gt fun ht => hx ⟨hl,ht⟩
    exact tendsto_nhds_unique (hf.smooth.continuous.continuousWithinAt
      (x := x) (s := Ioi x))
      (tendsto_const_nhds.congr'
        (Filter.Eventually.mono self_mem_nhdsWithin fun _ hy => (h _ fun ht =>
          (lt_of_le_of_lt hu hy).not_ge ht.2).symm))

theorem RegularBump.relative (hf : RegularBump U) : Relative bump U := by
  obtain ⟨K,hK,j,h⟩ := hf.value
  intro m
  refine ⟨K^(m+1) * (j*(m+1)).factorial,by positivity,fun x => ?_⟩
  by_cases hx : x ∈ Ioo (1:ℝ) 2
  · exact pole_relative (mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))
      (bump_nonneg _) hK (h _ hx) (bump_formula hx).le m
  · rw [hf.outside hx,abs_zero,zero_pow (by omega : m+1 ≠ 0)]
    exact mul_nonneg (by positivity) (pow_nonneg (bump_nonneg _) _)


variable {P V : ℝ → ℝ}

theorem Relative.left_mul (h : Relative P U) (ha : 0 < a) :
    Relative (fun x => a * P x) U := by
  intro m
  obtain ⟨K,hK,h⟩ := h m
  refine ⟨K/a^m,by positivity,fun x => (h x).trans_eq ?_⟩
  rw [mul_pow,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero m ha.ne')]

theorem Relative.abs (h : Relative P U) : Relative P (fun x => |U x|) := by
  simpa [Relative] using h

theorem Relative.add (hP : ∀ x, 0 ≤ P x) (h : Relative P U) (g : Relative P V) :
    Relative P (fun x => U x + V x) := by
  intro m
  obtain ⟨A,hA,h⟩ := h m
  obtain ⟨D,hD,g⟩ := g m
  refine ⟨2^(m+1) * max A D,by positivity,fun x => ?_⟩
  have hl : |U x + V x| ≤ 2*max |U x| |V x| := (abs_add_le _ _).trans
    (by rw [two_mul];exact add_le_add (le_max_left _ _) (le_max_right _ _))
  apply (pow_le_pow_left₀ (abs_nonneg _) hl (m+1)).trans
  rw [mul_pow,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases max_choice |U x| |V x| with hh|hh
  · rw [hh]
    exact (h x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (hP x) _))
  · rw [hh]
    exact (g x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (hP x) _))

def assembled (J : ℕ) (P : ℕ → ℝ → ℝ) (B x : ℝ) :=
  ∑ i ∈ Finset.range (J+1), (1/B^2)^i * P i x


variable {A : ℕ → ℝ → ℝ}

private theorem relative_sum (hP : ∀ x, 0 ≤ A 0 x)
    (h : ∀ i < J, Relative (A 0) (A (i+1))) :
    Relative (A 0) (fun x => ∑ i ∈ Finset.range J, |A (i+1) x|) := by
  induction J with
  | zero =>
    intro m
    refine ⟨1,one_pos,fun x => ?_⟩
    simpa using (pow_nonneg (hP x) m)
  | succ J ih =>
    simp only [Finset.sum_range_succ]
    exact Relative.add hP (ih fun i hi => h i (by omega))
      (h J (Nat.lt_succ_self _)).abs

private theorem correction_lower (J : ℕ) (A : ℕ → ℝ → ℝ) (hB : 1 ≤ B) (x : ℝ) :
    A 0 x - (1/B^2) * (∑ i ∈ Finset.range J, |A (i+1) x|) ≤ assembled J A B x := by
  have h₀ : 0 ≤ 1/B^2 := by positivity
  have h₁ : 1/B^2 ≤ 1 := by rw [one_div];exact inv_le_one_of_one_le₀ (one_le_pow₀ hB)
  rw [assembled,Finset.sum_range_succ',pow_zero,one_mul,add_comm
    (∑ i ∈ Finset.range J, (1 / B ^ 2) ^ (i + 1) * A (i + 1) x),sub_eq_add_neg,
    Finset.mul_sum,← Finset.sum_neg_distrib]
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro i _
  have ht : (1/B^2)^(i+1) ≤ 1/B^2 := pow_le_of_le_one h₀ h₁ (by omega)
  exact (abs_le.mp ((abs_mul _ _).trans_le
    (mul_le_mul_of_nonneg_right ((abs_of_nonneg (pow_nonneg h₀ (i+1))).trans_le ht)
      (abs_nonneg _)))).1


private theorem clip_scalar {m : ℕ} {p g s K : ℝ} (hp : 0 ≤ p) (hK : 0 < K)
    (hg : |g|^(m+1) ≤ K * p^m) (hB : 0 < B) (hs : p - (1/B^2)*g ≤ s) :
    max (-s) 0 ≤ K/(B^2)^(m+1) := by
  refine max_le ?_ (by positivity)
  rcases le_or_gt 0 s with hn|hn
  · exact (neg_nonpos.mpr hn).trans (by positivity)
  have ht : p < g/B^2 := by
    rw [one_div,inv_mul_eq_div] at hs
    linarith
  have hgp : 0 < g := (div_pos_iff_of_pos_right (sq_pos_of_pos hB)).mp (hp.trans_lt ht)
  have hh : g^(m+1) ≤ K * (g/B^2)^m :=
    (congrArg (fun u => u^(m+1)) (abs_of_pos hgp).symm).trans_le
      (hg.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp ht.le m) hK.le))
  have hl : g ≤ K / (B^2)^m := by
    rw [pow_succ',div_pow,← mul_div_assoc,mul_div_right_comm] at hh
    exact le_of_mul_le_mul_right hh (pow_pos hgp m)
  rw [one_div,inv_mul_eq_div] at hs
  apply (show -s ≤ g/B^2 by linarith only [hs,hp]).trans
  rw [pow_succ (B^2) m,← div_div]
  exact div_le_div_of_nonneg_right hl (sq_nonneg _)

/-- Clipping is uniformly negligible to all orders, before integration.
The same estimate applies to the ordinary and critical weights, `sec:rapid`. -/
theorem clip_bound (hP : ∀ x, 0 ≤ A 0 x)
    (h : ∀ i < J, Relative (A 0) (A (i+1))) (m : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ B ≥ (1:ℝ), ∀ x : ℝ,
      max (-assembled J A B x) 0 ≤ K/(B^2)^(m+1) := by
  obtain ⟨K,hK,hg⟩ := relative_sum hP h m
  exact ⟨K,hK,fun B hB x => clip_scalar (hP x) hK (hg x)
    (zero_lt_one.trans_le hB) (correction_lower J A hB x)⟩


theorem bump_clip {p : ℝ} (hp : 0 < p) (hP : ∀ x, A 0 x = p * bump x)
    (h : ∀ i < J, RegularBump (A (i+1))) (m : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ B ≥ (1:ℝ), ∀ x : ℝ,
      max (-assembled J A B x) 0 ≤ K/(B^2)^(m+1) :=
  clip_bound (fun x => (hP x).symm ▸ mul_nonneg hp.le (bump_nonneg x))
    (fun i hi => by rw [funext hP]; exact (h i hi).relative.left_mul hp) m

end CLRT.Annulus

