module
public import CLRT.AnnulusHull
public import CLRT.AnnulusThreshold
public import CLRT.AnnulusTaylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

import Mathlib.Tactic.FieldSimp

/-! The finite choice of shifts and positive weights in Appendix F.1 of `sec:rapid`. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Real
namespace CLRT.Annulus


variable {z p : ℝ} {ι : Type*} [Fintype ι]

private theorem lower_degree {j m : ℕ} (hz : 0 < z) (hj : 0 < j) (hl : j < m) :
    Tendsto (fun a : ℝ => coeff z j a / (Scalar.ratio a z * (a^2)^m)) atTop (𝓝 0) := by
  have hp : Tendsto (fun a : ℝ => (a⁻¹)^2) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2
  have h := (normalized hz hj).mul (hp.pow (m-j))
  rw [zero_pow (by omega : m-j ≠ 0),mul_zero] at h
  refine h.congr' (Eventually.of_forall fun a => ?_)
  rw [inv_pow,inv_pow,← div_eq_mul_inv,←div_mul_eq_div_div, mul_assoc,←pow_add,Nat.add_sub_of_le hl.le]

theorem independent (hz : 0 < z) (J : ι → ℕ) (hin : Function.Injective J)
    (hj : ∀ i, 0 < J i) (c : ι → ℝ) (hc : c ≠ 0) :
    ¬ ∀ a : ℝ, 0 < a → ∑ i, c i * coeff z (J i) a = 0 := by
  classical
  intro he
  let S := Finset.univ.filter fun i => c i ≠ 0
  have hs : S.Nonempty := by
    by_contra! h
    apply hc
    ext i
    by_contra hi
    have hh : i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _,hi⟩
    simp [h] at hh
  obtain ⟨i,hi,hm⟩ := S.exists_max_image J hs
  have hv : c i ≠ 0 := (Finset.mem_filter.mp hi).2
  let b := c i * (1/(2^(J i)*((J i).factorial:ℝ)))
  have hb : b ≠ 0 := mul_ne_zero hv (by positivity)
  have hl (l : ι) : Tendsto (fun a : ℝ => c l * coeff z (J l) a /
      (Scalar.ratio a z * (a^2)^(J i))) atTop (𝓝 (if l = i then b else 0)) := by
    by_cases h : l = i
    · subst l; simpa only [ite_true,b,mul_div_assoc] using (normalized hz (hj i)).const_mul (c i)
    rw [ite_eq_right h]
    by_cases hh : c l = 0
    · simp [hh]
    have hlt := lt_of_le_of_ne (hm l (Finset.mem_filter.2 ⟨Finset.mem_univ _,hh⟩)) (hin.ne h)
    simpa only [mul_zero,mul_div_assoc] using (lower_degree hz (hj l) hlt).const_mul (c l)
  have hv' := tendsto_finsetSum Finset.univ (fun l _ => hl l)
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,← Finset.sum_div] at hv'
  have ht : Tendsto (fun _ : ℝ => (0:ℝ)) atTop (𝓝 b) := by
    apply hv'.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with a ha
    rw [he a ha,zero_div]
  exact hb (tendsto_nhds_unique ht tendsto_const_nhds)

/-- The separating functional takes both signs, by applying this also to −c. -/
theorem positive_shift {j₀ : ℕ} (hz : 0 < z) (ht : 0 < j₀) (h : Cancels z p j₀)
    (J : ι → ℕ) (hin : Function.Injective J) (hj : ∀ i, j₀ ≤ J i)
    (c : ι → ℝ) (hc : c ≠ 0) : ∃ a : ℝ, 0 < a ∧ 0 < ∑ i, c i * coeff z (J i) a := by
  have hi (i : ι) := (h (J i) (hj i)).1.const_mul (c i)
  have he (i : ι) : Continuous (coeff z (J i)) :=
    continuous_iff_continuousAt.2 fun a => (analytic z (J i) a).continuousAt
  apply positive_point (p := p) _ _ _ (independent hz J hin (fun i => ht.trans_le (hj i)) c hc)
  · exact continuous_finsetSum _ fun i _ => continuous_const.mul (he i)
  · simpa only [IntegrableOn,Finset.sum_mul,mul_assoc] using
      (integrable_finsetSum (s := Finset.univ) (fun i _ => hi i))
  · simp only [Finset.sum_mul,mul_assoc]
    rw [integral_finsetSum _ (fun i _ => hi i)]
    apply Finset.sum_nonneg
    intro i _
    rw [integral_const_mul,←moment,(h (J i) (hj i)).2,mul_zero]

/-- Appendix F.1, `sec:rapid`. Simultaneous cancellation of the requested finite
orders. The exceptional first-order term at the threshold is normalized to one.
The same support has a right inverse for the entire system of later corrections. -/
theorem limiting_boundary (hz : 1 ≤ z) {J : ℕ} (hJ : 2 ≤ J) :
    let j₀ : ℕ := if z = 1 then 2 else 1
    let D := fun a (i : Icc j₀ J) => coeff z i.val a
    ∃ S : Finset ℝ, S.Nonempty ∧ (∀ a ∈ S, 0 < a) ∧
      (0 : Icc j₀ J → ℝ) ∈ interior (convexHull ℝ (D '' (S : Set ℝ))) ∧
      ∃ q : ℝ → ℝ, (∀ a ∈ S, 0 < q a) ∧
        (∑ a ∈ S, q a * (if z = 1 then coeff 1 1 a else 1)) = 1 ∧
        (∀ i, ∑ a ∈ S, q a * D a i = 0) ∧
        ∃ L : (Icc j₀ J → ℝ) →ₗ[ℝ] (ℝ → ℝ), ∀ x i, ∑ a ∈ S, L x a * D a i = x i := by
  intro j₀ D
  have hj : 0 < j₀ ∧ j₀ ≤ J := by unfold j₀; split <;> omega
  let : Nonempty (Icc j₀ J) := ⟨⟨j₀,le_rfl,hj.2⟩⟩
  have h : ∃ p, Cancels z p j₀ := by
    rcases hz.eq_or_lt with he|he
    · subst z; exact ⟨2,by simpa [j₀] using cancels_threshold⟩
    obtain ⟨p,_,hp⟩ := cancels_subcritical he
    exact ⟨p,by simpa [j₀,he.ne'] using hp⟩
  obtain ⟨p,hp⟩ := h
  apply select_weighted D (positive_shift (zero_lt_one.trans_le hz) hj.1 hp
    Subtype.val Subtype.val_injective (fun i => i.property.1))
    (fun a => if z = 1 then coeff 1 1 a else 1)
  intro a ha
  split
  · exact first_positive ha
  · exact zero_lt_one

end CLRT.Annulus
