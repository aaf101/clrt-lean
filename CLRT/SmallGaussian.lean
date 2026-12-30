module

public import CLRT.SmallRays
public import CLRT.AxisCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Exponentially small comparisons after the Gaussian normalization

On the rays of Appendix D.3 the second-axis coordinate stays at least
A²/2. Thus the cutoff tends to c_* even when the maximizing dyadic
scale varies. The polynomial bound on the reciprocal mass from
`eq:scale-growth` preserves the limit zero in `eq:tiny`.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology

namespace CLRT.Scale
open Nuisance

variable {n : ℕ} {α c₀ τ M t : ℝ} {μ : ℕ → FinitePrior Alt}
  {A : ℕ → ℝ} {m : ℕ → ℕ} {C : ℝ → ℝ}

private theorem axis_grows (hA : Tendsto A atTop atTop) (m : ℕ → ℕ)
    (ht : t ∈ Ioo (0:ℝ) (1/2)) :
    Tendsto (fun j => A j ^ 2 * (1-t/((2:ℝ)^m j)^2)) atTop atTop := by
  have ha : Tendsto (fun j => A j ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hA
  refine tendsto_atTop_mono (fun j => ?_) (ha.const_mul_atTop (by norm_num : (0:ℝ) < 1/2))
  rw [mul_comm (1/2)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have hB : 1 ≤ ((2:ℝ)^m j)^2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
  linarith [div_le_self ht.1.le hB, ht.2]

/-- `eq:gaussian-transform`. The moving cutoff on each fixed Gaussian
ray tends to the chi-square quantile, regardless of the varying scale. -/
theorem axis_gaussian_limit (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (hc₀ : 0 < c₀)
    (he : (chiSqLaw 1).real (Iic c₀) = 1-α) (hA : Tendsto A atTop atTop)
    (m : ℕ → ℕ) (ht : t ∈ Ioo (0:ℝ) (1/2)) :
    Tendsto (fun j => axisCut n α (A j ^ 2 * (1-t/((2:ℝ)^m j)^2))) atTop (𝓝 c₀) :=
  (axisCut_limit n hα hc₀ he).comp (axis_grows hA m ht)

/-- `eq:scale-growth` and `eq:tiny`. Exponential decay on the selected
scale dominates division by the actual Gaussian normalizer. -/
theorem normalized_small {k : ℕ} (i : Fin k) (hA : Tendsto A atTop atTop)
    (hp : ∀ j, 0 < A j) (hτ : 0 < τ) (hM : 0 < M)
    (hm : ∀ j, Best i (μ j) (A j) τ M (m j))
    (hN : ∀ j, Z τ (μ j) * Real.exp (A j ^ 2 / (2*τ)) / A j ^ (k+4) ≤ N i (A j) (μ j))
    {f : ℕ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ᶠ j in atTop, ‖f j‖ ≤ Real.exp (-δ * A j ^ 2)) :
    Tendsto (fun j => f j / ↑(mass i (μ j) (A j) τ (2^m j))) atTop (𝓝 0) := by
  let L := 2 * Nuisance.K τ M * (2/τ)^M
  have hL : 0 < L := by have := Nuisance.K_pos τ M; unfold L; positivity
  have ht : Tendsto (fun j => L * (A j ^ M * Real.exp (-δ * A j))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using
      ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero M δ hδ).comp hA).const_mul L
  apply squeeze_zero_norm' _ ht
  filter_upwards [inverse_mass i hτ hM hA hm (Eventually.of_forall hN), hf,
    hA.eventually (eventually_ge_atTop 1)] with j hi hj ha
  have he : ‖f j‖ ≤ Real.exp (-δ * A j) := by
    refine hj.trans (Real.exp_le_exp.mpr ?_)
    exact mul_le_mul_of_nonpos_left (by nlinarith) (neg_nonpos.mpr hδ.le)
  have hI : (mass i (μ j) (A j) τ (2^m j))⁻¹ ≤ L * A j ^ M := by
    refine hi.trans (mul_le_mul_of_nonneg_left ?_ hL.le)
    exact Real.rpow_le_rpow (div_nonneg (hp j).le (by positivity))
      (div_le_self (hp j).le (one_le_pow₀ (by norm_num))) hM.le
  have hmpos := mass_pos i (μ j) (hp j) τ (2^m j)
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hmpos.le,
    div_eq_mul_inv, mul_comm ‖f j‖, ← mul_assoc]
  exact mul_le_mul hI he (norm_nonneg _) (by positivity)

/-- `eq:gaussian-transform`. The exponentially small comparison on
the real boundary still tends to zero after dividing by h_A. -/
theorem Tiny.gaussian (h : Tiny n C μ A) (hA : Tendsto A atTop atTop)
    (hp : ∀ j, 0 < A j) (hc : ∀ᶠ x in atTop, 0 < C x) (hτ : 0 < τ) (hM : 3 < M)
    (hm : ∀ j, Best (0 : Fin (n+2)) (μ j) (A j) τ M (m j))
    (hN : ∀ j, Z τ (μ j) * Real.exp (A j ^ 2 / (2*τ)) / A j ^ ((n+2)+4) ≤
      N (0 : Fin (n+2)) (A j) (μ j)) :
    ∃ r ∈ Ioc (0:ℝ) (1/2), ∀ t ∈ Ioo (0:ℝ) r, Tendsto (fun j =>
      let B := (2:ℝ)^m j
      let c := C (A j^2 * (1-t/B^2))
      Tavg (0 : Fin (n+2)) (A j) (μ j) ↑(t/B^2) c ↑(Real.sqrt (t*c)/B) /
        ↑(mass (0 : Fin (n+2)) (μ j) (A j) τ B)) atTop (𝓝 0) := by
  obtain ⟨r,δ,hr,hδ,hb⟩ := h
  refine ⟨min r (1/2), ⟨lt_min hr (by norm_num), min_le_right _ _⟩, ?_⟩
  rintro t ⟨ht,ht'⟩
  obtain ⟨htr,hth⟩ := lt_min_iff.mp ht'
  apply normalized_small (0 : Fin (n+2)) hA hp hτ (by linarith : 0 < M) hm hN hδ
  filter_upwards [hb, (axis_grows hA m (show t ∈ Ioo (0:ℝ) (1/2) from
    ⟨ht,hth⟩)).eventually hc] with j hj hj'
  let B : ℝ := 2^m j
  have hB : 1 ≤ B := one_le_pow₀ (by norm_num)
  let c := C (A j^2 * (1-t/B^2))
  have hc' : 0 < c := hj'
  have hw : t/B^2 ∈ Icc 0 r :=
    ⟨by positivity, (div_le_self ht.le (one_le_pow₀ hB)).trans htr.le⟩
  have he : (Real.sqrt (t*c)/B)^2 = t/B^2*c := by
    rw [div_pow, Real.sq_sqrt (mul_pos ht hc').le]
    ring
  exact hj _ hw _ he

/-- `eq:tiny` and `eq:gaussian-transform` on the actual inverse-axis
CLRT boundary. Both limits hold for every t on the same interval. -/
theorem Tiny.axis_gaussian (h : Tiny n (axisCut n α) μ A)
    (hα : α ∈ Ioo (0:ℝ) 1) (hc₀ : 0 < c₀) (he : (chiSqLaw 1).real (Iic c₀) = 1-α)
    (hA : Tendsto A atTop atTop) (hp : ∀ j, 0 < A j) (hτ : 0 < τ) (hM : 3 < M)
    (hm : ∀ j, Best (0 : Fin (n+2)) (μ j) (A j) τ M (m j))
    (hN : ∀ j, Z τ (μ j) * Real.exp (A j ^ 2 / (2*τ)) / A j ^ ((n+2)+4) ≤
      N (0 : Fin (n+2)) (A j) (μ j)) :
    ∃ r ∈ Ioc (0:ℝ) (1/2), ∀ t ∈ Ioo (0:ℝ) r,
      Tendsto (fun j => axisCut n α (A j ^ 2 * (1-t/((2:ℝ)^m j)^2))) atTop (𝓝 c₀) ∧
      Tendsto (fun j =>
        let B := (2:ℝ)^m j
        let c := axisCut n α (A j^2 * (1-t/B^2))
        Tavg (0 : Fin (n+2)) (A j) (μ j) ↑(t/B^2) c ↑(Real.sqrt (t*c)/B) /
          ↑(mass (0 : Fin (n+2)) (μ j) (A j) τ B)) atTop (𝓝 0) := by
  obtain ⟨r,hr,hs⟩ := h.gaussian hA hp
    ((axisCut_eventually n hα).mono fun _ hx => hx.1) hτ hM hm hN
  exact ⟨r,hr, fun t ht => ⟨axis_gaussian_limit n hα hc₀ he hA m
    ⟨ht.1,ht.2.trans_le hr.2⟩, hs t ht⟩⟩

end CLRT.Scale
