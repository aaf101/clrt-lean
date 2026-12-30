module

public import CLRT.LossEarlier
public import CLRT.LossTailBound
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The retained interval in the loss tail of `sec:logproof`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology CLRT.Volterra CLRT.FirstOrder
namespace CLRT.ABC
variable {n : ℕ} {α q P x v δ R N t ρ b M ν σ : ℝ} {V : Set ℂ} {s : ℂ → ℂ}
variable {K : ℂ → ℝ → ℝ → ℂ}

def retainedBand (q : ℝ) := Icc (1/q^3) (2/q^3)

private theorem band_cutoff (hδ : 0 < δ) (hv : 0 < v) :
    ∀ᶠ q : ℝ in atTop, Real.exp (-δ*(q/4)) ≤ 1/q^3 ∧ 2/q^3 ≤ min v (1/2) ∧
      72/Real.sqrt q ≤ 1 := by
  have he := tendsto_exp_mul_div_rpow_atTop (3:ℕ) _ (by positivity : 0 < δ/4)
  have hh := (tendsto_const_nhds (x:=(2:ℝ))).div_atTop
    (tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0))
  have hd := (tendsto_const_nhds (x:=(72:ℝ))).div_atTop Real.tendsto_sqrt_atTop
  filter_upwards [eventually_gt_atTop (0:ℝ),he.eventually (eventually_ge_atTop (1:ℝ)),
    hh.eventually (eventually_le_nhds (show (0:ℝ) < min v (1/2) by positivity)),
    hd.eventually (eventually_le_nhds zero_lt_one)] with q hq hu hv' hd'
  refine ⟨?_,hv',hd'⟩
  rw [Real.rpow_natCast,one_le_div (by positivity)] at hu
  rw [show -δ*(q/4) = -(δ/4*q) by ring, Real.exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by positivity) hu

private theorem phase_deviation (hq : 0 < q) (hx : x ∈ retainedBand q) :
    Real.sqrt x * q ≤ 2/Real.sqrt q := by
  have ht : 0 ≤ x := (by positivity : 0 ≤ 1/q^3).trans hx.1
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt ht,div_pow,Real.sq_sqrt hq.le]
  refine (mul_le_mul_of_nonneg_right hx.2 (sq_nonneg _)).trans ?_
  field_simp
  norm_num

/-- Inverse-cubic angles give a uniform O(q⁻¹ᐟ²) error in both phases. -/
theorem phase_band (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (i : ℕ) (hσ : σ ∈ Icc (-1:ℝ) 1)
    (p : Columns (n+2) × ℝ × ℝ × ℝ) (hq : colSq p.1.2 = q)
    (hc : knownCritical n α 0 ≤ q) (hX : colSq p.1.1 ≤ 16*q)
    (hx : p.2.1 ∈ retainedBand q) (hx' : p.2.1 ∈ Icc (0:ℝ) 1)
    (hy : p.2.2.1 ∈ Icc (0:ℝ) 1) (hr : p.2.2.2 ∈ Icc (0:ℝ) 1) :
    |lossPhase n α i σ p - q/2| ≤ 72/Real.sqrt q := by
  have h := lossPhase_approx n hα i hσ p hx' hy hr
  rw [hq] at h
  have hb := phase_deviation ((critical_positive n hα 0).trans_le hc) hx
  have ht := mul_le_mul_of_nonneg_left
    (show q+colSq p.1.1+knownCritical n α 0 ≤ 18*q by linarith) (Real.sqrt_nonneg p.2.1)
  simp only [div_eq_mul_inv] at ht h hb ⊢
  linarith only [ht,h,hb]


/-- `sec:logproof`. On the comparison interval q⁻³ ≤ x ≤ 2q⁻³ the argument
belongs to the retained part, uniformly throughout both interpolations. -/
theorem retained_band (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (hδ : 0 < δ) (hv : v ∈ Ioo (0:ℝ) 1)
    (R N : ℝ) :
    ∀ᶠ q : ℝ in atTop, 4 ≤ q ∧ ∀ i : ℕ, ∀ σ ∈ Icc (-1:ℝ) 1,
      ∀ p : Columns (n+2) × ℝ × ℝ × ℝ, colSq p.1.2 = q → colSq p.1.1 ≤ 16*q →
      p.2.1 ∈ retainedBand q → p.2.2.1 ∈ Icc (0:ℝ) 1 → p.2.2.2 ∈ Icc (0:ℝ) 1 →
      let P := lossPhase n α i σ p
      p ∈ lossKeep n α v δ R i σ ∧ p.2.1 ≤ 1/2 ∧ N ≤ P ∧ P ≤ q ∧
        |P-q/2| ≤ 72/Real.sqrt q ∧ 72/Real.sqrt q ≤ 1 := by
  filter_upwards [band_cutoff hδ hv.1,eventually_ge_atTop (4:ℝ),
    eventually_ge_atTop (knownCritical n α 0),eventually_ge_atTop (4*R),
    eventually_ge_atTop (4*N)] with q hu hq hc hr hn
  refine ⟨hq,?_⟩
  intro i σ hσ p hp hX hx hy ht P
  have hq' : 0 < q := by linarith
  have hx₀ := (by positivity : 0 < 1/q^3).trans_le hx.1
  have hx₁ := hx.2.trans (hu.2.1.trans (min_le_left _ _))
  have hx₂ := hx.2.trans (hu.2.1.trans (min_le_right _ _))
  have hdev : |P-q/2| ≤ 72/Real.sqrt q := phase_band n hα i hσ p hp hc hX hx
    ⟨hx₀.le,hx₁.trans hv.2.le⟩ hy ht
  have hab := abs_le.mp (hdev.trans hu.2.2)
  have hlow : q/4 ≤ P := by linarith [hab.1]
  have hk : Real.exp (-δ*P) ≤ p.2.1 := (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left hlow (neg_nonpos.mpr hδ.le))).trans (hu.1.trans hx.1)
  exact ⟨⟨⟨hx₀,hx₁⟩,by change R ≤ P; linarith,hk⟩,hx₂,by linarith,by linarith [hab.2],
    hdev,hu.2.2⟩

theorem phase_band_zero : Tendsto (fun q : ℝ => 72/Real.sqrt q) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop

private theorem strip_lower (h : Profile V s id ν v b M N K) (ht : (t:ℂ) ∈ V)
    (ht' : 0 < t) (hx : x ∈ Ioc (0:ℝ) v) (hn : N ≤ P) (hp : P ≤ q)
    (hd : |P-q/2| ≤ 1) :
    (b * Real.exp (-t)) * (Real.exp (t*q/2) / q^(exponent ν t).re) ≤ ‖K t P x‖ := by
  let r := (exponent ν t).re
  have hr : 0 < r := h.pos _ ht
  have hp' := h.large.trans_le hn
  have hq := hp'.trans_le hp
  have he : Real.exp (-t) * Real.exp (t*q/2) ≤ Real.exp (t*P) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hd).1 ht'.le]
  let F := fun z => K z P x
  have hk := ((h.regular P hn x (Ioc_subset_Icc_self hx)).lower t ht).trans
    (Complex.re_le_norm _)
  change _ ≤ ‖F t‖
  rw [← unstrip id F ν hp' t,norm_mul,norm_mul,Complex.norm_exp,
    Complex.norm_cpow_eq_rpow_re_of_pos hp',Complex.neg_re,id,← Complex.ofReal_mul,
    Complex.ofReal_re]
  have hs := Real.rpow_le_rpow_of_nonpos hp' hp (neg_nonpos.mpr hr.le)
  rw [Real.rpow_neg hq.le] at hs
  refine le_trans ?_ (mul_le_mul (mul_le_mul he hs (by positivity) (by positivity)) hk h.lower.le
    (by positivity))
  unfold r
  exact le_of_eq (by ring)

/-- `sec:logproof`. Both signs and both lag terms contribute an exponential
times an inverse polynomial uniformly on the retained interval.
The factor containing the test and boundary offset is explicit. -/
theorem Profile.band_lower (h : Profile V s id ν v b M N K) (ht : (t:ℂ) ∈ V)
    (ht' : 0 < t) (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (hδ : 0 < δ) (R : ℝ) :
    ∀ᶠ q : ℝ in atTop, 4 ≤ q ∧ ∀ ψ, ∀ i : ℕ, ∀ σ ∈ Icc (-1:ℝ) 1,
      ∀ p : Columns (n+2) × ℝ × ℝ × ℝ, colSq p.1.2 = q → colSq p.1.1 ≤ 16*q →
      p.2.1 ∈ retainedBand q → p.2.2.1 ∈ Icc (0:ℝ) 1 → p.2.2.2 ∈ Icc (0:ℝ) 1 →
      p ∈ lossKeep n α v δ R i σ ∧
      gap n hα ψ p.1 * ((b * Real.exp (-t)) * (Real.exp (t*q/2) / q^(exponent ν t).re)) ≤
        ‖lossSide n hα ψ s K i σ p t‖ := by
  filter_upwards [retained_band n hα hδ h.angle R N] with q hq
  refine ⟨hq.1,?_⟩
  intro ψ i σ hσ p hp hX hx hy hr
  obtain ⟨hk,hhalf,hn,hle,hdev,hsmall⟩ := hq.2 i σ hσ p hp hX hx hy hr
  have hx' : p.2.1 ∈ Ioc (0:ℝ) v := hk.1
  have h₂ := strip_lower h ht ht' hx' hn hle (hdev.trans hsmall)
  have h₀ := (gap_mem n hα ψ p.1).1
  have h₁ := gap_le_factor n hα ψ i p (by rw [hp]; linarith [hq.1]) hhalf
  have hs := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx'.1
    (hx'.2.trans h.angle.2.le) (h.strip_s _ ht).2.le
  refine ⟨hk,?_⟩
  rw [lossSide,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (h₀.trans h₁),
    Complex.norm_cpow_eq_rpow_re_of_pos hx'.1]
  have hb := h.lower
  have hq' : 0 < q := by linarith [hq.1]
  exact mul_le_mul (h₁.trans (le_mul_of_one_le_right (h₀.trans h₁) hs)) h₂ (by positivity)
    (mul_nonneg (h₀.trans h₁) (zero_le_one.trans hs))

end CLRT.ABC
