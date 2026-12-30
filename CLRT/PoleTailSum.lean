module

public import CLRT.PoleTail
public import CLRT.PoleKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform bounds after normalization at the fixed nuisance scale

The maximizing property at m = 0 controls the sum of a Gaussian envelope
by the mass at one larger dyadic radius. Outside the radial band, the
polynomial upper bound on inverse mass absorbs the exponential tail.
-/

@[expose] public section
noncomputable section
open Set Filter Topology

namespace CLRT.Scale

open Nuisance

variable {k : ℕ} {τ M : ℝ} {A : ℕ → ℝ} {μ : ℕ → FinitePrior Alt}

/-- `eq:fixed-scale`. The inverse mass bound when the maximizing scale is
one eventually. There is no restriction on the initial priors. -/
theorem pole_inverse_mass (i : Fin k) (hτ : 0 < τ) (hM : 0 < M)
    (hA : Tendsto A atTop atTop)
    (hN : ∀ᶠ j in atTop, Z τ (μ j) * Real.exp ((A j)^2/(2*τ)) / (A j)^(k+4) ≤ N i (A j) (μ j))
    (hm : ∀ᶠ j in atTop, Best i (μ j) (A j) τ M 0) :
    ∀ᶠ j in atTop, (mass i (μ j) (A j) τ 1)⁻¹ ≤
      (2 * Nuisance.K τ M * (2/τ)^M) * (A j)^M := by
  obtain ⟨j₀,h₀⟩ := eventually_atTop.mp hm
  have ht := tendsto_add_atTop_nat j₀
  have h := inverse_mass i (μs := fun j => μ (j+j₀)) (m := fun _ => 0) hτ hM
    (hA.comp ht) (fun j => h₀ _ (Nat.le_add_left _ _)) (ht.eventually hN)
  simp only [pow_zero,div_one,Function.comp_apply] at h
  obtain ⟨j₁,h₁⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (j₁+j₀)] with j hj
  simpa only [Nat.sub_add_cancel (by omega : j₀ ≤ j)] using h₁ (j-j₀) (by omega)


/-- `eq:fixed-scale`. Radial exponential errors stay negligible after division
by the maximizing mass. -/
theorem pole_mass_small (i : Fin k) (hτ : 0 < τ) (hM : 0 < M)
    (hA : Tendsto A atTop atTop)
    (hN : ∀ᶠ j in atTop, Z τ (μ j) * Real.exp ((A j)^2/(2*τ)) / (A j)^(k+4) ≤ N i (A j) (μ j))
    (hm : ∀ᶠ j in atTop, Best i (μ j) (A j) τ M 0) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ j in atTop, Real.exp (-(τ*δ^2/8)*(A j)^2) / mass i (μ j) (A j) τ 1 < ε := by
  let L := 2 * Nuisance.K τ M * (2/τ)^M
  let b := τ*δ^2/8
  have hb : 0 < b := by unfold b; positivity
  filter_upwards [pole_inverse_mass i hτ hM hA hN hm,hA.eventually (eventually_ge_atTop 1),
    ((tendsto_exp_mul_div_rpow_atTop M b hb).comp hA).eventually
      (eventually_gt_atTop (L/ε))] with j hn ha he
  have hap := zero_lt_one.trans_le ha
  rw [div_eq_mul_inv,neg_mul,Real.exp_neg]
  refine (mul_le_mul_of_nonneg_left hn (by positivity)).trans_lt ?_
  rw [inv_mul_eq_div,div_lt_iff₀ (Real.exp_pos _)]
  have h₂ := (div_lt_div_iff₀ hε (Real.rpow_pos_of_pos hap M)).mp he
  have h₃ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (show A j ≤ (A j)^2 by nlinarith) hb.le)
  exact h₂.trans_le (by rw [mul_comm ε]; exact mul_le_mul_of_nonneg_right h₃ hε.le)

/-- `sec:derivative`. One larger dyadic radius absorbs Gaussian tails. -/
theorem pole_dyadic (τ : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ j : ℕ, τ ≤ 2*γ*((2:ℝ)^j)^2 := by
  have hd := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)
  simpa only [sq] using
    (((hd.atTop_mul_atTop₀ hd).const_mul_atTop (by positivity : 0 < 2*γ)).eventually
      (eventually_ge_atTop τ)).exists


/-- `sec:derivative`. A Gaussian envelope for any subsum with the normalized
derivative weights. The bound is independent of the size of the prior. -/
theorem pole_damped_sum (i : Fin k) (ρ : FinitePrior Alt) {a γ B : ℝ} (ha : 0 < a)
    (hm : Best i ρ a τ M 0) {j : ℕ} (hd : τ ≤ 2*γ*((2:ℝ)^j)^2) (hB : 0 ≤ B)
    (f : ρ.indices → ℝ) (S : Finset ρ.indices) (hs : ∀ x ∈ S, f x ≤ B * Real.exp (-γ*x.val.b^2)) :
    (∑ x ∈ S, derivativeWeight i a ρ x * f x) / mass i ρ a τ 1 ≤ B * ((2:ℝ)^j)^M := by
  have hh : mass i ρ a τ (2^j) ≤ mass i ρ a τ 1 * ((2:ℝ)^j)^M := by
    simpa using (div_le_iff₀ (by positivity : 0 < ((2:ℝ)^j)^M)).mp (hm j)
  rw [div_le_iff₀ (mass_pos i ρ ha _ _),mul_assoc,mul_comm (((2:ℝ)^j)^M)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh hB)
  rw [mass,Finset.mul_sum]
  refine (Finset.sum_le_sum ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ _) (fun x _ _ =>
      mul_nonneg hB (mul_nonneg (weight_nonneg i ρ ha x) (Real.exp_pos _).le)))
  intro x hx
  rw [mul_left_comm B]
  refine mul_le_mul_of_nonneg_left ((hs x hx).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr ?_) hB)) (weight_nonneg i ρ ha x)
  rw [div_pow, ← mul_div_assoc,le_div_iff₀ (by norm_num),le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hd (sq_nonneg x.val.b)]


/-- `sec:derivative`. Gaussian tails vanish uniformly over normalized priors
and over all choices of the subset and summand. -/
theorem pole_damped_tail (i : Fin k) (τ M : ℝ) {γ B ε : ℝ}
    (hγ : 0 < γ) (hB : 0 < B) (hε : 0 < ε) :
    ∃ U : ℝ, 0 < U ∧ ∀ (ρ : FinitePrior Alt) {a : ℝ}, 0 < a → Best i ρ a τ M 0 →
      ∀ (f : ρ.indices → ℝ) (S : Finset ρ.indices), (∀ x ∈ S, U ≤ x.val.b) →
      (∀ x ∈ S, f x ≤ B * Real.exp (-γ*x.val.b^2)) →
      (∑ x ∈ S, derivativeWeight i a ρ x * f x) / mass i ρ a τ 1 < ε := by
  obtain ⟨j,hj⟩ := pole_dyadic τ (half_pos hγ)
  have h := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop (half_pos hγ))).const_mul B).mul_const (((2:ℝ)^j)^M)
  rw [mul_zero,zero_mul] at h
  obtain ⟨U,hU,hu⟩ := ((h.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop 1)).exists
  refine ⟨U,zero_lt_one.trans_le hu,?_⟩
  intro ρ a ha hm f S hh hs
  refine lt_of_le_of_lt (pole_damped_sum i ρ ha hm hj
    (by positivity : 0 ≤ B * Real.exp (-(γ/2*U))) f S ?_) hU
  intro x hx
  refine (hs x hx).trans ?_
  rw [mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hB.le
  apply Real.exp_le_exp.mpr
  have h₀ := hh x hx
  linarith only [mul_le_mul_of_nonneg_left (show U ≤ x.val.b^2 by nlinarith) hγ.le]


private theorem pole_root_bound {κ c : ℂ} {K : ℝ} (hκ : ‖κ‖ ≤ 1/2) (hc : ‖c‖ ≤ K) :
    ‖1-κ‖ ≤ |K|+2 ∧ ‖Complex.sqrt (1-κ)*Complex.sqrt c‖ ≤ |K|+2 := by
  have h : ‖1-κ‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  refine ⟨h.trans (le_add_of_nonneg_left (abs_nonneg _)),?_⟩
  have hs (z : ℂ) : Complex.sqrt z ^ 2 = z := by
    rw [Complex.sqrt, ← Complex.cpow_mul_nat]
    norm_num
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← norm_pow,mul_pow,hs,hs,norm_mul]
  refine (mul_le_mul h (hc.trans (le_abs_self _)) (norm_nonneg _) zero_le_two).trans ?_
  nlinarith [abs_nonneg K]

private theorem pole_norm_bound (n : ℕ) (ρ : FinitePrior Alt) {a : ℝ} (ha : 0 < a)
    (τ : ℝ) (κ c : ℂ) :
    ‖poleKernel n τ a ρ κ c‖ ≤
      (∑ x, derivativeWeight (0 : Fin (n+2)) a ρ x *
        ‖J (0 : Fin (n+2)) a (1-κ) c (Complex.sqrt (1-κ)*Complex.sqrt c) x‖) /
      mass (0 : Fin (n+2)) ρ a τ 1 := by
  have hh := mass_pos (0 : Fin (n+2)) ρ ha τ 1
  rw [poleKernel,norm_div,Tavg,Complex.norm_real,Real.norm_of_nonneg hh.le]
  apply div_le_div_of_nonneg_right _ hh.le
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro x _
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (weight_nonneg _ _ ha _)]


/-- `sec:derivative`. Uniform bound on the full normalized kernel on
the κ disk and any bounded c disk, after the scale has stabilized. -/
theorem poleKernel_bound (n : ℕ) (hτ : 0 < τ) (hM : 0 < M)
    (hA : Tendsto A atTop atTop)
    (hN : ∀ᶠ j in atTop, Z τ (μ j) * Real.exp ((A j)^2/(2*τ)) / (A j)^((n+2)+4) ≤
      N (0 : Fin (n+2)) (A j) (μ j))
    (hm : ∀ᶠ j in atTop, Best (0 : Fin (n+2)) (μ j) (A j) τ M 0) (K : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ j in atTop, ∀ κ c : ℂ, ‖κ‖ ≤ 1/2 → ‖c‖ ≤ K →
      ‖poleKernel n τ (A j) (μ j) κ c‖ ≤ B := by
  let i : Fin (n+2) := 0
  let L := |K|+2
  have hδ : 0 < 1/(2*τ) := by positivity
  obtain ⟨B,γ,hB,hγ,hp⟩ := J_pole_bound i hτ L
  obtain ⟨d,hd⟩ := pole_dyadic τ hγ
  refine ⟨B * ((2:ℝ)^d)^M + 1, by positivity,?_⟩
  filter_upwards [hA.eventually hp,hA.eventually (J_tail i hτ hδ L),
    pole_mass_small i hτ hM hA hN hm hδ one_pos,hN,hm,hA.eventually (eventually_gt_atTop 0)]
    with j hj ht he hn hb ha
  intro κ c hκ hc
  let r := Complex.sqrt (1-κ)*Complex.sqrt c
  have h₁ := pole_root_bound hκ hc
  have h₂ : ‖c‖ ≤ L := hc.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_two))
  have h₃ : ‖1-(1-κ)‖ ≤ 1 + margin τ (1/(2*τ)) := by
    rw [sub_sub_cancel]
    linarith [margin_pos hτ hδ]
  let P := fun x : (μ j).indices => radius x / A j ∈ Icc (1/(2*τ)) (2/τ)
  let f := fun x : (μ j).indices => ‖J i (A j) (1-κ) c r x‖
  refine (pole_norm_bound n (μ j) ha τ κ c).trans ?_
  change (∑ x, derivativeWeight i (A j) (μ j) x * f x) / mass i (μ j) (A j) τ 1 ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not _ P,add_div]
  apply add_le_add
  · apply pole_damped_sum i (μ j) ha hb hd hB.le
    intro x hx
    exact hj κ c r x hκ h₂ h₁.2 (Finset.mem_filter.mp hx).2
  · have hh := ht (1-κ) c r h₃ h₁.1 h₂ h₁.2 (μ j) hn (Finset.univ.filter (fun x => ¬P x))
      (fun _ hx => outside_band hτ (Finset.mem_filter.mp hx).2)
    exact (div_le_div_of_nonneg_right hh (mass_pos i (μ j) ha τ 1).le).trans he.le

end CLRT.Scale
