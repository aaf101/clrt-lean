module

public import CLRT.PoleLimitError
public import CLRT.Evolution
public import CLRT.ComparisonAnalytic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Identification of the locally uniform pole limit

At time one, choose the root √τ · √(z/τ) in the comparison. Both choices
of the sign of this root give the same average. The convergence on compact
subsets suffices to take derivatives at the limiting critical value.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace CLRT.Scale
open Nuisance

variable {τ : ℝ}

private def poleRoot (τ : ℝ) (z : ℂ) : ℂ :=
  Complex.sqrt τ * Complex.sqrt (z/τ)

private theorem sq_root (z : ℂ) : Complex.sqrt z ^ 2 = z := by
  rw [Complex.sqrt, ← Complex.cpow_mul_nat]
  norm_num

private theorem root_square (hτ : 0 < τ) (z : ℂ) :
    poleRoot τ z ^ 2 = z := by
  rw [poleRoot,mul_pow,sq_root,sq_root,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hτ.ne')]

private theorem compare_transform (n : ℕ) (hτ : 0 < τ) {a : ℝ} (ha : 0 < a)
    (ρ : FinitePrior Alt) (z : ℂ) :
    let i : Fin (n+2) := 0
    let r := poleRoot τ z
    ‖poleKernel n τ a ρ 0 z - 2*(τ:ℂ)*transform i ρ a τ 1 (1,Complex.sqrt (z/τ))‖ ≤
      (∑ x : ρ.indices, derivativeWeight i a ρ x *
        ‖J i a 1 (r^2) r x - poleTarget τ r x‖) / mass i ρ a τ 1 := by
  intro i r
  have hm := mass_pos i ρ ha τ 1
  have he := Tavg_root i a ρ 1 z (r := r) (by rw [one_mul]; exact root_square hτ z)
  rw [one_mul] at he
  rw [poleKernel,sub_zero,Complex.sqrt_one,one_mul,he,Tavg,transform,
    Finset.sum_div,Finset.mul_sum,← Finset.sum_sub_distrib,Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  have hw := weight_nonneg i ρ ha x
  have h := norm_mul ((derivativeWeight i a ρ x / mass i ρ a τ 1 : ℝ):ℂ)
    (J i a 1 (r^2) r x - poleTarget τ r x)
  rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg hw hm.le), div_mul_eq_mul_div] at h
  rw [← h]
  apply le_of_eq
  congr 1
  unfold poleTarget
  rw [show r^2 = z from root_square hτ z,div_one,mul_one]
  unfold r poleRoot i
  push_cast
  ring_nf

private theorem root_bounds (hτ : 0 < τ) {S : Set ℂ} (hs : IsCompact S) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ z ∈ S, ‖poleRoot τ z‖ ≤ B ∧ ‖Complex.sqrt (z/τ)‖ ≤ B := by
  obtain ⟨L,hL⟩ := hs.exists_bound_of_continuousOn
    (continuous_id.continuousOn : ContinuousOn id S)
  let B := 1+|L|+|L|/τ
  have hb : 1 ≤ B := by
    unfold B
    linarith only [abs_nonneg L, div_nonneg (abs_nonneg L) hτ.le]
  refine ⟨B,hb,?_⟩
  intro z hz
  have hu : ‖z‖ ≤ |L| := (hL z hz).trans (le_abs_self _)
  have hp := zero_le_one.trans hb
  constructor
  · apply (sq_le_sq₀ (norm_nonneg _) hp).mp
    rw [← norm_pow, root_square hτ]
    have hl : |L| ≤ B := by unfold B; linarith only [div_nonneg (abs_nonneg L) hτ.le]
    exact hu.trans (hl.trans (by nlinarith))
  · apply (sq_le_sq₀ (norm_nonneg _) hp).mp
    rw [← norm_pow, sq_root, norm_div, Complex.norm_real,Real.norm_of_nonneg hτ.le]
    have hl : |L|/τ ≤ B := by unfold B; linarith only [abs_nonneg L]
    exact (div_le_div_of_nonneg_right hu hτ.le).trans (hl.trans (by nlinarith))

/-- Appendix E, `sec:derivative`. Locally uniform convergence on the
whole slit plane at κ = 0, along the same subsequence as `eq:profile`. -/
theorem pole_kernel_limit (n : ℕ) {M : ℝ} {A : ℕ → ℝ} {μ : ℕ → FinitePrior Alt}
    {f : ℂ × ℂ → ℂ} (hτ : 0 < τ) (hM : 0 < M) (hA : Tendsto A atTop atTop)
    (hN : ∀ᶠ j in atTop, Z τ (μ j) * Real.exp ((A j)^2/(2*τ)) / (A j)^((n+2)+4) ≤
      N (0 : Fin (n+2)) (A j) (μ j))
    (hm : ∀ᶠ j in atTop, Best (0 : Fin (n+2)) (μ j) (A j) τ M 0)
    (hf : Tracks n τ μ A (fun _ => 1) f) :
    TendstoLocallyUniformlyOn (fun j => poleKernel n τ (A j) (μ j) 0)
      (fun z => 2*(τ:ℂ)*f (1,Complex.sqrt (z/τ))) atTop Complex.slitPlane := by
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact Complex.isOpen_slitPlane).mpr
  intro S _ hs
  obtain ⟨B,hB,hz⟩ := root_bounds hτ hs
  have ho : IsOpen GaussianLimit.domain :=
    isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)
  let T := ({1} : Set ℂ) ×ˢ closedBall (0:ℂ) B
  have ht : T ⊆ GaussianLimit.domain := by
    rintro ⟨t,y⟩ ⟨ht,_⟩
    change t = 1 at ht
    change 0 < t.re
    simp [ht]
  have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact ho).mp hf T ht
    (isCompact_singleton.prod (isCompact_closedBall _ _))
  apply tendstoUniformlyOn_iff.mpr
  intro ε hε
  let i : Fin (n+2) := 0
  filter_upwards [pole_error i hτ hM hA hN hm hB (half_pos hε),
    tendstoUniformlyOn_iff.mp hu (ε/2/(2*τ)) (by positivity),
    hA.eventually (eventually_gt_atTop 0)] with j he hj ha
  intro z hzs
  let y : ℂ × ℂ := (1,Complex.sqrt (z/τ))
  have hy : y ∈ T := ⟨rfl,mem_closedBall_zero_iff.mpr (hz z hzs).2⟩
  have h₁ := (compare_transform n hτ ha (μ j) z).trans_lt (he _ (hz z hzs).1)
  have h₂ := hj y hy
  rw [dist_eq_norm] at h₂
  rw [dist_comm,dist_eq_norm]
  apply lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _
    (2*(τ:ℂ)*transform i (μ j) (A j) τ 1 y) _)
  refine (add_lt_add h₁ ?_).trans_eq (add_halves ε)
  rw [← mul_sub,norm_mul, norm_mul, Complex.norm_ofNat,Complex.norm_real,
    Real.norm_of_nonneg hτ.le,norm_sub_rev]
  exact (lt_div_iff₀' (by positivity : 0 < 2*τ)).mp h₂

end CLRT.Scale
