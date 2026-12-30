module

public import CLRT.PoleLimit
public import CLRT.PoleTailSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform approximation of the normalized pole sum

Inside the radial band, a Gaussian envelope controls large b after
normalization by the maximizing mass. On bounded b we use the exact
pole limit. The two radial tails vanish by concentration.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace CLRT.Scale
open Nuisance

variable {k : ℕ} {τ M K γ B : ℝ}

def poleTarget (τ : ℝ) (r : ℂ) (x : Alt) : ℂ :=
  2*(τ:ℂ)*↑(Real.exp (-τ*x.b^2/2))*Complex.cos (r*x.b)

private theorem target_decay (hτ : 0 < τ) {r : ℂ} (hr : ‖r‖ ≤ K) (x : Alt) :
    ‖poleTarget τ r x‖ ≤ 2*τ*Real.exp (K^2/τ) * Real.exp (-(τ/4)*x.b^2) := by
  have hcos (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp ‖z‖ := by
    unfold Complex.cos
    rw [norm_div,Complex.norm_ofNat,div_le_iff₀ (by norm_num : (0:ℝ) < 2),mul_two]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    all_goals rw [Complex.norm_exp,Real.exp_le_exp]
    all_goals exact (Complex.re_le_norm _).trans (by simp)
  rw [poleTarget,norm_mul,norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_real,
    Real.norm_of_nonneg hτ.le, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  apply (mul_le_mul_of_nonneg_left (hcos _) (by positivity)).trans
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg x.hb,mul_assoc,mul_assoc (2*τ),
    ← Real.exp_add,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 2*τ)
  rw [Real.exp_le_exp]
  have he : -τ*x.b^2/2+K*x.b ≤ K^2/τ + -(τ/4)*x.b^2 := by
    rw [← sub_le_iff_le_add,le_div_iff₀ hτ]
    nlinarith only [sq_nonneg (τ*x.b - 2*K)]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right hr x.hb)).trans he

private def err (i : Fin k) (a : ℝ) (r : ℂ) (x : Alt) :=
  ‖J i a 1 (r^2) r x - poleTarget τ r x‖

private theorem err_decay (i : Fin k) (hτ : 0 < τ) (hK : 1 ≤ K) :
    ∃ B γ : ℝ, 0 < B ∧ 0 < γ ∧ ∀ᶠ a : ℝ in atTop, ∀ (r : ℂ), ‖r‖ ≤ K →
      ∀ x : Alt, radius x / a ∈ Icc (1/(2*τ)) (2/τ) →
        err (τ := τ) i a r x ≤ B * Real.exp (-γ*x.b^2) := by
  obtain ⟨D,d,hD,hd,h⟩ := J_pole_bound i hτ (K^2)
  refine ⟨D+2*τ*Real.exp (K^2/τ),min d (τ/4),by positivity,by positivity,?_⟩
  filter_upwards [h] with a ha
  intro r hr x hx
  have hc : ‖r^2‖ ≤ K^2 := by rw [norm_pow]; gcongr
  have hj := ha 0 (r^2) r x (by simp) hc (hr.trans (by nlinarith)) hx
  rw [sub_zero] at hj
  apply (norm_sub_le _ _).trans
  rw [add_mul]
  apply add_le_add (hj.trans ?_) ((target_decay hτ hr x).trans ?_)
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (sq_nonneg _))) hD.le
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (sq_nonneg _))) (by positivity)

private theorem err_near (i : Fin k) (hτ : 0 < τ) (M : ℝ) (hK : 1 ≤ K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ a : ℝ in atTop, ∀ ρ : FinitePrior Alt, Best i ρ a τ M 0 →
      ∀ r : ℂ, ‖r‖ ≤ K → ∀ S : Finset ρ.indices,
      (∀ x ∈ S, |radius x/a - 1/τ| < δ) →
      (∑ x ∈ S, derivativeWeight i a ρ x * err (τ := τ) i a r x) /
        mass i ρ a τ 1 < ε := by
  obtain ⟨B,γ,hB,hγ,hd⟩ := err_decay i hτ hK
  obtain ⟨U,_,hU⟩ := pole_damped_tail i τ M hγ hB (half_pos hε)
  obtain ⟨δ,hδ,hu⟩ := J_pole_uniform i hτ U K
    (by positivity : 0 < ε/2 * Real.exp (-(τ/2)*U^2))
  refine ⟨min δ (1/(2*τ)),by positivity,?_⟩
  filter_upwards [hd,hu,eventually_gt_atTop 0] with a hdecay hnear ha
  intro ρ hm r hr S hS
  let f := fun x : ρ.indices => err (τ := τ) i a r x
  let P := fun x : ρ.indices => x.val.b ≤ U
  have h₁ : (∑ x ∈ S with P x, derivativeWeight i a ρ x * f x) /
      mass i ρ a τ 1 ≤ ε/2 := by
    have h := pole_damped_sum i ρ ha hm (j := 0) (γ := τ/2)
      (by norm_num; linarith : τ ≤ 2*(τ/2)*((2:ℝ)^0)^2) (half_pos hε).le f (S.filter P)
    simp only [pow_zero,Real.one_rpow,mul_one] at h
    apply h
    intro x hx
    obtain ⟨hx,hb⟩ := Finset.mem_filter.mp hx
    have hv := hnear x r hb hr (lt_min_iff.mp (hS x hx)).1
    apply hv.le.trans
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ x.val.hb hb 2)
        (neg_nonpos.mpr (half_pos hτ).le))) (half_pos hε).le
  have h₂ : (∑ x ∈ S with ¬P x, derivativeWeight i a ρ x * f x) /
      mass i ρ a τ 1 < ε/2 := by
    apply hU ρ ha hm f _ (fun _ h => le_of_not_ge (Finset.mem_filter.mp h).2)
    intro x hx
    have hv := abs_lt.mp (lt_min_iff.mp (hS x (Finset.mem_filter.mp hx).1)).2
    apply hdecay r hr x
    constructor <;> linarith only [hv,hτ,show 0 < 1/(2*τ) by positivity,
      show 1/τ = 2*(1/(2*τ)) by field_simp, show 2/τ = 2*(1/τ) by ring]
  change (∑ x ∈ S, derivativeWeight i a ρ x * f x) / mass i ρ a τ 1 < ε
  rw [← Finset.sum_filter_add_sum_filter_not S P,add_div]
  exact (add_lt_add_of_le_of_lt h₁ h₂).trans_eq (add_halves ε)

private theorem err_far (i : Fin k) (hτ : 0 < τ) (hK : 1 ≤ K) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ a : ℝ in atTop, ∀ ρ : FinitePrior Alt,
      Z τ ρ * Real.exp (a^2/(2*τ)) / a^(k+4) ≤ N i a ρ →
      ∀ r : ℂ, ‖r‖ ≤ K → ∀ S : Finset ρ.indices,
      (∀ x ∈ S, δ ≤ |radius x/a - 1/τ|) →
      (∑ x ∈ S, derivativeWeight i a ρ x * err (τ := τ) i a r x) ≤
        (1+2*τ*Real.exp (K^2/τ)) * Real.exp (-(τ*δ^2/8)*a^2) := by
  filter_upwards [concentration i hτ hδ, J_tail i hτ hδ (K^2),
    eventually_gt_atTop (0:ℝ)] with a hc hj ha
  intro ρ hn r hr S hS
  have hu : ‖r^2‖ ≤ K^2 := by rw [norm_pow]; gcongr
  have h₁ := hj 1 (r^2) r (by rw [sub_self,norm_zero]; linarith [margin_pos hτ hδ])
    (by rw [norm_one]; nlinarith) hu (hr.trans (by nlinarith)) ρ hn S hS
  have h₂ := (hc ρ hn S hS).trans (Real.exp_le_exp.mpr
    (show -(τ*δ^2/4)*a^2 ≤ -(τ*δ^2/8)*a^2 by
      linarith only [mul_nonneg (mul_nonneg hτ.le (sq_nonneg δ)) (sq_nonneg a)]))
  rw [add_mul,one_mul]
  refine le_trans ?_ (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (by positivity)))
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [mul_comm (2*τ*Real.exp _),← mul_add]
  apply mul_le_mul_of_nonneg_left _ (weight_nonneg i ρ ha x)
  exact (norm_sub_le _ _).trans (add_le_add le_rfl ((target_decay hτ hr x).trans
    (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (by positivity)) (sq_nonneg _))))))

/-- Appendix E, `sec:derivative`. Summing the pole approximation with
the derivative weights and dividing by their mass is valid uniformly
over a disk of complex roots of any given finite radius. -/
theorem pole_error (i : Fin k) {A : ℕ → ℝ} {μ : ℕ → FinitePrior Alt}
    (hτ : 0 < τ) (hM : 0 < M) (hA : Tendsto A atTop atTop)
    (hN : ∀ᶠ j in atTop, Z τ (μ j) * Real.exp ((A j)^2/(2*τ)) / (A j)^(k+4) ≤
      N i (A j) (μ j))
    (hm : ∀ᶠ j in atTop, Best i (μ j) (A j) τ M 0)
    (hK : 1 ≤ K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ r : ℂ, ‖r‖ ≤ K →
      (∑ x : (μ j).indices, derivativeWeight i (A j) (μ j) x *
        ‖J i (A j) 1 (r^2) r x - poleTarget τ r x‖) /
        mass i (μ j) (A j) τ 1 < ε := by
  let L := 1+2*τ*Real.exp (K^2/τ)
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨δ,hδ,hs⟩ := err_near i hτ M hK (half_pos hε)
  filter_upwards [hA.eventually hs,hA.eventually (err_far i hτ hK hδ),
    pole_mass_small i hτ hM hA hN hm hδ (div_pos (half_pos hε) hL),
    hN,hm,hA.eventually (eventually_gt_atTop 0)] with j hnear hfar htail hn hbest ha
  intro r hr
  let P := fun x : (μ j).indices => |radius x/A j - 1/τ| < δ
  have h₁ := hnear _ hbest r hr (Finset.univ.filter P) (fun _ hx => (Finset.mem_filter.mp hx).2)
  have h₂ := hfar _ hn r hr (Finset.univ.filter fun x => ¬P x)
    (fun _ hx => le_of_not_gt (Finset.mem_filter.mp hx).2)
  have h₃ := (div_le_div_of_nonneg_right h₂ (mass_pos i _ ha τ 1).le).trans_lt
    (show L * Real.exp (-(τ*δ^2/8)*(A j)^2) / mass i (μ j) (A j) τ 1 < ε/2 by
      rw [mul_div_assoc]
      exact (lt_div_iff₀' hL).mp htail)
  rw [← Finset.sum_filter_add_sum_filter_not _ P,add_div]
  exact (add_lt_add h₁ h₃).trans_eq (add_halves ε)

end CLRT.Scale
