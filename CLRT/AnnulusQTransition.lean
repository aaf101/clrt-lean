module

public import CLRT.AnnulusQAssembly
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Control on the taper transition in Appendix F, `sec:rapid`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace CLRT.Annulus
open Finset (range)
open scoped ContDiff
variable {J : ℕ}

namespace Critical
variable {n m : ℕ}

variable {α : ℝ} {f : ℝ → ℝ} {P : ℕ → ℝ → ℝ}

private theorem multiplier_bound (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (hz : zStar hα = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℝ in atTop,
      |multiplier₀ q (knownCritical n α q)| ≤ C ∧
      |multiplier₁ q (knownCritical n α q)| ≤ C ∧
      |multiplier₂ q (knownCritical n α q)| ≤ C := by
  obtain ⟨h₀,h₁,h₂⟩ := multiplier_limits n hα hz
  let C : ℝ := (n:ℝ)+2
  have hC : 0 < C := by unfold C; positivity
  have hn : 1 < C := by unfold C; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hn' : |-(↑n+1:ℝ)| < C := by
    rw [abs_neg,abs_of_pos (by positivity)]
    unfold C
    linarith
  refine ⟨C,hC,?_⟩
  filter_upwards [h₀.abs.eventually (gt_mem_nhds hn'),h₁.abs.eventually
    (gt_mem_nhds (show |(-1:ℝ)| < C by simpa using hn)),h₂.abs.eventually
    (gt_mem_nhds (show |(0:ℝ)| < C by simpa using hC))] with q h₃ h₄ h₅
  exact ⟨le_of_lt h₃,le_of_lt h₄,le_of_lt h₅⟩

def CoarseHeat (n : ℕ) : Prop :=
  ∀ m : ℕ, m ≤ 2 → ∀ f, RegularProfile (n+1) f →
    ∃ C : ℝ, 0 < C ∧ ∀ B ≥ (2:ℝ), ∀ x ≥ (1/2:ℝ), ∀ l > (0:ℝ),
      |heatScale n m f B l x| * x^(n+1) ≤ C


private theorem coarse_single (hα : α ∈ Ioo (0:ℝ) 1) (hz : zStar hα = 1)
    (hh : CoarseHeat n) (hf : RegularProfile (n+1) f) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℝ in atTop, ∀ x ≥ (1/2:ℝ), ∀ l > (0:ℝ),
      |quadraticCoeff (heat n (scaled f B l)) (B*x) (knownCritical n α ((B*x)^2))| *
        x^(n+1) ≤ C := by
  obtain ⟨D,hD,hd⟩ := multiplier_bound n hα hz
  obtain ⟨A,hA,ha⟩ := hh 0 (by norm_num) f hf
  obtain ⟨K,hK,hk⟩ := hh 1 (by norm_num) f hf
  obtain ⟨C,hC,hc⟩ := hh 2 le_rfl f hf
  obtain ⟨q,hq⟩ := eventually_atTop.mp hd
  refine ⟨D*A+D*K+D*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (2*q)] with B hB hB' x hx l hl
  have hx' : 0 < x := by linarith
  have hu : B/2 ≤ B*x := by nlinarith
  have ht : 1 ≤ B*x := by linarith
  have hq' : q ≤ (B*x)^2 := by nlinarith
  obtain ⟨h₀,h₁,h₂⟩ := hq _ hq'
  rw [quadraticCoeff_group _ (zero_lt_one.trans_le ht)]
  apply (mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)).trans
  rw [add_mul]
  refine add_le_add ?_ ?_
  · apply (mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)).trans
    rw [add_mul,abs_mul,abs_mul,mul_assoc,mul_assoc]
    have h₃ := ha B hB x hx l hl
    have h₄ := hk B hB x hx l hl
    simp only [heatScale,pow_zero,iteratedDeriv_zero,one_mul,pow_one,iteratedDeriv_one] at h₃ h₄
    exact add_le_add (mul_le_mul h₀ h₃ (by positivity) hD.le)
      (mul_le_mul h₁ h₄ (by positivity) hD.le)
  rw [abs_mul,mul_assoc]
  have h₅ := hc B hB x hx l hl
  simp only [heatScale,iteratedDeriv_succ,iteratedDeriv_zero] at h₅
  exact mul_le_mul h₂ h₅ (by positivity) hD.le


/-- `sec:rapid`, F.3. Uniform coarse decay all the way through the
transition of the taper, with no Taylor expansion required there. -/
theorem coarse_total (hα : α ∈ Ioo (0:ℝ) 1) (hz : zStar hα = 1) (hh : CoarseHeat n)
    (hp : ∀ j ≤ J, RegularProfile (n+1) (P j)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℝ in atTop, ∀ M : ℕ, ∀ x ≥ (1/2:ℝ),
      |quadraticCoeff (heat n (tapered J M P B)) (B*x) (knownCritical n α ((B*x)^2))| *
        x^(n+1) ≤ C := by
  choose! C hC hc using fun j (hj : j ∈ range (J+1)) =>
    coarse_single hα hz hh (hp j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
  refine ⟨∑ j ∈ range (J+1), C j,Finset.sum_pos hC ⟨0,by simp⟩,?_⟩
  have hh' := (eventually_all_finset _).mpr hc
  filter_upwards [hh',eventually_ge_atTop (1:ℝ)] with B hB hb M x hx
  have hx' : 0 < x := by linarith
  have hb' := zero_lt_one.trans_le hb
  rw [qLinear n (fun j hj => (hp j hj).smooth.continuous) M hb' (mul_pos hb' hx')]
  apply (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [abs_mul,abs_of_nonneg (show 0 ≤ (1/B^2)^j by positivity),mul_assoc]
  have ht : 1/B^2 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hb) (sq_nonneg _)
  exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) ht)).trans
    (hB j hj x hx (B^M/B) (by positivity))

end Critical
end CLRT.Annulus
