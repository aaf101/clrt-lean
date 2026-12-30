module

public import CLRT.AnnulusQAssembleBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform approximation by the critical quadratic profiles in Appendix F, `sec:rapid`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace CLRT.Annulus
open Finset (range)
open scoped ContDiff
variable {J : ℕ}

namespace Critical
variable {n m : ℕ}

/-- `sec:rapid`, F.3. The full tapered weight cancels the remaining
linear coefficient, uniformly up to half the taper radius. -/
theorem critical_assembly (n J : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (hz : zStar hα = 1) (h₀ : HeatSeries n J 0) (h₁ : HeatSeries n J 1)
    (h₂ : HeatSeries n J 2) (A : ℕ → ℝ → ℝ) (ha : A 0 = bump)
    (hr : ∀ i ≤ J, RegularBump (A i)) :
    ∃ P : ℕ → ℝ → ℝ, P 0 = profile (n+1) bump ∧
      (∀ j ≤ J, RegularProfile (n+1) (P j)) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℝ in atTop, ∀ M : ℕ, ∀ x ≥ (1/2:ℝ), 2*(B*x) ≤ B^M →
        |assembled J A B x + quadraticCoeff (heat n (tapered J M P B))
          (B*x) (knownCritical n α ((B*x)^2))| * x^(n+1+2) ≤ C*(1/B^2)^(J+1) := by
  obtain ⟨G,hg,hG,he⟩ := quadratic_series n J hα hz h₀ h₁ h₂
  obtain ⟨P,hp,hP,hc⟩ := critical_profiles (Nat.succ_pos n) A ha hr G hg
    (fun i hi hi' f hf => (hG i hi hi' f hf).weaken (by omega))
  let F := fun f B l x => quadraticCoeff (heat n (scaled f B l)) (B*x)
    (knownCritical n α ((B*x)^2))
  obtain ⟨C,hC,h⟩ := sum_error (F:=F) (G:=G) he hG hP hc
  refine ⟨P,hp,hP,C,hC,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with B hB hb M x hx hl
  have hx' : 0 < x := by linarith
  rw [qLinear n (fun j hj => (hP j hj).smooth.continuous) M hb (mul_pos hb hx')]
  exact hB x hx (B^M/B) ((le_div_iff₀ hb).mpr (by linarith only [hl]))

end Critical
end CLRT.Annulus
