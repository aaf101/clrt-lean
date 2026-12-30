module

public import CLRT.PlugGain
public import CLRT.PlugExchange
public import CLRT.PlugAngle
public import CLRT.PlugRawPurify
public import CLRT.PlugSizeRawInvar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
namespace CLRT.Plug
open Real Conditional Estimated
variable {k m n : ℕ} {A B K R S : Mat} {x z y a b u v : ℝ}

variable {γ : ℝ}

/-- `sec:plugangle`. One rule on the projected Gram matrix matches all
null rejection probabilities. Its power is strictly higher for every
nonzero first-column mean, even when the second mean vanishes. -/
theorem projected_improvement (n : ℕ) (hm : 2 ≤ m) (hγ : γ ∈ Ioo (0:ℝ) 1) :
    ∃ τ : Test Mat, ∀ a b : ℝ, ∀ u : Fin (n+2) → ℝ, colSq u = 1 →
      let ν := (columnsLaw (a • u) (b • u)).prod (columnsLaw (0:Fin m → ℝ) 0)
      let powerAt := fun ψ : Test Mat => ∫ p, ψ.reject (gram p) ∂ν
      let φ := matrixRule (n+1) m hγ
      (a = 0 → powerAt τ = powerAt φ) ∧ (a ≠ 0 → powerAt φ < powerAt τ) := by
  obtain ⟨P,d,c,h⟩ := patch_exists n hm hγ
  obtain ⟨τ,hx⟩ := exchange hm h
  refine ⟨τ,?_⟩
  intro a b u hu ν powerAt φ
  let j : Fin (n+2) := 0
  obtain ⟨hi,he⟩ := flag_change (by omega) hm j h.mass hx a b hu
  obtain ⟨hn,ha⟩ := angle_gain (show 2 ≤ n+2+m by omega) P.r_pos P.small a b (noisyF P d j)
    (noisyF_measurable P d j)
    (fun w hw => ⟨noisyF_strict h.radius h.small j hw,noisyF_convex h.radius h.small j hw,
      (noisyF_cont P d j w).continuousOn⟩) (fun x _ => noisyF_zero P d j x) hi
  constructor
  · intro h₀
    apply sub_eq_zero.mp
    exact he.trans (by rw [hn h₀,mul_zero,mul_zero])
  · intro h₁
    exact sub_pos.mp ((mul_pos (exp_pos _) (mul_pos h.mass (ha h₁))).trans_eq he.symm)

open PlugRaw

/-- `thm:estimated`. The randomization in the matrix exchange is
implemented by the data. This decision is independent of the covariance. -/
theorem binary_improvement (n : ℕ) (hm : 2 ≤ m) (hγ : γ ∈ Ioo (0:ℝ) 1) :
    ∃ ψ : Test (Columns (n+2) × Columns m), ψ.Binary ∧ Invar ψ ∧
      ∀ a b : ℝ, ∀ u : Fin (n+2) → ℝ, colSq u = 1 →
      let ν := (columnsLaw (a • u) (b • u)).prod (columnsLaw (0:Fin m → ℝ) 0)
      let t := ∫ p, ψ.reject p ∂ν
      let f := ∫ p, (baseRule (n+1) m hγ).reject p ∂ν
      (a = 0 → t = f) ∧ (a ≠ 0 → f < t) := by
  obtain ⟨τ,hτ⟩ := projected_improvement n hm hγ
  obtain ⟨ψ,hb,hi,hψ⟩ := PlugRaw.purify (k:=n+2) hm τ
  refine ⟨ψ,hb,hi,?_⟩
  intro a b u hu ν
  have he : (∫ p, (baseRule (n+1) m hγ).reject p ∂ν) =
      ∫ p, (matrixRule (n+1) m hγ).reject (gram p) ∂ν := by
    apply integral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (scatter_pd hm)] with p hp
    exact matrixRule_eq _ hγ (by omega) p hp
  have hg : (∫ p, ψ.reject p ∂ν) = ∫ p, τ.reject (gram p) ∂ν := hψ _ _
  rw [he,hg]
  exact hτ a b u hu

end CLRT.Plug
