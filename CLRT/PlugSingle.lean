module

public import CLRT.PlugSingleTie
public import CLRT.Classification
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Topology Filter
namespace CLRT.PlugOne
open Conditional (gaussian)
variable {n k : ℕ} {a t h c σ : ℝ}

/-- `sec:plugone`. A weak dominator over the scale subexperiment must
agree with the ratio rule almost everywhere under the centered law.
In particular, the competitor can be fully randomized and depend on
both columns. -/
theorem ratio_unique (j : Fin k) (u v : Fin k → ℝ) (hu : colSq u = 1)
    (hc : c ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns k))
    (hn : ∀ σ : ℝ, 0 < σ → power (law u v) ψ (0,σ) ≤ power (law u v) (ratio u c) (0,σ))
    (ha : ∀ σ : ℝ, 0 < σ → ∀ a : ℝ, a ≠ 0 →
      power (law u v) (ratio u c) (a,σ) ≤ power (law u v) ψ (a,σ)) :
    ψ.reject =ᵐ[columnsLaw 0 0] (ratio u c).reject :=
  unique_of_ties j u v hu hc ψ zero_lt_one
    (fun σ hσ => law_tie u v (hn σ hσ) (ha σ hσ))
    (ha 1 zero_lt_one 1 one_ne_zero) (ha 1 zero_lt_one (-1) (by norm_num))

def model (u v : Fin k → ℝ) (p : ℝ × Ioi (0:ℝ)) := law u v (p.1,p.2)

theorem ratio_admissible (j : Fin k) (u v : Fin k → ℝ) (hu : colSq u = 1)
    (hc : c ∈ Ioo (0:ℝ) 1) :
    Admissible (model u v) (fun p => p.1 = 0) (ratio u c) := by
  apply admissible_of_power_eq
  intro ψ hw p
  obtain ⟨hn,ha⟩ := (weaklyImproves_iff _ _ _ _).mp hw
  have he := ratio_unique j u v hu hc ψ
    (fun σ hσ => hn (0,⟨σ,hσ⟩) rfl)
    (fun σ hσ a h => ha (a,⟨σ,hσ⟩) h)
  exact integral_congr_ae ((law_ac j u v p.1 p.2.2).ae_le he)

/-- The angle cutoff in `sec:plugone` at the nominal index γ, where
m is the number of residual degrees of freedom. -/
def angleCut (m : ℕ) {γ : ℝ} (hγ : γ ∈ Ioo (0:ℝ) 1) :=
  sqrt (zStar hγ ^ 2 / ((m:ℝ) + zStar hγ ^ 2))

theorem angleCut_mem {m : ℕ} (hm : 0 < m) {γ : ℝ} (hγ : γ ∈ Ioo (0:ℝ) 1) :
    angleCut m hγ ∈ Ioo (0:ℝ) 1 := by
  have hz := (zStar_spec hγ).1
  have hp : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  unfold angleCut
  refine ⟨by positivity,(sqrt_lt (by positivity) zero_le_one).mpr ?_⟩
  rw [one_pow,div_lt_one (by positivity)]
  exact lt_add_of_pos_left _ hp

theorem ratio_spectral {m : ℕ} (hm : 0 < m) {γ : ℝ} (hγ : γ ∈ Ioo (0:ℝ) 1)
    (u : Fin k → ℝ) (p : Columns k) (hp : 0 < colSq p.1)
    (hs : colDot u p.1 ^ 2 < colSq p.1) :
    (ratio u (angleCut m hγ)).reject p = 1 ↔
      zStar hγ ^ 2 < Estimated.spectral m (colDot u p.1 ^ 2 / colSq p.1) -
        Estimated.spectral m 0 := by
  have hR := sqrt_pos.mpr hp
  have hc := sq_pos_of_pos (zStar_spec hγ).1
  have he := Estimated.plug_one_rejection (Nat.cast_pos.mpr hm) hc hR
    (x := colDot u p.1) (by rw [sq_sqrt hp.le];exact (div_lt_one hp).mpr hs)
  rw [sq_sqrt hp.le] at he
  rw [he,mul_comm (sqrt (colSq p.1))]
  have h (A : Prop) [Decidable A] : (if A then (1:ℝ) else 0) = 1 ↔ A := by
    by_cases h : A <;> simp [h]
  exact h _

theorem one_admissible {m : ℕ} (hm : 0 < m) {γ : ℝ} (hγ : γ ∈ Ioo (0:ℝ) 1)
    (u v : Fin (1+m) → ℝ) (hu : colSq u = 1) :
    Admissible (model u v) (fun p => p.1 = 0) (ratio u (angleCut m hγ)) :=
  ratio_admissible ⟨0,by omega⟩ u v hu (angleCut_mem hm hγ)

end CLRT.PlugOne

