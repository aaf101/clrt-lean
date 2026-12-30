module

public import CLRT.PlugRawPurifyHaar
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Matrix
open scoped MatrixOrder
namespace CLRT.PlugRaw
open Conditional (gaussian)
variable {n k m N : ℕ} {a b x z y β₀ γ : ℝ}


open RotationAverage

/-- Replace external randomization by the cdf of the squared first
coordinate of the first residual direction, as in `sec:plugangle`. -/
def purified (hm : 2 ≤ m) (τ : Test Plug.Mat) : Test (Columns k × Columns m) where
  reject p := (draw hm (τ.reject (Plug.gram p))).reject (direction p.2.1)
  measurable := measurable_one.indicator (measurableSet_le
    ((seed_measurable hm).comp (direction_measurable.comp
      (measurable_fst.comp measurable_snd))) (τ.measurable.comp (Plug.gram_measurable _ _)))
  bounds p := (draw hm (τ.reject (Plug.gram p))).bounds _

theorem purified_binary (hm : 2 ≤ m) (τ : Test Plug.Mat) :
    (purified (k := k) hm τ).Binary :=
  fun p => draw_binary hm (τ.reject (Plug.gram p)) _

theorem purified_invar (hm : 2 ≤ m) (τ : Test Plug.Mat) :
    Invar (purified (k := k) hm τ) := by
  intro x z y hx hy p hp
  simp only [purified,Plug.gram_action hx hy z p hp]
  simp only [action,upper,scale_direction hx]

theorem purified_haar (hm : 2 ≤ m) (τ : Test Plug.Mat) (p : Columns k × Columns m)
    (hp : 0 < colSq p.2.1) :
    (∫ H, (purified hm τ).reject (spin H p) ∂uniform m) = τ.reject (Plug.gram p) := by
  have hn : p.2.1 ≠ 0 := by
    intro h
    simp [h,colSq] at hp
  simp only [purified,spin_gram]
  simp only [spin,joint,Prod.map,spin_direction]
  exact draw_haar hm (τ.bounds _) (direction p.2.1) (direction_unit hn)

theorem purified_power (hm : 2 ≤ m) (τ : Test Plug.Mat) (s t : Fin k → ℝ) :
    (∫ p, (purified hm τ).reject p ∂(columnsLaw s t).prod (columnsLaw 0 0)) =
      ∫ p : Columns k × Columns m, τ.reject (Plug.gram p)
        ∂(columnsLaw s t).prod (columnsLaw 0 0) := by
  rw [spin_average]
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
    (Measure.quasiMeasurePreserving_fst.ae
      (norm_positive_ae (⟨0,by omega⟩ : Fin m)))] with p hp
  exact purified_haar hm τ p hp

/-- Theorem 4, the final step of `sec:plugangle`. All rejection
probabilities are retained simultaneously, including at the null. -/
theorem purify (hm : 2 ≤ m) (τ : Test Plug.Mat) :
    ∃ ψ : Test (Columns k × Columns m), ψ.Binary ∧ Invar ψ ∧
      ∀ s t : Fin k → ℝ,
        (∫ p, ψ.reject p ∂(columnsLaw s t).prod (columnsLaw 0 0)) =
          ∫ p : Columns k × Columns m, τ.reject (Plug.gram p)
            ∂(columnsLaw s t).prod (columnsLaw 0 0) :=
  ⟨purified hm τ,purified_binary hm τ,purified_invar hm τ,purified_power hm τ⟩

end CLRT.PlugRaw

