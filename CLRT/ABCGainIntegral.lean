module

public import CLRT.ABCGain
public import CLRT.ABCGainSide
import Mathlib.Tactic.Ring

/-! Integration of the lag on the gain side of `eq:ABC`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory CLRT.Volterra CLRT.AngularMixture
namespace CLRT.ABC

variable {k : ℕ} {s : ℂ → ℂ} {w : ℂ → ℕ → ℝ → ℂ} {ν D v : ℝ} {z : ℂ}

/-- At each nonzero angle the entire lag dependence integrates to H.
The remaining signed gain divided by the angle is the factor of the
positive measure used in `lem:singularity`. -/
theorem gain_lag (ψ φ : Test (Columns k)) (hd : 0 < D)
    {p : (Fin k → ℝ) × ℝ} (hp : 0 < p.2) :
    (∫ ξ in Ioc (0:ℝ) D, gainTerm ψ φ (s z) z (exponent ν z) (w z) (ξ,p.2,p.1)) =
      gainSide ψ φ s (fun y => H s w ν D y k) p z := by
  rw [gainSide,gainFactor,H,intervalIntegral.integral_of_le hd.le,← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun ξ _ => ?_
  simp only [gainTerm,factor,weightC,A,Complex.ofReal_div,
    Complex.cpow_sub (s z) 1 (Complex.ofReal_ne_zero.mpr hp.ne'),Complex.cpow_one]
  ring

/-- `eq:ABC`. Absolute convergence and the exact gain integral after
changing integration order and eliminating the lag coordinate. -/
theorem gain_integral (ψ φ : Test (Columns k)) (hd : 0 < D)
    (hi : Integrable (gainTerm ψ φ (s z) z (exponent ν z) (w z)) (joint D v volume)) :
    Integrable (fun p => gainSide ψ φ s (fun y => H s w ν D y k) p z) (gainLaw k v) ∧
      (∫ p, gainTerm ψ φ (s z) z (exponent ν z) (w z) p ∂joint D v volume) =
        ∫ p, gainSide ψ φ s (fun y => H s w ν D y k) p z ∂gainLaw k v := by
  unfold joint at hi ⊢
  unfold gainLaw
  let f := gainTerm ψ φ (s z) z (exponent ν z) (w z)
  let g (p : ℝ × (Fin k → ℝ)) := ∫ ξ in Ioc (0:ℝ) D, f (ξ,p)
  have he : g ∘ Prod.swap =ᵐ[(volume : Measure (Fin k → ℝ)).prod (volume.restrict (Ioc 0 v))]
      fun p => gainSide ψ φ s (fun y => H s w ν D y k) p z := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)]
      with p hp
    exact gain_lag ψ φ hd hp.1
  refine ⟨hi.integral_prod_right.swap.congr he,?_⟩
  rw [integral_prod_symm _ hi,← integral_congr_ae he]
  exact (integral_prod_swap g).symm

end CLRT.ABC
