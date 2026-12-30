module

public import CLRT.PlugRawPurifyBeta
public import CLRT.PlugRawPurify
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real

namespace CLRT.Plug
open ProbabilityTheory Laplace
open Conditional (gaussian)
variable {n k m N : ℕ} {a b x z y β₀ γ : ℝ}

theorem refLaw_fraction (n : ℕ) :
    refLaw (n+1) = ((chiSqLaw 1).prod (chiSqLaw n)).map fraction := by
  let j : Fin (n+1) := 0
  let e := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j
  have he : MeasurePreserving e (gaussian 0) ((gaussianReal 0 1).prod
      (gaussian (0 : Fin n → ℝ))) := measurePreserving_piFinSuccAbove
        (α := fun _ : Fin (n+1) => ℝ) (fun _ => gaussianReal 0 1) j
  have hx : MeasurePreserving (fun t : ℝ => t^2) (gaussianReal 0 1) (chiSqLaw 1) :=
    ⟨by fun_prop,chiSqLaw_one.symm⟩
  have hy : MeasurePreserving colSq (gaussian 0) (chiSqLaw n) :=
    ⟨by unfold colSq;fun_prop,rfl⟩
  have hp := ((hx.prod hy).comp he)
  rw [refLaw,directions,Measure.map_map (by fun_prop) direction_measurable,← hp.map_eq,
    Measure.map_map fraction_measurable hp.measurable]
  apply Measure.map_congr
  filter_upwards [norm_positive_ae j] with X hX
  have he' : e X = (X 0,fun i => X i.succ) := by
    change (X 0,fun i => X (Fin.succAbove 0 i)) = _
    simp
  simp only [Function.comp_apply,he',Prod.map,direction,Pi.smul_apply,smul_eq_mul,
    mul_pow,inv_pow,sq_sqrt hX.le,fraction]
  simp only [colSq,Fin.sum_univ_succ,div_eq_mul_inv,mul_comm]

theorem refLaw_beta (hm : 2 ≤ m) : refLaw m = betaMeasure (1/2) (((m:ℝ)-1)/2) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [refLaw_fraction,chi_gamma 0,chi_gamma n,gamma_fraction
    (by norm_num) (by positivity) (by norm_num)]
  congr 1 <;> push_cast <;> ring

theorem seed_beta (hm : 2 ≤ m) (u : Fin m → ℝ) :
    PlugRaw.seed hm u = cdf (betaMeasure (1/2) (((m:ℝ)-1)/2)) ((u ⟨0,by omega⟩)^2) := by
  rw [PlugRaw.seed,refLaw_beta hm]

end CLRT.Plug

