module

public import CLRT.LaplaceBeta
public import CLRT.LaplaceChi
public import CLRT.ReserveStrips
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Residual intervals for the moving invariant improvement in `sec:angular`. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace CLRT.MovingReserve
open ProbabilityTheory Laplace

variable {n k : ℕ} {a r y d b t H η z D Q v : ℝ}

variable {p x u w ε α L c C B s : ℝ}

private theorem gamma_lower (hp : 1/2 ≤ p) (hx : 1 ≤ x) :
    (1/2:ℝ)^p / Real.Gamma p * Real.exp (-x) ≤ gammaPDFReal p (1/2) x := by
  have hp' : 0 < p := by linarith
  have hx' : 0 < x := by linarith
  have hg := Real.Gamma_pos_of_pos hp'
  have he : x^(1/2:ℝ) ≤ Real.exp (x/2) := by
    rw [← Real.sqrt_eq_rpow,Real.sqrt_le_iff]
    refine ⟨(Real.exp_pos _).le,?_⟩
    rw [sq,← Real.exp_add,add_halves]
    linarith [Real.add_one_le_exp x]
  have hh : Real.exp (-(x/2)) ≤ x^(p-1) := by
    have hn : Real.exp (-(x/2)) ≤ x^(-(1/2):ℝ) := by
      rw [Real.exp_neg,Real.rpow_neg hx'.le]
      simpa only [one_div] using one_div_le_one_div_of_le (by positivity) he
    exact hn.trans (Real.rpow_le_rpow_of_exponent_le hx (by linarith))
  rw [gammaPDFReal,ite_eq_left hx'.le,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact le_trans (le_of_eq (by rw [← Real.exp_add];congr 1;ring))
    (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le)


/-- The lower and upper comparison intervals use u = 0 and u = 3/4. -/
def band (R u : ℝ) := Icc (R+u) (R+u+1/4)

def bandMass (n : ℕ) (R u : ℝ) := (chiSqLaw (n+1)).real (band R u)

theorem bandMass_measurable (n : ℕ) (u : ℝ) : Measurable (fun R => bandMass n R u) := by
  let G : ℝ → ℝ → ℝ := fun R => (band R u).indicator 1
  have he : (fun R => bandMass n R u) = (fun R => ∫ y, G R y ∂chiSqLaw (n+1)) :=
    funext fun R => (integral_indicator_one (show MeasurableSet (band R u) from measurableSet_Icc)).symm
  have hm : Measurable (Function.uncurry G) := by
    exact measurable_one.indicator ((measurableSet_le (measurable_fst.add measurable_const)
      measurable_snd).inter (measurableSet_le measurable_snd
        ((measurable_fst.add measurable_const).add measurable_const)))
  rw [he]
  exact hm.stronglyMeasurable.integral_prod_right.measurable

theorem bandMass_mem (n : ℕ) {R : ℝ} (hR : 1 ≤ R) (hu : 0 ≤ u) :
    bandMass n R u ∈ Ioc (0:ℝ) 1 := by
  constructor
  · apply ENNReal.toReal_pos _ (measure_ne_top _ _)
    exact ((chiSqLaw_interval n (show 0 ≤ R+u by linarith)
      (show R+u < R+u+1/4 by linarith)).trans_le (measure_mono Ioo_subset_Icc_self)).ne'
  · simp [bandMass]

theorem bandMass_bound (n : ℕ) :
    ∃ c : ℝ, 0<c ∧ ∀ R ≥ (1:ℝ), ∀ u ∈ Icc (0:ℝ) (3/4), c*Real.exp (-R) ≤ bandMass n R u := by
  let a := ((n:ℝ)+1)/2
  have ha : 1/2 ≤ a := by unfold a; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have ha' : 0 < a := by linarith
  have hg := Real.Gamma_pos_of_pos ha'
  let C := (1/2:ℝ)^a / Real.Gamma a
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C*Real.exp (-1)/4,by positivity,?_⟩
  intro R hR u hu
  have hm : MeasurableSet (band R u) := measurableSet_Icc
  have h₁ : bandMass n R u = ∫ y in band R u, gammaPDFReal a (1/2) y := by
    rw [bandMass,chi_gamma,← integral_indicator_one hm,
      gamma_expectation ha' (by norm_num),← integral_indicator hm]
    exact integral_congr_ae (ae_of_all _ fun y => by
      by_cases hy : y ∈ band R u <;> simp [hy])
  have hi := (gamma_integrable ha' (show (0:ℝ) < 1/2 by norm_num)).integrableOn
    (s:=band R u)
  have h₂ := setIntegral_mono_on (f:=fun _ => C*Real.exp (-1-R))
    (integrableOn_const (by unfold band;finiteness)) hi hm (fun x hx => by
      refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le)
        (gamma_lower ha (by linarith [hx.1,hu.1]))
      linarith [hx.2,hu.2])
  rw [setIntegral_const,smul_eq_mul,band,Real.volume_real_Icc,show R+u+1/4-(R+u)=1/4 by ring,
    max_eq_left (by norm_num),sub_eq_add_neg,Real.exp_add] at h₂
  rw [h₁]
  exact (le_of_eq (by ring)).trans h₂

end CLRT.MovingReserve
