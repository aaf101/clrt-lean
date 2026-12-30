module

public import CLRT.PlugRawPurifyLaw
public import CLRT.SphereEquivalent
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! From the squared coordinate to the marginal density in `sec:Fproperties`. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace CLRT.SphereMarginal
open Real

open ProbabilityTheory

variable {k n : ℕ} {x t ρ : ℝ}


/-- Marginal density on the interior of the unit interval in absolute value. -/
def normFactor (k : ℕ) := Gamma ((k:ℝ)/2) / (√Real.pi * Gamma (((k:ℝ)-1)/2))

def exponent (k : ℕ) := ((k:ℝ)-3)/2

def density (k : ℕ) (x : ℝ) := normFactor k * (1-x^2)^(exponent k)

theorem normFactor_pos (hk : 2 ≤ k) : 0 < normFactor k := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  exact div_pos (Gamma_pos_of_pos (by linarith))
    (mul_pos (sqrt_pos.mpr Real.pi_pos) (Gamma_pos_of_pos (by linarith)))

theorem exponent_gt (hk : 2 ≤ k) : -1 < exponent k := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  unfold exponent; linarith

theorem exponent_add (k : ℕ) : exponent k + 1 = ((k:ℝ)-1)/2 := by
  unfold exponent; ring

theorem density_pos (hk : 2 ≤ k) (hx : x ∈ Ioo (-1:ℝ) 1) : 0 < density k x := by
  have hh : x^2 < 1 := by nlinarith [hx.1,hx.2]
  exact mul_pos (normFactor_pos hk) (rpow_pos_of_pos (sub_pos.mpr hh) _)

theorem density_neg (k : ℕ) (x : ℝ) : density k (-x) = density k x := by
  simp only [density,neg_sq]

theorem density_measurable (k : ℕ) : Measurable (density k) := by
  unfold density; fun_prop

private theorem sq_mem (hx : x ∈ Ioo (0:ℝ) 1) : x^2 ∈ Ioo (0:ℝ) 1 :=
  ⟨sq_pos_of_pos hx.1,by nlinarith [hx.1,hx.2]⟩

private theorem beta_density (k : ℕ) (hx : x ∈ Ioo (0:ℝ) 1) :
    x * betaPDFReal (1/2) (((k:ℝ)-1)/2) (x^2) = density k x := by
  rw [betaPDFReal,ite_eq_left (show 0 < x^2 ∧ x^2 < 1 from sq_mem hx),
    ← rpow_natCast_mul hx.1.le,show (↑(2:ℕ):ℝ)*(1/2-1) = -1 by norm_num,rpow_neg_one,
    beta,Gamma_one_half_eq,show 1/2 + ((k:ℝ)-1)/2 = (k:ℝ)/2 by ring,
    show ((k:ℝ)-1)/2-1 = exponent k by unfold exponent; ring]
  rw [density,normFactor,one_div,inv_div,←mul_assoc,←mul_assoc,
    mul_comm x,mul_assoc _ x,mul_inv_cancel₀ hx.1.ne',mul_one]

private theorem square_integral (f : ℝ → ℝ) :
    (∫ t in Ioo (0:ℝ) 1, f t) = ∫ u in Ioo (0:ℝ) 1, 2*u*f (u^2) := by
  let S := Ioo (0:ℝ) 1
  let g := fun u : ℝ => u^2
  have he : g '' S = S := by
    ext t
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact sq_mem hu
    intro ht
    exact ⟨√t,⟨sqrt_pos.mpr ht.1,(Real.sqrt_lt ht.1.le zero_le_one).mpr (by simpa using ht.2)⟩,sq_sqrt ht.1.le⟩
  have hd : ∀ x ∈ S, HasDerivWithinAt g (2*x) S x := by
    intro x _
    simpa [g] using ((hasDerivAt_id' x).fun_pow 2).hasDerivWithinAt (s:=S)
  have hm : StrictMonoOn g S := fun _ hx _ hy hxy => (sq_lt_sq₀ hx.1.le hy.1.le).mpr hxy
  have hh := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hm.injOn f
  rw [he] at hh
  apply hh.trans
  exact setIntegral_congr_fun measurableSet_Ioo fun u hu => by
    simp only [smul_eq_mul,abs_of_pos (mul_pos zero_lt_two hu.1),g]


private theorem beta_integral (hk : 2 ≤ k) (f : ℝ → ℝ) :
    (∫ t, f t ∂Plug.refLaw k) = ∫ x in Ioo (0:ℝ) 1, 2 * density k x * f (x^2) := by
  let b := ((k:ℝ)-1)/2
  have hb : 0 < b := by
    have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
    unfold b; linarith
  have hn (t : ℝ) : 0 ≤ betaPDFReal (1/2) b t := by
    by_cases h : 0 < t ∧ t < 1
    · exact (betaPDFReal_pos h.1 h.2 (by norm_num) hb).le
    simp [betaPDFReal,h]
  rw [Plug.refLaw_beta hk]
  unfold betaMeasure betaPDF
  rw [integral_withDensity_eq_integral_toReal_smul
      (measurable_betaPDFReal (1/2) b).ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp only [smul_eq_mul,ENNReal.toReal_ofReal (hn _)]
  have hm (t : ℝ) (ht : t ∉ Ioo (0:ℝ) 1) : betaPDFReal (1/2) b t * f t = 0 := by
    change ¬(0 < t ∧ t < 1) at ht
    simp [betaPDFReal,ht]
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero hm,square_integral]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  dsimp only
  rw [←beta_density k hx]
  unfold b; ring

def coord (u : Fin (n+2) → ℝ) := u 0

theorem coord_meas (n : ℕ) : Measurable (coord (n:=n)) := measurable_pi_apply _

theorem expectation (n : ℕ) (f : ℝ → ℝ) (hm : Measurable f)
    (hi : Integrable (fun u => f (coord u)) (directions (n+2))) :
    (∫ u, f (coord u) ∂directions (n+2)) =
      ∫ x in Ioo (0:ℝ) 1, density (n+2) x * (f x + f (-x)) := by
  have hs : MeasurePreserving (fun u : Fin (n+2) → ℝ => -u)
      (directions (n+2)) (directions (n+2)) :=
    ⟨measurable_neg,directions_rotate (LinearIsometryEquiv.neg ℝ (E:=Vec (n+2)))⟩
  have hi' : Integrable (fun u => f (-coord u)) (directions (n+2)) :=
    (hs.integrable_comp hi.aestronglyMeasurable).mpr hi
  have he : (∫ u, f (-coord u) ∂directions (n+2)) = ∫ u, f (coord u) ∂directions (n+2) := by
    have he' := integral_map_of_stronglyMeasurable (μ:=directions (n+2)) hs.measurable
      (hm.comp (coord_meas n)).stronglyMeasurable
    rw [hs.map_eq] at he'
    exact he'.symm
  let g (t : ℝ) := (f (√t) + f (-√t))/2
  have hg : Measurable g := ((hm.comp measurable_id.sqrt).add
    (hm.comp measurable_id.sqrt.neg)).div_const _
  have hh := beta_integral (show 2 ≤ n+2 by omega) g
  rw [Plug.refLaw,integral_map_of_stronglyMeasurable (by fun_prop) hg.stronglyMeasurable] at hh
  refine Eq.trans ?_ (hh.trans ?_)
  · have he' : (fun u => g ((u 0)^2)) = (fun u : Fin (n+2) → ℝ =>
        (f (coord u) + f (-coord u))/2) := by
      funext u
      unfold g coord
      rw [sqrt_sq_eq_abs]
      rcases le_total 0 (u 0) with h|h
      · rw [abs_of_nonneg h]
      rw [abs_of_nonpos h,neg_neg,add_comm]
    rw [he',integral_div,integral_add hi hi',he]
    ring
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  dsimp only [g]
  rw [sqrt_sq hx.1.le]
  ring

theorem half_mass (n : ℕ) : (∫ x in Ioo (0:ℝ) 1, density (n+2) x) = 1/2 := by
  have h := expectation n (fun _ => 1) measurable_const (integrable_const 1)
  rw [integral_const,probReal_univ,one_smul,integral_mul_const] at h
  linarith only [h]

theorem density_integrable (n : ℕ) : IntegrableOn (density (n+2)) (Ioo (0:ℝ) 1) := by
  by_contra h
  have he := half_mass n
  rw [integral_undef h] at he
  norm_num at he

end CLRT.SphereMarginal
