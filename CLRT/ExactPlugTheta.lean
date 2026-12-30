module

public import CLRT.SphereMarginalDensity
import all CLRT.SphereMarginalDensity
public import CLRT.PlugAngle
import all CLRT.PlugAngle
import all CLRT.PlugAngleShift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Angular density of the two triangular coordinates in `sec:plugangle`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff
namespace CLRT.Plug
open Real

variable {k n m : ℕ} {u : Fin k → ℝ}


open SphereMarginal Conditional ProbabilityTheory


def theta (v : Fin (n+2) → ℝ) := arccos (v 0)


private theorem cos_image : cos '' Ioo (0:ℝ) π = Ioo (-1:ℝ) 1 := by
  ext x
  constructor
  · rintro ⟨t,ht,rfl⟩
    have ht' := Ioo_subset_Icc_self ht
    have hu := strictAntiOn_cos ht' (right_mem_Icc.mpr pi_pos.le) ht.2
    have hl := strictAntiOn_cos (left_mem_Icc.mpr pi_pos.le) ht' ht.1
    simpa only [cos_zero,cos_pi,mem_Ioo] using And.intro hu hl
  · intro hx
    exact ⟨arccos x,⟨arccos_pos.mpr hx.2,arccos_lt_pi.mpr hx.1⟩,cos_arccos hx.1.le hx.2.le⟩


private theorem spherical_angle (n : ℕ) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) π) :
    |-sin t| * density (n+2) (cos t) = normFactor (n+2) * sin t ^ n := by
  have hs := sin_pos_of_mem_Ioo ht
  rw [abs_neg,abs_of_pos hs,density,
    show 1-cos t^2 = sin t^2 by linarith only [sin_sq_add_cos_sq t],
    ← rpow_natCast_mul hs.le, mul_comm (sin t), mul_assoc, ← rpow_add_one hs.ne',
    show (↑(2:ℕ):ℝ)*exponent (n+2)+1 = n by unfold exponent; push_cast; ring,
    rpow_natCast]


theorem theta_integral (n : ℕ) (f : ℝ → ℝ) (hm : Measurable f)
    {C : ℝ} (hb : ∀ t, ‖f t‖ ≤ C) :
    (∫ v, f (theta v) ∂directions (n+2)) =
      normFactor (n+2) * ∫ t in Ioo (0:ℝ) π, sin t ^ n * f t := by
  let g := fun x => f (arccos x)
  have hg : Measurable g := hm.comp continuous_arccos.measurable
  have hi : Integrable (fun v => g (coord v)) (directions (n+2)) :=
    Integrable.of_bound (hg.comp (coord_meas n)).aestronglyMeasurable C
      (ae_of_all _ fun _ => hb _)
  have h₁ := (density_integrable n).mul_bdd (c:=C) hg.aestronglyMeasurable
    (ae_of_all _ fun _ => hb _)
  have h₂ := (density_integrable n).mul_bdd (c:=C)
    (hg.comp measurable_neg).aestronglyMeasurable (ae_of_all _ fun _ => hb _)
  have he := (expectation n g hg hi).trans (split_integral n g h₁ h₂).symm
  have hc := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun x (_ : x ∈ Ioo (0:ℝ) π) => (hasDerivAt_cos x).hasDerivWithinAt)
    (strictAntiOn_cos.mono Ioo_subset_Icc_self).injOn (fun x => density (n+2) x*g x)
  rw [cos_image] at hc
  refine he.trans (hc.trans ?_)
  rw [←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  simp only [g,smul_eq_mul,arccos_cos ht.1.le ht.2.le,←mul_assoc,spherical_angle n ht]



def angleObservation (a b D : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let x := a*D + b*p.1
  let ρ := √(x^2 + b^2*p.2)
  (ρ,arccos ((b/|b|)*x/ρ))


def unitObservation (b : ℝ) (v : Fin (n+2) → ℝ) :=
  (|b| * √(colSq v),theta (direction v))


private theorem observation_eq (a b D : ℝ) (hb : b ≠ 0) (v : Fin (n+2) → ℝ) :
    angleObservation a b D (pair (n+1) v) =
      unitObservation b (Pi.single 0 (a*D/b) + v) := by
  have hp : |b| ≠ 0 := abs_ne_zero.mpr hb
  have he : |b| * √(colSq (Pi.single 0 (a*D/b) + v)) =
      √((a*D+b*(pair (n+1) v).1)^2 + b^2*(pair (n+1) v).2) := by
    rw [shifted_sq, ←sqrt_sq_eq_abs b, ←sqrt_mul (sq_nonneg b)]
    congr 1
    have hh : b*(a*D/b + v 0) = a*D+b*(pair (n+1) v).1 := by
      change b*(a*D/b + v 0) = a*D+b*v 0
      field_simp
    rw [mul_add,←mul_pow,hh]
  dsimp only [angleObservation,unitObservation,theta,direction]
  rw [←he,Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.single_eq_same]
  congr 2
  rw [← div_div]
  have hh : b/|b| * (a*D+b*(pair (n+1) v).1)/|b| = a*D/b+v 0 := by
    change b/|b| * (a*D+b*v 0)/|b| = a*D/b+v 0
    field_simp
    rw [sq_abs]
  rw [hh,div_eq_mul_inv _ (√_),mul_comm]


private theorem obs_expectation (n : ℕ) (a b D : ℝ) (hb : b ≠ 0) (f : Test (ℝ × ℝ)) :
    (∫ p, f.reject (angleObservation a b D p)
      ∂(gaussianReal 0 1).prod (chiSqLaw (n+1))) =
    ∫ v, f.reject (unitObservation b v) ∂gaussian (Pi.single (0:Fin (n+2)) (a*D/b)) := by
  have h₁ : Measurable (angleObservation a b D) := by
    unfold angleObservation; fun_prop
  have h₂ : Measurable (unitObservation (n:=n) b) := by
    unfold unitObservation theta direction colSq; fun_prop
  change (∫ p, (f.reject ∘ angleObservation a b D) p ∂(gaussianReal 0 1).prod (chiSqLaw (n+1))) =
    ∫ v, (f.reject ∘ unitObservation b) v ∂gaussian (Pi.single (0:Fin (n+2)) (a*D/b))
  let w : Fin (n+2) → ℝ := Pi.single (0:Fin (n+2)) (a*D/b)
  have hw : Measurable (fun x => w+x) := by fun_prop
  rw [←(pair_law (n+1)).map_eq,integral_map_of_stronglyMeasurable
      (pair_law (n+1)).measurable (f.measurable.comp h₁).stronglyMeasurable,
    ← shifted_gaussian w,integral_map_of_stronglyMeasurable
      hw (f.measurable.comp h₂).stronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ fun v => congrArg _ (observation_eq a b D hb v))



def angleDensity (n : ℕ) (h t : ℝ) := sin t ^ n * exp (h*cos t)


theorem theta_tilt (n : ℕ) (g : Test ℝ) (h : ℝ) :
    (∫ v : Fin (n+2) → ℝ, g.reject (theta v) * exp (h*v 0) ∂directions (n+2)) =
      normFactor (n+2) * ∫ t in Ioo (0:ℝ) π, g.reject t * angleDensity n h t := by
  have hm : Measurable (fun t => g.reject t * exp (h*cos t)) := g.measurable.mul (by fun_prop)
  have hb (t : ℝ) : ‖g.reject t * exp (h*cos t)‖ ≤ exp |h| := by
    rw [norm_mul, norm_of_nonneg (g.bounds t).1,norm_of_nonneg (exp_pos _).le]
    refine (mul_le_of_le_one_left (exp_pos _).le (g.bounds t).2).trans (exp_le_exp.mpr ?_)
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg h) (abs_cos_le_one t)
  refine Eq.trans ?_ ((theta_integral n _ hm hb).trans ?_)
  · apply integral_congr_ae
    filter_upwards [directions_unit (0:Fin (n+2))] with v hv
    have hx : (v 0)^2 ≤ 1 := (Finset.single_le_sum (f:=fun j => v j ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ 0)).trans_eq hv
    rw [theta,cos_arccos (by nlinarith) (by nlinarith)]
  · apply congrArg (normFactor (n+2)*·)
    apply integral_congr_ae
    filter_upwards with t
    unfold angleDensity
    ring


private theorem tilted_polar (n : ℕ) (c b : ℝ) (f : Test (ℝ × ℝ)) :
    (∫ v, f.reject (unitObservation b v) ∂gaussian (Pi.single (0:Fin (n+2)) c)) =
      exp (-c^2/2) * ∫ q, normFactor (n+2) * ∫ t in Ioo (0:ℝ) π,
       f.reject (|b| * √q,t) * angleDensity n (c*√q) t ∂volume ∂chiSqLaw (n+2) := by
  let m : Fin (n+2) → ℝ := Pi.single 0 c
  let g := fun v : Fin (n+2) → ℝ => f.reject (unitObservation b v)
  have hm : Measurable g := f.measurable.comp
    (show Measurable (unitObservation (n:=n) b) by
      unfold unitObservation theta direction colSq; fun_prop)
  have hi : Integrable g (gaussian m) :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun _ =>
      (Real.norm_of_nonneg (f.bounds _).1).trans_le (f.bounds _).2)
  have hu : Measurable (fun v => g v * exp (colDot m v)) := hm.mul (by unfold colDot; fun_prop)
  have hp : MeasurePreserving Polar.compose
      ((directions (n+2)).prod (chiSqLaw (n+2))) (gaussian 0) :=
    ⟨Polar.compose_measurable,Polar.gaussian_law 0⟩
  have h₁ := (hp.integrable_comp hu.aestronglyMeasurable).mpr (integrable_shift_exp m hm hi)
  change (∫ v, g v ∂gaussian m) = _
  rw [column_tilt m hm,show colSq m = c^2 by simp [m,colSq,Pi.single_apply,ite_pow],
    ←hp.map_eq,integral_map_of_stronglyMeasurable hp.measurable hu.stronglyMeasurable,
    integral_prod_symm (fun p => g (Polar.compose p)*exp (colDot m (Polar.compose p))) h₁]
  apply congrArg (exp (-c^2/2)*·)
  apply integral_congr_ae
  filter_upwards [angle_chi_pos (n+1)] with q hq
  let F : Test ℝ := ⟨fun t => f.reject (|b| * √q,t),
    f.measurable.comp (measurable_const.prodMk measurable_id),fun _ => f.bounds _⟩
  refine Eq.trans ?_ (theta_tilt n F (c*√q))
  apply integral_congr_ae
  filter_upwards [directions_unit (0 : Fin (n+2))] with v hv
  have hd : direction (Polar.compose (v,q)) = v := by
    simp only [Polar.compose,direction,colSq_smul,hv,mul_one,sq_sqrt hq.le]
    exact inv_smul_smul₀ (sqrt_pos.mpr hq).ne' _
  simp only [g,unitObservation,hd,F]
  simp only [Polar.compose,colSq_smul,hv,mul_one,sq_sqrt hq.le]
  simp [m,colDot,Pi.single_apply,ite_mul,mul_assoc]



def tiltParam (a b D ρ : ℝ) := (b/|b|)*a*D*ρ/b^2


def angleMass (n : ℕ) (h : ℝ) := ∫ t in Ioo (0:ℝ) π, angleDensity n h t


theorem angleMass_pos (n : ℕ) (h : ℝ) : 0 < angleMass n h := by
  let f : Test ℝ := ⟨1,measurable_one,fun _ => ⟨zero_le_one,le_rfl⟩⟩
  have hh := theta_tilt n f h
  simp only [f,Pi.one_apply,one_mul] at hh
  have hi : Integrable (fun v : Fin (n+2) → ℝ => exp (h*v 0)) (directions (n+2)) := by
    refine Integrable.of_bound (by apply Measurable.aestronglyMeasurable;fun_prop) (exp |h|) ?_
    filter_upwards [directions_unit (0:Fin (n+2))] with v hv
    have hx : (v 0)^2 ≤ 1 := (Finset.single_le_sum (f:=fun j => v j ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ 0)).trans_eq hv
    rw [norm_of_nonneg (exp_pos _).le,exp_le_exp]
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (by nlinarith [sq_abs (v 0)])
  have h₀ := angle_strict hi (ae_of_all _ fun _ => exp_pos _)
  rw [hh] at h₀
  exact pos_of_mul_pos_right h₀ (normFactor_pos (by omega : 2 ≤ n+2)).le


def angularMean (n : ℕ) (a b D : ℝ) (f : Test (ℝ × ℝ)) (ρ : ℝ) :=
  (∫ t in Ioo (0:ℝ) π, f.reject (ρ,t)*angleDensity n (tiltParam a b D ρ) t) /
    angleMass n (tiltParam a b D ρ)


private theorem angularMean_measurable (n : ℕ) (a b D : ℝ) (f : Test (ℝ × ℝ)) :
    Measurable (angularMean n a b D f) := by
  have hm : Measurable (fun p : ℝ × ℝ => angleDensity n (tiltParam a b D p.1) p.2) := by
    unfold angleDensity tiltParam; fun_prop
  let μ := (volume : Measure ℝ).restrict (Ioo 0 π)
  exact ((f.measurable.mul hm).stronglyMeasurable.integral_prod_right' (ν := μ)).measurable.div
    (hm.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable


private theorem angularMean_mem (n : ℕ) (a b D : ℝ) (f : Test (ℝ × ℝ)) (ρ : ℝ) :
    angularMean n a b D f ρ ∈ Icc (0:ℝ) 1 := by
  let h := tiltParam a b D ρ
  have hi : IntegrableOn (angleDensity n h) (Ioo 0 π) :=
    (Continuous.integrableOn_Icc (by unfold angleDensity;fun_prop)).mono_set Ioo_subset_Icc_self
  have hn : ∀ᵐ t ∂volume.restrict (Ioo 0 π), 0 ≤ angleDensity n h t :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ ht =>
      mul_nonneg (pow_nonneg (sin_pos_of_mem_Ioo ht).le _) (exp_pos _).le
  have hm : Measurable (fun t => f.reject (ρ,t) * angleDensity n h t) :=
    (f.measurable.comp (measurable_const.prodMk measurable_id)).mul (by unfold angleDensity; fun_prop)
  have hb : ∀ᵐ t ∂volume.restrict (Ioo 0 π),
      f.reject (ρ,t) * angleDensity n h t ∈ Icc (0:ℝ) (angleDensity n h t) :=
    hn.mono fun t ht => ⟨mul_nonneg (f.bounds _).1 ht,mul_le_of_le_one_left ht (f.bounds _).2⟩
  have h₁ := hi.mono' hm.aestronglyMeasurable (hb.mono fun _ ht =>
    (Real.norm_of_nonneg ht.1).trans_le ht.2)
  exact ⟨div_nonneg (integral_nonneg_of_ae (hb.mono fun _ ht => ht.1)) (angleMass_pos _ _).le,
    (div_le_one (angleMass_pos _ _)).mpr (integral_mono_ae h₁ hi (hb.mono fun _ ht => ht.2))⟩

/- Conditional angular density in `sec:plugangle`, expressed for every
bounded measurable rejection function of (ρ, θ). The exponent is
sgn(b) a D ρ cos(θ)/b². Taking the function to depend only on θ at
zero tilt recovers the density proportional to sin(θ)^(N−2). -/

theorem conditional_angle (n : ℕ) (a b D : ℝ) (hb : b ≠ 0) (f : Test (ℝ × ℝ)) :
    let μ := (gaussianReal 0 1).prod (chiSqLaw (n+1))
    (∫ p, f.reject (angleObservation a b D p) ∂μ) =
      ∫ p, angularMean n a b D f (angleObservation a b D p).1 ∂μ := by
  intro μ
  let g : Test (ℝ × ℝ) := ⟨fun p => angularMean n a b D f p.1,
    (angularMean_measurable n a b D f).comp measurable_fst,
    fun p => angularMean_mem n a b D f p.1⟩
  change _ = ∫ p, g.reject (angleObservation a b D p) ∂μ
  rw [obs_expectation n a b D hb f,obs_expectation n a b D hb g,
    tilted_polar, tilted_polar]
  apply congrArg (exp (-(a*D/b)^2/2) * ·)
  apply integral_congr_ae
  filter_upwards with q
  have he : tiltParam a b D (|b| * √q) = a*D/b * √q := by
    unfold tiltParam
    have hp := abs_ne_zero.mpr hb
    field_simp
  simp only [g,angularMean,he]
  have hh := angleMass_pos n (a*D/b*√q)
  unfold angleMass at hh
  rw [integral_const_mul,angleMass,div_mul_cancel₀ _ hh.ne']

end CLRT.Plug

