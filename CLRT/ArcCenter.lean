module

public import CLRT.ResidualCDF
public import CLRT.PositiveBranch

/-!
# The moving positive center in the calibration argument

Appendix B.1, immediately after `eq:continuation-sectors`. We use
y = √x, so x^ν = y^(n+1) in dimension n+2. The weight L is
nonnegative. Clamping it below at zero gives a continuous extension.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology

namespace CLRT

/-- The real left-hand side of the centering equation. -/
def arcMass (n : ℕ) (L y : ℝ) : ℝ :=
  (residualCalibration n).F (y^2) + max L 0 * y^(n+1)

private theorem arcMass_strict (n : ℕ) (L : ℝ) :
    StrictMonoOn (arcMass n L) (Ici 0) := by
  intro a ha b hb hab
  have h := (residualCalibration n).strict (sq_nonneg a) (sq_nonneg b)
    (pow_lt_pow_left₀ hab ha (by norm_num))
  exact add_lt_add_of_lt_of_le h
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab.le _) (le_max_right _ _))

private theorem arcMass_continuous (n : ℕ) (L : ℝ) : Continuous (arcMass n L) := by
  unfold arcMass
  exact ((residualCalibration n).continuous.comp (continuous_id.pow 2)).add
    (continuous_const.mul (continuous_id.pow _))

/-- For every weight the real center exists uniquely. -/
theorem exists_unique_arcMass (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (L : ℝ) :
    ∃! y : ℝ, 0 < y ∧ arcMass n L y = 1 - α := by
  obtain ⟨X,⟨hX,hX'⟩,_⟩ := Calibration.exists_unique_marginal (residualCalibration n) hα
  have h₀ : arcMass n L 0 < 1 - α := by
    simpa [arcMass, (residualCalibration n).zero le_rfl] using sub_pos.mpr hα.2
  have h₁ : 1-α ≤ arcMass n L (Real.sqrt X) := by
    unfold arcMass
    rw [Real.sq_sqrt hX.le,hX']
    exact le_add_of_nonneg_right (by positivity)
  obtain ⟨y,hy,he⟩ := intermediate_value_Ioc (Real.sqrt_nonneg X)
    (arcMass_continuous n L).continuousOn ⟨h₀,h₁⟩
  exact ⟨y,⟨hy.1,he⟩,fun x hx =>
    (arcMass_strict n L).injOn hx.1.le hy.1.le (hx.2.trans he.symm)⟩

/-- The positive semiaxis y = √x of the moving center. -/
def arcCenter (n : ℕ) (α L : ℝ) : ℝ := by
  classical
  exact if h : α ∈ Ioo (0:ℝ) 1 then (exists_unique_arcMass n h L).exists.choose else 0

theorem arcCenter_mass (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (L : ℝ) :
    0 < arcCenter n α L ∧ arcMass n L (arcCenter n α L) = 1 - α := by
  unfold arcCenter
  rw [dite_eq_left hα]
  exact (exists_unique_arcMass n hα L).exists.choose_spec

private theorem mass_eq (n : ℕ) {L y : ℝ} (hL : 0 ≤ L) (hy : 0 < y) :
    ↑(arcMass n L y) = radialCDF n ↑y + (L:ℂ)*(y:ℂ)^(n+1) := by
  rw [radialCDF_real n hy,arcMass,max_eq_left hL, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_pow]
  rfl

/-- The centering equation in the complex notation used for continuation. -/
theorem arcCenter_spec (n : ℕ) {α Y L : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (hY : 0 < Y) (he : (chiSqLaw (n+1)).real (Iic (Y^2)) = 1-α) (hL : 0 ≤ L) :
    arcCenter n α L ∈ Ioc 0 Y ∧
      radialCDF n ↑(arcCenter n α L) + (L:ℂ) * (arcCenter n α L : ℂ)^(n+1) = ↑(1-α) := by
  obtain ⟨hy,hy'⟩ := arcCenter_mass n hα L
  refine ⟨⟨hy,?_⟩, by rw [← mass_eq n hL hy,hy']⟩
  apply ((arcMass_strict n L).le_iff_le hy.le hY.le).mp
  rw [hy',← he]
  exact le_add_of_nonneg_right (mul_nonneg (le_max_right _ _) (pow_nonneg hY.le _))

theorem arcCenter_unique (n : ℕ) {α L y : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (hL : 0 ≤ L) (hy : 0 < y)
    (he : radialCDF n ↑y + (L:ℂ) * (y:ℂ)^(n+1) = ↑(1-α)) :
    y = arcCenter n α L := by
  rw [← mass_eq n hL hy] at he
  exact (exists_unique_arcMass n hα L).unique
    ⟨hy, Complex.ofReal_injective he⟩ (arcCenter_mass n hα L)

theorem arcCenter_weight_le (n : ℕ) {α L : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (hL : 0 ≤ L) :
    (arcCenter n α L)^(n+1) * L ≤ 1-α := by
  have h := (arcCenter_mass n hα L).2
  rw [arcMass,max_eq_left hL] at h
  rw [mul_comm,← h]
  exact le_add_of_nonneg_left measureReal_nonneg

/-- Uniform control of the weighted center. -/
theorem arcCenter_bound (n : ℕ) {α Y L : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (hY : 0 < Y) (he : (chiSqLaw (n+1)).real (Iic (Y^2)) = 1-α) (hL : 0 ≤ L) :
    (arcCenter n α L)^(n+1) * L ≤ 1 := by
  obtain ⟨hy,h⟩ := arcCenter_spec n hα hY he hL
  rw [radialCDF_real n hy.1,← Complex.ofReal_pow,← Complex.ofReal_mul,← Complex.ofReal_add] at h
  rw [mul_comm]
  exact (le_add_of_nonneg_left measureReal_nonneg).trans
    ((Complex.ofReal_injective h).le.trans (sub_le_self _ hα.1.le))

/-- The factor multiplying the error in `eq:continuation-sectors` stays
bounded as L varies from zero to infinity. -/
theorem arcCenter_uniform_bound (n : ℕ) {α Y L : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (hY : 0 < Y) (he : (chiSqLaw (n+1)).real (Iic (Y^2)) = 1-α) (hL : 0 ≤ L) :
    (arcCenter n α L)^(n+1) * (1+L) ≤ Y^(n+1)+1 := by
  obtain ⟨hy,hy'⟩ := (arcCenter_spec n hα hY he hL).1
  rw [mul_add,mul_one]
  exact add_le_add (pow_le_pow_left₀ hy.le hy' _) (arcCenter_bound n hα hY he hL)

/-- Clamping L at zero extends the center continuously to every real L. -/
theorem arcCenter_continuous_global (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) :
    Continuous (arcCenter n α) := by
  apply continuous_iff_continuousAt.mpr
  intro L
  have hm (y : ℝ) : Continuous (fun s => arcMass n s y) := by
    unfold arcMass
    fun_prop
  obtain ⟨hy,he⟩ := arcCenter_mass n hα L
  apply tendsto_order.mpr
  constructor
  · intro a ha
    rcases lt_or_ge a 0 with ha'|ha'
    · exact Eventually.of_forall fun s => ha'.trans (arcCenter_mass n hα s).1
    have h := (arcMass_strict n L ha' hy.le ha).trans_eq he
    filter_upwards [((hm a).tendsto L).eventually_lt_const h] with s hs
    obtain ⟨hx,hx'⟩ := arcCenter_mass n hα s
    exact ((arcMass_strict n s).lt_iff_lt ha' hx.le).mp (hs.trans_eq hx'.symm)
  · intro b hb
    have hb' := (hy.trans hb).le
    have h := he.symm.trans_lt (arcMass_strict n L hy.le hb' hb)
    filter_upwards [((hm b).tendsto L).eventually_const_lt h] with s hs
    obtain ⟨hx,hx'⟩ := arcCenter_mass n hα s
    exact ((arcMass_strict n s).lt_iff_lt hx.le hb').mp (hx'.trans_lt hs)

theorem arcCenter_continuous (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) :
    ContinuousOn (arcCenter n α) (Ici 0) :=
  (arcCenter_continuous_global n hα).continuousOn

end CLRT
