module

public import CLRT.FavorMixPurify
public import CLRT.DirectionUpperTwo
public import CLRT.DirectionUpperThree
public import CLRT.RateUpper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Both bounds for the unrestricted gains in `thm:rates` (ii). -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
namespace CLRT.Favor
open Real FirstOrder Rates

variable {n : ℕ} {α K : ℝ} {hα : α ∈ Ioo (0:ℝ) 1} {ρ : Test (Columns (n+2))}

/-- `thm:rates`. The witness belongs to the unrestricted comparison
class for every structural coordinate frame. -/
theorem DirectionalWitness.feasible (h : DirectionalWitness n hα ρ) (C : Coordinates) :
    Rates.feasible C n hα ρ := by
  apply (feasible_iff C n hα _).mpr
  constructor
  · rintro ⟨β,v⟩ (rfl : β = C.β₀)
    simpa [power,structuralLaw] using (condSimilar_null h.similar (C.r₂ • v)).le
  intro β v hβ
  by_cases hp : v = 0
  · subst v
    simp only [power,structuralLaw,smul_zero]
    exact le_of_eq ((condSimilar_null (known_clrt_condSimilar n hα) 0).trans
      (condSimilar_null h.similar 0).symm)
  have hr : strength v ≠ 0 := mt (strength_zero_iff _).mp hp
  have he (d : ℝ) : (strength v * d) • direction v = d • v := by
    change (strength v * d) • ((strength v)⁻¹ • v) = d • v
    rw [smul_smul,mul_comm (strength v) d,mul_assoc,mul_inv_cancel₀ hr,mul_one]
  have hg := h.strict _ (C.b β (strength v)) ((C.identified_iff β (strength v)).mpr
    ⟨hr,hβ⟩) _ (direction_unit hp)
  simpa only [gain,power,structuralLaw,Coordinates.a,Coordinates.b,mul_assoc,he] using
    (sub_pos.mp hg).le


private theorem compare_axis (n : ℕ) {x y : ℝ} (hx : 2 ≤ x) (hy : x ≤ y) :
    axisRate n y ∈ Icc (0:ℝ) (axisRate n x) := by
  have hp : 0 < x := by linarith
  have hu : 0 < log x := log_pos (by linarith)
  have hl := log_le_log hp hy
  have hi := hu.trans_le hl
  have hj := hp.trans_le hy
  unfold axisRate
  split_ifs
  · exact ⟨by positivity,one_div_le_one_div_of_le hp hy⟩
  · exact ⟨by positivity,one_div_le_one_div_of_le hu hl⟩
  · exact ⟨zero_le_one,le_rfl⟩


/-- `thm:rates` (ii). Fix any nonzero shift. On sufficiently large
spheres both choices of the second mean give the lower rate. -/
theorem DirectionalWitness.shell (h : DirectionalWitness n hα ρ) {a : ℝ} (ha : a ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ R : ℝ in atTop, ∀ b : ℝ, a^2+b^2 = R^2 →
      ∀ C : Coordinates,
        let g := gain (columnsLaw (a • axis n) (b • axis n)) ρ (clrtLevel n hα).1
        c * axisRate n R / R^2 ≤ g ∧ g ≤ G C n hα R := by
  obtain ⟨c,hc,hc'⟩ := h.preferred a ha
  obtain ⟨L,hL⟩ := eventually_atTop.mp ((eventually_comap.mp hc').and
    (eventually_ge_atTop (2:ℝ)))
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_ge_atTop (|a| + |L|)] with R hr
  intro b he C g
  have h₁ : |L| ≤ |b| := by
    have hu := pow_le_pow_left₀ (by positivity) hr 2
    nlinarith only [he,hu,abs_nonneg b,abs_nonneg L,
      mul_nonneg (abs_nonneg a) (abs_nonneg L),sq_abs a,sq_abs b,sq_abs L]
  obtain ⟨hg,hb⟩ := hL _ ((le_abs_self L).trans h₁)
  have h₂ : |b| ≤ R := by nlinarith [sq_abs b,sq_nonneg a,abs_nonneg a,abs_nonneg L]
  have hp : 0 < b^2 := by nlinarith [sq_abs b]
  obtain ⟨hx,hy⟩ := compare_axis n hb h₂
  refine ⟨le_trans ?_ (hg b rfl),le_G (h.feasible C) he (Outer.axis_unit n)⟩
  exact div_le_div₀ (mul_nonneg hc.le (hx.trans hy)) (mul_le_mul_of_nonneg_left hy hc.le)
    hp (by nlinarith [sq_nonneg a])


/-- Lower column of the unrestricted rate comparison in `thm:rates`
(ii). The ambient dimension is n+2. -/
def lowerRate : ℕ → ℝ → ℝ
  | 0, R => 1/R^3
  | 1, R => 1/(R^2 * log R)
  | _+2, R => 1/R^2

/-- Upper column of the unrestricted rate comparison in `thm:rates`
(ii). -/
def upperRate : ℕ → ℝ → ℝ
  | 0, R => √(log R)/R^3
  | 1, R => log (log R)/(R^2 * log R)
  | _+2, R => 1/R^2

private theorem lowerRate_eq (n : ℕ) (R c : ℝ) :
    c * lowerRate n R = c * axisRate n R / R^2 := by
  rcases n with _|_|n <;> simp [axisRate,lowerRate] <;> ring


theorem upper_rate (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ R : ℝ in atTop, ∀ C : Coordinates,
      G C n hα R ≤ M * upperRate n R := by
  rcases n with _|_|n
  · obtain ⟨M,hM,h⟩ := DirectionUpper.two hα
    refine ⟨M,hM,?_⟩
    filter_upwards [h] with R hr C
    simpa only [upperRate,← mul_div_assoc] using hr C
  · obtain ⟨M,hM,h⟩ := DirectionUpper.three hα
    refine ⟨M,hM,?_⟩
    filter_upwards [h] with R hr C
    simpa only [upperRate,← mul_div_assoc] using hr C
  · obtain ⟨M,hM,h⟩ := Rates.G_upper (n+2) hα
    refine ⟨M,hM,?_⟩
    filter_upwards [eventually_ge_atTop (1:ℝ)] with R hr C
    simpa only [upperRate,← mul_div_assoc,mul_one] using h C R hr


/-- `thm:rates` (ii). The upper constant is independent of the
preferred shift. The lower constant can depend on that fixed shift. -/
theorem DirectionalWitness.bounds (h : DirectionalWitness n hα ρ) :
    ∃ M : ℝ, 0 < M ∧ ∀ a : ℝ, a ≠ 0 → ∃ c : ℝ, 0 < c ∧
      ∀ᶠ R : ℝ in atTop, ∀ C : Coordinates,
        let b := Real.sqrt (R^2-a^2)
        let g := gain (columnsLaw (a • axis n) (b • axis n)) ρ (clrtLevel n hα).1
        c * lowerRate n R ≤ g ∧ g ≤ G C n hα R ∧ G C n hα R ≤ M * upperRate n R := by
  obtain ⟨M,hM,hu⟩ := upper_rate n hα
  refine ⟨M,hM,?_⟩
  intro a ha
  obtain ⟨c,hc,hl⟩ := h.shell ha
  refine ⟨c,hc,?_⟩
  filter_upwards [hl,hu,eventually_ge_atTop |a|] with R hr hg hR
  intro C b g
  have he : a^2+b^2 = R^2 := by
    have hx := pow_le_pow_left₀ (abs_nonneg a) hR 2
    rw [sq_abs] at hx
    unfold b
    rw [Real.sq_sqrt (sub_nonneg.mpr hx)]
    ring
  rw [lowerRate_eq]
  exact ⟨(hr b he C).1,(hr b he C).2,hg C⟩

end CLRT.Favor
