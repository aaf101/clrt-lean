module

public import CLRT.DirectionUpperComplex
public import CLRT.Fisher
public import CLRT.HighRateUpper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The upper bound for unrestricted power gains in dimension two
in `thm:rates` (ii). -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
namespace CLRT.DirectionUpper
open Rates FirstOrder

variable {α : ℝ} {hα : α ∈ Ioo (0:ℝ) 1} {n : ℕ}

/-- The full directional average of a feasible rule is the gain of
a feasible invariant rule, including when the original rule treats
opposite signs differently. -/
theorem integrated_gain (C : Coordinates) (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    {ψ : Test (Columns (n+2))} (hψ : feasible C n hα ψ) {a b R : ℝ}
    (he : a^2+b^2 = R^2) :
    (∫ u, gain (columnsLaw (a • u) (b • u)) ψ (clrtLevel n hα).1 ∂directions (n+2)) ≤
      I C n hα R := by
  obtain ⟨u,hu⟩ := (directions_unit (0 : Fin (n+2))).exists
  obtain ⟨ha,hin,_⟩ := symmetrize hψ
  have h := RotationAverage.average_gain ψ (knownRule n hα) a b u hu
  simp_rw [integral_sub ((RotationAverage.average ψ).integrable _)
    ((asTest (knownRule n hα) (n+2)).integrable _),integral_sub (ψ.integrable _)
      ((asTest (knownRule n hα) (n+2)).integrable _)] at h
  exact h.symm.trans_le (le_I ha hin he hu)

private theorem two_scale {R : ℝ} (hr : 4 ≤ R) (hl : 1 ≤ Real.log R) :
    let H := Real.sqrt (Real.log R)/R
    let D := 5 * R * Real.sqrt (Real.log R)
    0 < H ∧ H ≤ 1/2 ∧ 1 ≤ D*H ∧
      Real.exp (2*(R*H)^2) ≤ 1/R^3 * Real.exp (D*H) := by
  have hR : 0 < R := by linarith
  have hp := zero_lt_one.trans_le hl
  have hd : 5 * R * Real.sqrt (Real.log R) * (Real.sqrt (Real.log R)/R) =
      5 * Real.log R := by
    rw [mul_div_assoc',mul_assoc (5*R),← sq,Real.sq_sqrt hp.le]
    field_simp
  dsimp only
  rw [hd,mul_div_cancel₀ _ hR.ne',Real.sq_sqrt hp.le]
  refine ⟨by positivity,?_,by linarith,?_⟩
  · rw [div_le_iff₀ hR,Real.sqrt_le_iff]
    exact ⟨by positivity,by nlinarith [Real.log_le_sub_one_of_pos hR]⟩
  · rw [show 5 * Real.log R = 3 * Real.log R + 2 * Real.log R by ring,Real.exp_add,
      ← mul_assoc,show Real.exp (3*Real.log R) = R^3 by rw [show (3:ℝ) = ↑(3:ℕ) by norm_num,
        Real.exp_natCast_mul,Real.exp_log hR],one_div,inv_mul_cancel₀ (by positivity),one_mul]

/-- `thm:rates` (ii), k=2. The upper bound is uniform over the full
comparison class, and the same constant works in all structural
coordinates. The argument holds for every significance level. -/
theorem two (hα : α ∈ Ioo (0:ℝ) 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ R : ℝ in atTop, ∀ C : Coordinates,
      G C 0 hα R ≤ M * Real.sqrt (Real.log R) / R^3 := by
  obtain ⟨K,hK,hb⟩ := (Fisher.invariant_bound 0 hα).I_upper
  obtain ⟨A,hA,ht⟩ := transfer 1
  have hd : Tendsto (fun R => 5 * R * Real.sqrt (Real.log R)) atTop atTop :=
    (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<5)).atTop_mul_atTop₀
      (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)
  refine ⟨1 + 5*A*K,by positivity,?_⟩
  filter_upwards [hd.eventually ht,eventually_ge_atTop (4:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))] with R ht' hr hl
  intro C
  have hR : 0 < R := by linarith
  obtain ⟨hH,hh,hs,he⟩ := two_scale hr hl
  refine csSup_le (values_nonempty 0 _ _ _ _ (feasible_self C 0 hα)) ?_
  rintro _ ⟨ψ,hψ,a,b,hab,u,hu,rfl⟩
  let φ := (clrtLevel 0 hα).1
  have hi := gain_int ψ φ a b
  have hn (v) (hv : colSq v = 1) :
      gain (columnsLaw (a • v) (b • v)) ψ φ ∈ Icc (0:ℝ) 1 :=
    ⟨feasible_nonneg hψ _ _ _ hv,(gain_mem _ _ _).2⟩
  refine (ht' _ (1/R^3) (K/R^4) hH hs (by positivity) (by positivity) _ hi hn ?_ ?_ u hu).trans ?_
  · intro v w hv hw ho
    obtain ⟨f,hf,he',hu'⟩ := circle_bound ψ φ hab hh v w hv hw ho
    exact ⟨f,hf,he',fun _ hx => (hu' _ hx).trans he⟩
  · intro v _
    exact (setIntegral_le_integral hi ((directions_unit 0).mono (fun x hx => (hn x hx).1))).trans
      ((integrated_gain C 0 hα hψ hab).trans (hb C R (by linarith)))
  · rw [pow_one]
    field_simp
    linarith [Real.one_le_sqrt.mpr hl]

end CLRT.DirectionUpper
