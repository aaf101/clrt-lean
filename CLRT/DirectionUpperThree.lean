module

public import CLRT.DirectionUpperPairedStrip
public import CLRT.DirectionUpperDisk
public import CLRT.FisherWeighted
public import CLRT.OracleGain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Power gains in dimension three in `thm:rates` (ii). -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
namespace CLRT.DirectionUpper
open Rates Upper FirstOrder

variable {k : ℕ} {v w : Fin k → ℝ}

private theorem three_scale {R : ℝ} (hr : 4 ≤ R) (hl : 1 ≤ Real.log R)
    (hL : 1 ≤ Real.log (Real.log R)) (B : ℝ) :
    let l := Real.log (Real.log R)
    let H := Real.sqrt l/R
    let D := 4 * R * Real.sqrt l
    0 < H ∧ H ≤ 1/2 ∧ 1 ≤ R*H ∧ 1 ≤ D*H ∧ R ≤ D ∧
      B * Real.exp (3*(R*H)^2) / R^2 = B/(R^2*Real.log R) * Real.exp (D*H) := by
  intro l H D
  have hR : 0 < R := by linarith
  have hlog := zero_lt_one.trans_le hl
  have hp : 0 < l := zero_lt_one.trans_le hL
  have hs : 1 ≤ Real.sqrt l := Real.one_le_sqrt.mpr hL
  have hd : D * H = 4*l := by
    unfold D H
    rw [mul_div_assoc',mul_assoc (4*R),← sq,Real.sq_sqrt hp.le]
    field_simp
  have he : R*H = Real.sqrt l := mul_div_cancel₀ _ hR.ne'
  rw [he,hd,Real.sq_sqrt hp.le]
  refine ⟨by unfold H; positivity,?_,hs,by unfold l; linarith,?_,?_⟩
  · rw [show H = Real.sqrt l/R from rfl,div_le_iff₀ hR,Real.sqrt_le_iff]
    unfold l
    exact ⟨by positivity,by nlinarith [Real.log_le_sub_one_of_pos hR,
      Real.log_le_sub_one_of_pos hlog]⟩
  · unfold D
    nlinarith
  · rw [show 4*l = l + 3*l by ring, Real.exp_add,show Real.exp l = Real.log R from
      Real.exp_log hlog]
    field_simp


private theorem three_far {A c a b R : ℝ} (hA : 0 < A) (hc : 0 < c)
    (hr : 4 ≤ R) (hl : 1 ≤ Real.log R) (hL : 1 ≤ Real.log (Real.log R))
    (he : a^2+b^2 = R^2) (ha : b^2 ≤ a^2) :
    A * Real.exp (-c*a^2) / R^2 ≤
      (2*A/c) * Real.log (Real.log R) / (R^2 * Real.log R) := by
  have hR : 0 < R := by linarith
  have hlog := zero_lt_one.trans_le hl
  have hl' : Real.log R ≤ 2*a^2 := by nlinarith [Real.log_le_sub_one_of_pos hR]
  have hd : c * Real.log R ≤ 2* Real.exp (c*a^2) := by
    linarith only [mul_le_mul_of_nonneg_left hl' hc.le, Real.add_one_le_exp (c*a^2)]
  rw [neg_mul,Real.exp_neg]
  field_simp
  linarith only [hd,mul_le_mul_of_nonneg_right hL (Real.exp_pos (c*a^2)).le]


private theorem three_near {B A K R : ℝ} (hB : 0 < B) (hr : 4 ≤ R)
    (hl : 1 ≤ Real.log R) (hL : 1 ≤ Real.log (Real.log R)) :
    let l := Real.log (Real.log R)
    let D := 4*R*Real.sqrt l
    2 * (B/(R^2 * Real.log R) + A*D^2*(K/(R^4 * Real.log R))) ≤
      (2*B+32*A*K) * l / (R^2 * Real.log R) := by
  intro l D
  have hR : 0 < R := by linarith
  have hlog := zero_lt_one.trans_le hl
  have hp : 0 < l := zero_lt_one.trans_le hL
  unfold D
  rw [mul_pow (4*R),Real.sq_sqrt hp.le]
  field_simp
  unfold l
  linarith only [mul_le_mul_of_nonneg_left hL hB.le]


/-- `thm:rates` (ii), k=3. At every significance level the pointwise
gain is at most of order log log R / (R² log R), uniformly over
all tests improving weakly on the CLRT and all directions. -/
theorem three {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ R : ℝ in atTop, ∀ C : Coordinates,
      G C 1 hα R ≤ M * Real.log (Real.log R) / (R^2 * Real.log R) := by
  obtain ⟨A,hA,ht⟩ := transfer 2
  obtain ⟨K,hK,hb⟩ := (Fisher.weighted_bound 1 hα).disk
  obtain ⟨B,hB,hp⟩ := pair_strip 1 hα
  obtain ⟨J,c,hJ,hc,ho⟩ := Oracle.corollary_four_pointwise 1 hα
  have hℓ := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hd : Tendsto (fun R => 4 * R * Real.sqrt (Real.log (Real.log R))) atTop atTop :=
    (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<4)).atTop_mul_atTop₀
      (Real.tendsto_sqrt_atTop.comp hℓ)
  refine ⟨max (2*B+32*A*K) (2*J/c),by positivity,?_⟩
  filter_upwards [hd.eventually ht,eventually_ge_atTop (4:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    hℓ.eventually (eventually_ge_atTop (1:ℝ))] with R ht' hr hl hL
  change 1 ≤ Real.log (Real.log R) at hL
  intro C
  have hR : 0 < R := by linarith
  have hlog := zero_lt_one.trans_le hl
  have hℓ' := zero_lt_one.trans_le hL
  have hr' : 1 ≤ R := by linarith
  refine csSup_le (values_nonempty 1 _ _ _ _ (feasible_self C 1 hα)) ?_
  rintro _ ⟨ψ,hψ,a,b,hab,u,hu,rfl⟩
  rcases le_total (a^2) (b^2) with ha|ha
  · refine le_trans ?_ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_left _ _) hℓ'.le) (by positivity))
    refine le_trans ?_ (three_near (A := A) (K := K) hB hr hl hL)
    obtain ⟨hH,hh,hs,hD,hD',he⟩ := three_scale hr hl hL B
    let φ := (clrtLevel 1 hα).1
    have hi := gain_int ψ φ a b
    have hj := gain_int ψ φ (-a) b
    have hm : Integrable (pairGain ψ φ a b) (directions 3) := (hi.add hj).div_const _
    have hn (v) (hv : colSq v = 1) : pairGain ψ φ a b v ∈ Icc (0:ℝ) 1 := by
      unfold pairGain φ
      exact ⟨by linarith only [feasible_nonneg hψ a b v hv,feasible_nonneg hψ (-a) b v hv],
        by linarith only [(gain_mem (columnsLaw (a • v) (b • v)) ψ φ).2,
          (gain_mem (columnsLaw ((-a) • v) (b • v)) ψ φ).2]⟩
    have hcircle := hp C ψ hψ R a b _ (by linarith) hab ha hh hs
    rw [he] at hcircle
    refine le_trans (b := 2 * pairGain ψ φ a b u) ?_ (mul_le_mul_of_nonneg_left
      (ht' _ _ (K/(R^4 * Real.log R)) hH hD (by positivity) (by positivity) _ hm hn
        hcircle ?_ u hu) (by norm_num))
    · unfold pairGain φ
      linarith only [feasible_nonneg hψ (-a) b u hu]
    · intro v hv
      have hi' := hb R hr' hl C ψ hψ a b hab ha _ hD' v hv
      have hj' := hb R hr' hl C ψ hψ (-a) b (by rwa [neg_sq]) (by rwa [neg_sq]) _ hD' v hv
      unfold pairGain φ
      rw [integral_div,integral_add hi.integrableOn hj.integrableOn]
      linarith only [hi',hj']
  · obtain ⟨_,hg,hg'⟩ := ho C ψ hψ a b R u hu hr' hab.symm
    exact (hg.trans hg').trans ((three_far hJ hc hr hl hL hab ha).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_max_right _ _) hℓ'.le) (by positivity)))

end CLRT.DirectionUpper
