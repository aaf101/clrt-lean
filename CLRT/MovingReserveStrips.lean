module

public import CLRT.MovingReserveMass
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Matched strips for the moving invariant comparison in `sec:angular`. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace CLRT.MovingReserve
open Swap
open Reserve (Y ydLaw)

variable {n k : ℕ} {a r y d b t H η z D Q v : ℝ}

variable {α ε L q δ c C B : ℝ}

/-- Remove decisions immediately above the original cutoff at small residuals.
The width uses the mass of the opposite residual interval. -/
def removed (n : ℕ) (α ε D t : ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 ∈ band (D*t) 0 ∧ p.1 ∈ rightStrip (Y n α t p.2) (ε*bandMass n (D*t) (3/4)/t^2)}

/-- Add decisions immediately below the original cutoff at large residuals. -/
def added (n : ℕ) (α ε D t : ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 ∈ band (D*t) (3/4) ∧ p.1 ∈ leftStrip (Y n α t p.2) (ε*bandMass n (D*t) 0/t^2)}

def change (n : ℕ) (α ε D L t : ℝ) (p : ℝ × ℝ) : ℝ :=
  if L ≤ t then (added n α ε D t).indicator 1 p - (removed n α ε D t).indicator 1 p else 0

theorem added_measurable (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ε D : ℝ) :
    MeasurableSet {u : ℝ × ℝ × ℝ | u.2 ∈ added n α ε D u.1} := by
  have hm := knownCritical_measurable n hα
  have hf : Measurable Switch.F := (chiCalibration 0).continuous.measurable
  have hbm := bandMass_measurable n 0
  simp only [added,band,Set.mem_Icc,leftStrip,Set.mem_ofPred_eq,Set.mem_preimage,Set.mem_Ioc,Y,Rates.boundary]
  rw [Set.ofPred_and, Set.ofPred_and, Set.ofPred_and]
  exact MeasurableSet.inter ((measurableSet_le (by fun_prop) (by fun_prop)).inter
    (measurableSet_le (by fun_prop) (by fun_prop))) ((measurableSet_lt (by fun_prop) (by fun_prop)).inter
    (measurableSet_le (by fun_prop) (by fun_prop)))

theorem removed_measurable (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ε D : ℝ) :
    MeasurableSet {u : ℝ × ℝ × ℝ | u.2 ∈ removed n α ε D u.1} := by
  have hm := knownCritical_measurable n hα
  have hf : Measurable Switch.F := (chiCalibration 0).continuous.measurable
  have hbm := bandMass_measurable n (3/4)
  simp only [removed,band,Set.mem_Icc,rightStrip,Set.mem_ofPred_eq,Set.mem_preimage,Set.mem_Ioc,Y,Rates.boundary]
  rw [Set.ofPred_and, Set.ofPred_and, Set.ofPred_and]
  exact MeasurableSet.inter ((measurableSet_le (by fun_prop) (by fun_prop)).inter
    (measurableSet_le (by fun_prop) (by fun_prop))) ((measurableSet_lt (by fun_prop) (by fun_prop)).inter
    (measurableSet_le (by fun_prop) (by fun_prop)))


theorem measurable_added (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ε D t : ℝ) :
    MeasurableSet (added n α ε D t) :=
  (measurable_const (a:=t) |>.prodMk measurable_id) (added_measurable n hα ε D)

theorem measurable_removed (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ε D t : ℝ) :
    MeasurableSet (removed n α ε D t) :=
  (measurable_const (a:=t) |>.prodMk measurable_id) (removed_measurable n hα ε D)

theorem change_measurable (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ε D L : ℝ) :
    Measurable (Function.uncurry (change n α ε D L)) :=
  Measurable.ite (measurableSet_le measurable_const measurable_fst)
    ((measurable_one.indicator (added_measurable n hα ε D)).sub
      (measurable_one.indicator (removed_measurable n hα ε D))) measurable_const

theorem added_le {p : ℝ × ℝ} (h : p ∈ added n α ε D t) (hc : 0 ≤ Y n α t p.2) :
    p.1 ≤ Y n α t p.2 := by
  by_contra! hp
  exact ((chiCalibration 0).strict hc (hc.trans hp.le) hp).not_ge h.2.2

theorem removed_gt {p : ℝ × ℝ} (h : p ∈ removed n α ε D t) : Y n α t p.2 < p.1 :=
  lt_of_not_ge (fun h' => h.2.1.not_ge (measureReal_mono (Iic_subset_Iic.mpr h')))

theorem added_d {p : ℝ × ℝ} (h : p ∈ added n α ε D t) : p.2 ∈ Icc (D*t) (D*t+1) := by
  constructor <;> linarith [h.1.1,h.1.2]

theorem removed_d {p : ℝ × ℝ} (h : p ∈ removed n α ε D t) : p.2 ∈ Icc (D*t) (D*t+1) := by
  constructor <;> linarith [h.1.1,h.1.2]


private theorem measure_strips (n : ℕ) (E : Set ℝ) (hE : MeasurableSet E)
    (S : ℝ → Set ℝ) (hS : MeasurableSet {p : ℝ × ℝ | p.2 ∈ E ∧ p.1 ∈ S p.2})
    (h : ∀ d ∈ E, (chiSqLaw 1).real (S d) = δ) :
    (ydLaw n).real {p : ℝ × ℝ | p.2 ∈ E ∧ p.1 ∈ S p.2} =
      (chiSqLaw (n+1)).real E * δ := by
  let P := {p : ℝ × ℝ | p.2 ∈ E ∧ p.1 ∈ S p.2}
  have hi : Integrable (P.indicator (fun _ => (1:ℝ))) (ydLaw n) :=
    (integrable_const _).indicator hS
  have hi' : (ydLaw n).real P = ∫ p, P.indicator (fun _ => (1:ℝ)) p ∂ydLaw n := by
    rw [integral_indicator hS,setIntegral_const,smul_eq_mul,mul_one]
  rw [hi',ydLaw,integral_prod_symm _ hi,← smul_eq_mul,← setIntegral_const,
    ← integral_indicator hE]
  apply integral_congr_ae
  refine ae_of_all _ fun d => ?_
  by_cases hd : d ∈ E
  · have hsd : MeasurableSet (S d) := by
      have hm := (measurable_id.prodMk (measurable_const (a:=d))) hS
      simpa [Set.preimage,hd] using hm
    rw [Set.indicator_of_mem hd,← h d hd]
    simp only [P, Set.indicator,Set.mem_ofPred_eq,hd,true_and]
    refine Eq.trans ?_ (integral_indicator_one hsd)
    apply integral_congr_ae
    refine ae_of_all _ fun y => ?_
    simp [Set.indicator,hd]
    split_ifs <;> simp_all
  · simp [P,Set.indicator,hd]


def mass (n : ℕ) (ε R : ℝ) := ε*bandMass n R 0*bandMass n R (3/4)

theorem mass_pos (n : ℕ) (hε : 0 < ε) {R : ℝ} (hR : 1 ≤ R) : 0 < mass n ε R :=
  mul_pos (mul_pos hε (bandMass_mem n hR le_rfl).1) (bandMass_mem n hR (by norm_num)).1

theorem mass_bound (n : ℕ) (hε : 0 < ε) :
    ∃ k : ℝ, 0<k ∧ ∀ R ≥ (1:ℝ), k * Real.exp (-2*R) ≤ mass n ε R := by
  obtain ⟨k,hk,hm⟩ := bandMass_bound n
  refine ⟨ε*k*k,by positivity,fun R hR => ?_⟩
  have h₁ := hm R hR 0 (by norm_num)
  have h₂ := hm R hR (3/4) (by norm_num)
  rw [show -2*R = -R + -R by ring, Real.exp_add]
  exact (le_of_eq (by ring)).trans (mul_le_mul (mul_le_mul_of_nonneg_left h₁ hε.le)
    h₂ (by positivity) (mul_nonneg hε.le (bandMass_mem n hR le_rfl).1.le))

/-- Common geometry of the two probability strips at fixed t. -/
def Matched (n : ℕ) (α ε D c C B t : ℝ) :=
  ∀ d ∈ Icc (D*t) (D*t+1), ∀ m ∈ Ioc (0:ℝ) 1,
    Strips c C B (Y n α t d) (ε*m/t^2)

theorem Matched.masses (h : Matched n α ε D c C B t) (hα : α ∈ Ioo (0:ℝ) 1) (hR : 1 ≤ D*t) :
    (ydLaw n).real (added n α ε D t) = mass n ε (D*t)/t^2 ∧
    (ydLaw n).real (removed n α ε D t) = mass n ε (D*t)/t^2 := by
  constructor
  · refine (measure_strips n (band (D*t) (3/4)) measurableSet_Icc
      (fun d => leftStrip (Y n α t d) (ε*bandMass n (D*t) 0/t^2)) (measurable_added n hα ε D t)
      (δ:=ε*bandMass n (D*t) 0/t^2) (fun d hd => (h d (by constructor <;> linarith [hd.1,hd.2]) _ (bandMass_mem n hR le_rfl)).left_mass)).trans ?_
    unfold mass bandMass;ring
  · refine (measure_strips n (band (D*t) 0) measurableSet_Icc
      (fun d => rightStrip (Y n α t d) (ε*bandMass n (D*t) (3/4)/t^2)) (measurable_removed n hα ε D t)
      (δ:=ε*bandMass n (D*t) (3/4)/t^2) (fun d hd => (h d (by constructor <;> linarith [hd.1,hd.2]) _ (bandMass_mem n hR (by norm_num))).right_mass)).trans ?_
    unfold mass bandMass;ring

end CLRT.MovingReserve

