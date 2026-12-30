module

public import CLRT.ReserveDefs
public import CLRT.SwapRule
public import CLRT.ReserveSegment
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Matched strips for the invariant comparison in `sec:invariant`. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace CLRT.Reserve
open Swap

variable {n k : ℕ} {a r y d b t H η z : ℝ}

variable {α ε L q δ c C B : ℝ}

def lo := Icc (1:ℝ) (5/4)
def hi := Icc (7/4:ℝ) 2

def mlo (n : ℕ) := (chiSqLaw (n+1)).real lo
def mhi (n : ℕ) := (chiSqLaw (n+1)).real hi

theorem mlo_mem (n : ℕ) : mlo n ∈ Ioc (0:ℝ) 1 := by
  constructor
  · apply ENNReal.toReal_pos _ (measure_ne_top _ _)
    exact ((chiSqLaw_interval n zero_le_one (by norm_num : (1:ℝ)<5/4)).trans_le
      (measure_mono Ioo_subset_Icc_self)).ne'
  · simp [mlo]

theorem mhi_mem (n : ℕ) : mhi n ∈ Ioc (0:ℝ) 1 := by
  constructor
  · apply ENNReal.toReal_pos _ (measure_ne_top _ _)
    exact ((chiSqLaw_interval n (by norm_num) (by norm_num : (7/4:ℝ)<2)).trans_le
      (measure_mono Ioo_subset_Icc_self)).ne'
  · simp [mhi]

def Y (n : ℕ) (α t d : ℝ) := Rates.boundary (knownCritical n α) (t^2) d

/-- Remove decisions immediately above the original cutoff at small residuals.
The width uses the mass of the opposite residual interval. -/
def removed (n : ℕ) (α ε t : ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 ∈ lo ∧ p.1 ∈ rightStrip (Y n α t p.2) (ε*mhi n/t^2)}

/-- Add decisions immediately below the original cutoff at large residuals. -/
def added (n : ℕ) (α ε t : ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 ∈ hi ∧ p.1 ∈ leftStrip (Y n α t p.2) (ε*mlo n/t^2)}

def change (n : ℕ) (α ε L t : ℝ) (p : ℝ × ℝ) : ℝ :=
  if L ≤ t then (added n α ε t).indicator 1 p - (removed n α ε t).indicator 1 p else 0

theorem added_measurable (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ε : ℝ) :
    MeasurableSet {u : ℝ × ℝ × ℝ | u.2 ∈ added n α ε u.1} := by
  have hm := knownCritical_measurable n hα
  have hf : Measurable Switch.F := (chiCalibration 0).continuous.measurable
  simp only [added,hi,leftStrip,Set.mem_ofPred_eq,Set.mem_preimage,Set.mem_Ioc,Y,Rates.boundary]
  rw [Set.ofPred_and, Set.ofPred_and]
  exact MeasurableSet.inter ((measurable_snd.comp measurable_snd) measurableSet_Icc) ((measurableSet_lt (by fun_prop) (by fun_prop)).inter
    (measurableSet_le (by fun_prop) (by fun_prop)))

theorem removed_measurable (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ε : ℝ) :
    MeasurableSet {u : ℝ × ℝ × ℝ | u.2 ∈ removed n α ε u.1} := by
  have hm := knownCritical_measurable n hα
  have hf : Measurable Switch.F := (chiCalibration 0).continuous.measurable
  simp only [removed,lo,rightStrip,Set.mem_ofPred_eq,Set.mem_preimage,Set.mem_Ioc,Y,Rates.boundary]
  rw [Set.ofPred_and, Set.ofPred_and]
  exact MeasurableSet.inter ((measurable_snd.comp measurable_snd) measurableSet_Icc) ((measurableSet_lt (by fun_prop) (by fun_prop)).inter
    (measurableSet_le (by fun_prop) (by fun_prop)))


theorem measurable_added (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ε t : ℝ) :
    MeasurableSet (added n α ε t) :=
  (measurable_const (a:=t) |>.prodMk measurable_id) (added_measurable n hα ε)

theorem measurable_removed (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ε t : ℝ) :
    MeasurableSet (removed n α ε t) :=
  (measurable_const (a:=t) |>.prodMk measurable_id) (removed_measurable n hα ε)

theorem change_measurable (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ε L : ℝ) :
    Measurable (Function.uncurry (change n α ε L)) :=
  Measurable.ite (measurableSet_le measurable_const measurable_fst)
    ((measurable_one.indicator (added_measurable n hα ε)).sub
      (measurable_one.indicator (removed_measurable n hα ε))) measurable_const

theorem added_le {p : ℝ × ℝ} (h : p ∈ added n α ε t) (hc : 0 ≤ Y n α t p.2) :
    p.1 ≤ Y n α t p.2 := by
  by_contra! hp
  exact ((chiCalibration 0).strict hc (hc.trans hp.le) hp).not_ge h.2.2

theorem removed_gt {p : ℝ × ℝ} (h : p ∈ removed n α ε t) : Y n α t p.2 < p.1 :=
  lt_of_not_ge (fun h' => h.2.1.not_ge (measureReal_mono (Iic_subset_Iic.mpr h')))

theorem added_d {p : ℝ × ℝ} (h : p ∈ added n α ε t) : p.2 ∈ Icc (1:ℝ) 2 :=
  ⟨le_trans (by norm_num) h.1.1,h.1.2⟩

theorem removed_d {p : ℝ × ℝ} (h : p ∈ removed n α ε t) : p.2 ∈ Icc (1:ℝ) 2 :=
  ⟨h.1.1,h.1.2.trans (by norm_num)⟩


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

def mass (n : ℕ) (ε : ℝ) := ε*mlo n*mhi n

theorem mass_pos (n : ℕ) (hε : 0 < ε) : 0 < mass n ε :=
  mul_pos (mul_pos hε (mlo_mem n).1) (mhi_mem n).1

/-- Common geometry of the two probability strips at fixed t. -/
def Matched (n : ℕ) (α ε c C B t : ℝ) :=
  ∀ d ∈ Icc (1:ℝ) 2, ∀ m ∈ Ioc (0:ℝ) 1,
    Strips c C B (Y n α t d) (ε*m/t^2)

theorem Matched.masses (h : Matched n α ε c C B t) (hα : α ∈ Ioo (0:ℝ) 1) :
    (ydLaw n).real (added n α ε t) = mass n ε/t^2 ∧
    (ydLaw n).real (removed n α ε t) = mass n ε/t^2 := by
  constructor
  · refine (measure_strips n hi measurableSet_Icc
      (fun d => leftStrip (Y n α t d) (ε*mlo n/t^2)) (measurable_added n hα ε t)
      (δ:=ε*mlo n/t^2) (fun d hd => (h d ⟨le_trans (by norm_num) hd.1,hd.2⟩ _ (mlo_mem n)).left_mass)).trans ?_
    unfold mass mhi;ring
  · refine (measure_strips n lo measurableSet_Icc
      (fun d => rightStrip (Y n α t d) (ε*mhi n/t^2)) (measurable_removed n hα ε t)
      (δ:=ε*mhi n/t^2) (fun d hd => (h d ⟨hd.1,hd.2.trans (by norm_num)⟩ _ (mhi_mem n)).right_mass)).trans ?_
    unfold mass mlo;ring

end CLRT.Reserve
