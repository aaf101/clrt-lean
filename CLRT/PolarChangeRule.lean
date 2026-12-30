module

public import CLRT.PolarChangeGeometry
public import CLRT.OracleConditional
public import CLRT.FirstProfiles
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
namespace CLRT.Favor
open Real Oracle FirstOrder
open Conditional (gaussian)
variable {n k : ℕ} {α a b q y d c C t A Y δ K : ℝ}

open Switch (F)

def signR (x : ℝ) := if x = 0 then (0:ℝ) else if x < 0 then -1 else 1

theorem signR_neg (x : ℝ) : signR (-x) = -signR x := by
  unfold signR
  split_ifs <;> grind

theorem signR_pos {x : ℝ} (hx : 0 < x) : signR x = 1 := by
  simp [signR,hx.ne',hx.not_gt]

private theorem signR_meas : Measurable signR :=
  Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const measurable_const)

def shift (n : ℕ) (f : ℝ → ℝ → ℝ) (ε t : ℝ) (N S : Fin (n+2) → ℝ) :=
  ε/t * (signR (colDot N S) * (colDot (field n (f t) N) S / sqrt (perp N S)))

def change (n : ℕ) (α : ℝ) (f : ℝ → ℝ → ℝ) (ε L : ℝ) (p : Columns (n+2)) :=
  let N := lineUnit p.2
  let t := sqrt (colSq p.2)
  let d := perp N p.1
  if 4 ≤ colSq p.2 ∧ L ≤ t ∧ d ∈ Icc (1:ℝ) 2 then
    signed (Rates.boundary (knownCritical n α) (colSq p.2) d)
      (shift n f ε t N p.1) (colDot N p.1 ^ 2)
  else 0

variable {f : ℝ → ℝ → ℝ}

theorem change_measurable (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (hf : Measurable (Function.uncurry f)) (ε L : ℝ) :
    Measurable (change n α f ε L) := by
  let q := fun p : Columns (n+2) => colSq p.2
  let t := fun p => sqrt (q p)
  let N := fun p : Columns (n+2) => lineUnit p.2
  let d := fun p => perp (N p) p.1
  let z := fun p => colDot (N p) p.1
  have hq : Measurable q := by unfold q colSq; fun_prop
  have ht : Measurable t := hq.sqrt
  have hN : Measurable N := ht.inv.smul measurable_snd
  have hd : Measurable d := by unfold d perp colSq colDot; fun_prop
  have hz : Measurable z := by unfold z colDot; fun_prop
  have hW : Measurable (fun p => field n (f (t p)) (N p)) :=
    (hf.comp (ht.prodMk ((measurable_pi_apply 0).comp hN))).smul
      (measurable_const.sub (((measurable_pi_apply 0).comp hN).smul hN))
  have hu : Measurable (fun p => colDot (field n (f (t p)) (N p)) p.1) := by
    unfold colDot
    fun_prop
  have hc := (knownCritical_measurable n hα).comp hq
  exact Measurable.ite ((measurableSet_le measurable_const hq).inter
    ((measurableSet_le measurable_const ht).inter (hd measurableSet_Icc)))
      (signed_measurable (hc.mul (measurable_const.sub (hd.div (hq.add hc))))
        ((measurable_const.div ht).mul ((signR_meas.comp hz).mul (hu.div hd.sqrt)))
          (hz.pow_const 2)) measurable_const

private theorem as_cdf (hY : 0 < Y) (y : ℝ) : F Y < F y ↔ Y < y := by
  exact ⟨fun h => lt_of_not_ge fun hy => h.not_ge (measureReal_mono
    (Iic_subset_Iic.mpr hy)), fun h =>
      (chiCalibration 0).strict hY.le (hY.trans h).le h⟩

private theorem decision_binary (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (f : ℝ → ℝ → ℝ) (ε L : ℝ) (S T : Fin (n+2) → ℝ) :
    let r := (clrtLevel n hα).1.reject (S,T) + change n α f ε L (S,T)
    r = 0 ∨ r = 1 := by
  intro r
  simp only [r,change]
  split
  · rename_i h
    have hp : 0 < colSq T := by linarith only [h.1]
    obtain ⟨c,C,hc,_,hh⟩ := Swap.uniform_boundary n hα
    have hy := hc.trans_le (hh _ h.1 _ h.2.2).1
    have hcut : 0 < knownCritical n α (colSq T) := cutoff_positive (n+1) hα _
    simp only [signed,as_cdf hy]
    simp only [clrtLevel,knownRule,clrt_reject,← not_le,
      line_acceptance S T hp hcut,Rates.boundary]
    split_ifs <;> simp
  · rw [add_zero]
    exact clrt_binary (knownCritical_measurable n hα) _

/-- `sec:angular`. Shift the rejection threshold in the conditional
probability scale using the signed tangent direction. -/
def dirRule (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (f : ℝ → ℝ → ℝ) (hf : Measurable (Function.uncurry f)) (ε L : ℝ) :
    Test (Columns (n+2)) where
  reject p := (clrtLevel n hα).1.reject p + change n α f ε L p
  measurable := (clrtLevel n hα).1.measurable.add (change_measurable n hα hf ε L)
  bounds p := by
    rcases decision_binary n hα f ε L p.1 p.2 with h|h
    · rw [h]
      exact ⟨le_rfl,zero_le_one⟩
    · rw [h]
      exact ⟨zero_le_one,le_rfl⟩

theorem dirRule_binary (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (hf : Measurable (Function.uncurry f)) (ε L : ℝ) :
    (dirRule n hα f hf ε L).Binary :=
  fun p => decision_binary n hα f ε L p.1 p.2

theorem change_eq (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (hf : Measurable (Function.uncurry f)) (ε L : ℝ) (p : Columns (n+2)) :
    (dirRule n hα f hf ε L).reject p - (clrtLevel n hα).1.reject p =
      change n α f ε L p := add_sub_cancel_left _ _

theorem change_abs (n : ℕ) (α : ℝ) (f : ℝ → ℝ → ℝ)
    (ε L : ℝ) (p : Columns (n+2)) : |change n α f ε L p| ≤ 1 := by
  simp only [change]
  split
  · exact signed_abs _ _ _
  · simp

private theorem dot_neg (u v : Fin k → ℝ) : colDot u (-v) = -colDot u v := by
  simp [colDot,Finset.sum_neg_distrib]

private theorem dot_neg_left (u v : Fin k → ℝ) : colDot (-u) v = -colDot u v := by
  simp [colDot,Finset.sum_neg_distrib]

private theorem sq_neg (v : Fin k → ℝ) : colSq (-v) = colSq v := by
  simp [colSq]

theorem change_even (n : ℕ) (α : ℝ) (f : ℝ → ℝ → ℝ)
    (ε L : ℝ) (S T : Fin (n+2) → ℝ) :
    change n α f ε L (-S,T) = change n α f ε L (S,T) := by
  simp only [change,perp,sq_neg,dot_neg,neg_sq,shift,signR_neg,neg_div,neg_mul_neg]
  rfl

theorem dirRule_signs (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (hf : Measurable (Function.uncurry f)) (ε L : ℝ)
    (ho : ∀ t ≥ L, ∀ x ∈ Icc (-1:ℝ) 1, f t (-x) = -f t x)
    (S T : Fin (n+2) → ℝ) :
    let ψ := dirRule n hα f hf ε L
    ψ.reject (-S,T) = ψ.reject (S,T) ∧ ψ.reject (S,-T) = ψ.reject (S,T) := by
  have h := separate_signs (knownRule n hα) S T
  have hl : lineUnit (-T) = -lineUnit T := by rw [lineUnit,lineUnit,sq_neg,smul_neg]
  simp only [dirRule,clrtLevel,h.1,h.2,change_even,true_and,add_right_inj]
  simp only [change,hl,sq_neg,perp,dot_neg_left,neg_sq]
  split
  · rename_i h
    have hu := lineUnit_unit T (by linarith only [h.1])
    have hb : lineUnit T 0 ∈ Icc (-1:ℝ) 1 := by
      have hs : (lineUnit T 0)^2 ≤ colSq (lineUnit T) :=
        Finset.single_le_sum (f := fun i => lineUnit T i ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ 0)
      exact abs_le.mp ((sq_le_sq.mp (by rw [one_pow,← hu]; exact hs :
        (lineUnit T 0)^2 ≤ (1:ℝ)^2)).trans_eq (abs_one))
    have he : field n (f (sqrt (colSq T))) (-lineUnit T) =
        -field n (f (sqrt (colSq T))) (lineUnit T) := by
      simp only [field,Pi.neg_apply,ho _ h.2.1 _ hb,neg_smul,smul_neg,neg_neg]
    simp only [shift,he,dot_neg_left,perp,neg_sq,signR_neg,neg_div,neg_mul_neg]
    exact (ite_eq_left h).symm
  · rename_i h
    exact (ite_eq_right h).symm

def threshold (n : ℕ) (α t d : ℝ) := Rates.boundary (knownCritical n α) (t^2) d

theorem scale_unit (N : Fin k → ℝ) (hN : colSq N = 1) {t : ℝ} (ht : 0 < t) :
    lineUnit (t • N) = N := by
  rw [lineUnit,colSq_smul,hN,mul_one,sqrt_sq ht.le,inv_smul_smul₀ ht.ne']

theorem change_build {H : Frame n} {N : Fin (n+2) → ℝ}
    (hH : rotate H (axis n) = N) (hN : colSq N = 1)
    (α : ℝ) (f : ℝ → ℝ → ℝ) (ε : ℝ) {L : ℝ} (hL : 2 ≤ L) (ht : L ≤ t)
    (hy : 0 < y) (v : Fin (n+1) → ℝ) (hv : colSq v = 1) (hd : 0 ≤ d) :
    change n α f ε L (build H y v d,t • N) =
      if d ∈ Icc (1:ℝ) 2 then
        signed (threshold n α t d) (ε/t * colDot (tailIn H (field n (f t) N)) v) y
      else 0 := by
  have ht' : 0 < t := by linarith only [hL,ht]
  have hq : 4 ≤ t^2 := by nlinarith only [hL.trans ht]
  have hp : perp (lineUnit (t • N)) (build H y v d) = d := by
    rw [scale_unit N hN ht',build_perp hH y v hv hd]
  have hy' : colDot (lineUnit (t • N)) (build H y v d) = sqrt y := by
    rw [scale_unit N hN ht',build_axial hH]
  simp only [change,colSq_smul,hN,mul_one,sqrt_sq ht'.le,hp,hy',
    sq_sqrt hy.le,hq,ht,true_and,threshold]
  split
  · rename_i hd'
    have hu := zero_lt_one.trans_le hd'.1
    simp only [shift,build_perp hH y v hv hd,build_axial hH,signR_pos (sqrt_pos.mpr hy),one_mul,scale_unit N hN ht',
      field_proj hH (field_orth _ _ hN) y v hu]
  · rfl

end CLRT.Favor

