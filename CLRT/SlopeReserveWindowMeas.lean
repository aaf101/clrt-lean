module
public import CLRT.SlopeReserveWindowGeometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The slope recalibration for the fixed interval in `sec:invariant` and moving interval in
`sec:angular`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Real
namespace CLRT.SlopeWindow
open FirstOrder
open CalDerivative (density)
open SlopeReserve (cdf cdf_cont cdf_strict cdf_mono weight)
open Reserve (ydLaw)

variable {n : ℕ} {s u A B m y d a b α t L H c C z l ℓ η r : ℝ}


variable {δ E : ℝ} {p : ℝ × ℝ}


theorem Fit.support (h : Fit n α ℓ H t z E δ) (hp : change n α ℓ H L t p ≠ 0) :
    p.2 ∈ band (start ℓ t) ∧ p.1 ∈ Icc (z/2) (2*z) := by
  have hh (y : ℝ) (hy : |y-z| ≤ E/t^2) : y ∈ Icc (z/2) (2*z) := by
    have hx := abs_le.mp (hy.trans h.small)
    constructor <;> linarith
  by_cases ht : L ≤ t
  · simp only [change,ite_eq_left ht,indicator,block,mem_ofPred_eq,Pi.one_apply] at hp
    by_cases hd : p.2 ∈ band (start ℓ t)
    · refine ⟨hd,?_⟩
      have h₁ := hh _ (h.old_bound _ hd)
      have h₂ := hh _ (h.new_bound _ hd)
      simp [hd] at hp
      split_ifs at hp <;> first | exact False.elim (hp (sub_self _)) |
        exact ⟨by linarith [h₁.1,h₂.1],by linarith [h₁.2,h₂.2]⟩
    simp [hd] at hp
  exact (hp (by simp [change,ht])).elim

theorem abs_change (n : ℕ) (α ℓ H L t : ℝ) (p : ℝ × ℝ) :
    |change n α ℓ H L t p| ≤ 1 := by
  simp only [change,indicator,Pi.one_apply]
  split_ifs <;> norm_num

theorem mass_meas {l s A : ℝ → ℝ} (n : ℕ) (hl : Measurable l) (hs : Measurable s)
    (ha : Measurable A) : Measurable (fun t => mass n (l t) (s t) (A t)) := by
  let D := {p : ℝ × ℝ | p.2 ∈ band (l p.1)}
  have hd : MeasurableSet D := (measurableSet_le (hl.comp measurable_fst) measurable_snd).inter
    (measurableSet_le measurable_snd ((hl.comp measurable_fst).add measurable_const))
  have hf : Measurable (D.indicator (fun p : ℝ × ℝ => cdf (A p.1-s p.1*p.2))) :=
    (cdf_cont.measurable.comp (by fun_prop :
      Measurable (fun p : ℝ × ℝ => A p.1 - s p.1*p.2))).indicator hd
  convert (hf.stronglyMeasurable.integral_prod_right' (ν := chiSqLaw (n+1))).measurable using 1
  ext t
  exact (integral_indicator (band_meas (l t))).symm

theorem old_meas (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) : Measurable (old n α) :=
  (knownCritical_measurable n hα).comp (by fun_prop : Measurable (fun t : ℝ => t^2))

theorem target_meas (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ℓ : ℝ) :
    Measurable (target n α ℓ) := by
  have := old_meas n hα
  exact mass_meas n (start_cont ℓ).measurable
    (this.div (by fun_prop : Measurable (fun t => t^2+old n α t))) this

theorem new_meas (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (h : ∀ t ≥ L, Fit n α ℓ H t z E δ) :
    Measurable ((Ici L).indicator (new n α ℓ H)) := by
  apply measurable_of_Iio
  intro y
  have he : ((Ici L).indicator (new n α ℓ H)) ⁻¹' Iio y =
      (Ici L ∩ {t | target n α ℓ t < mass n (start ℓ t) (newSlope H t) y}) ∪
      (Iio L ∩ {t : ℝ | 0 < y}) := by
    ext t
    by_cases ht : L ≤ t
    · simp only [mem_preimage,indicator,mem_Ici,ht,ite_true,mem_Iio,mem_union,mem_inter_iff,
        mem_ofPred_eq,not_lt_of_ge ht,false_and,or_false,true_and]
      exact (h t ht).cal.lt_iff
    simp [ht,lt_of_not_ge ht,indicator]
  rw [he]
  exact (measurableSet_Ici.inter (measurableSet_lt (target_meas n hα ℓ)
    (mass_meas n (start_cont ℓ).measurable (by unfold newSlope;fun_prop) measurable_const))).union
      (measurableSet_Iio.inter (measurableSet_lt measurable_const measurable_const))

theorem block_indicator {l s A : ℝ → ℝ} (hl : Measurable l) (hs : Measurable s)
    (ha : Measurable A) :
    Measurable (fun p : ℝ × ℝ × ℝ =>
      (block (l p.1) (s p.1) (A p.1)).indicator (1:ℝ × ℝ → ℝ) p.2) := by
  let D := {p : ℝ × ℝ × ℝ | p.2 ∈ block (l p.1) (s p.1) (A p.1)}
  have hd : MeasurableSet D := ((measurableSet_le (hl.comp measurable_fst)
    (measurable_snd.comp measurable_snd)).inter
    (measurableSet_le (measurable_snd.comp measurable_snd)
      ((hl.comp measurable_fst).add measurable_const))).inter
      (measurableSet_le (measurable_fst.comp measurable_snd)
        ((ha.comp measurable_fst).sub ((hs.comp measurable_fst).mul
          (measurable_snd.comp measurable_snd))))
  exact (measurable_const (a:=(1:ℝ))).indicator hd

theorem change_meas (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (h : ∀ t ≥ L, Fit n α ℓ H t z E δ) :
    Measurable (Function.uncurry (change n α ℓ H L)) := by
  have hh := old_meas n hα
  have h₁ := block_indicator (start_cont ℓ).measurable
    (hh.div (by fun_prop : Measurable (fun t => t^2+old n α t))) hh
  have h₂ := block_indicator (start_cont ℓ).measurable
    (show Measurable (newSlope H) by unfold newSlope; fun_prop) (new_meas n hα h)
  convert (h₁.sub h₂).indicator (measurableSet_le (measurable_const (a:=L)) measurable_fst)
    using 1
  ext p
  by_cases ht : L ≤ p.1
  · rw [indicator_of_mem (show p ∈ {x : ℝ × ℝ × ℝ | L ≤ x.1} from ht), Pi.sub_apply,
      indicator_of_mem (show p.1 ∈ Ici L from ht)]
    exact ite_eq_left ht
  rw [indicator_of_notMem (show p ∉ {x : ℝ × ℝ × ℝ | L ≤ x.1} from ht)]
  exact ite_eq_right ht

end CLRT.SlopeWindow

