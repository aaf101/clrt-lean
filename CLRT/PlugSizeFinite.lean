module

public import CLRT.PlugSizeShear
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite-signal null regions in `sec:plugsize`. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace CLRT.PlugSize
open Real

open Conditional FirstOrder

variable {k n m : ℕ} {b c t x y α γ : ℝ}

abbrev law (m : ℕ) (v : Fin k → ℝ) : Measure (Columns k × Columns m) :=
  (columnsLaw 0 v).prod (columnsLaw 0 0)

def decision (m : ℕ) (p : Index) (x : Columns (n+1) × Columns m) :=
  (asTest (levelRule p.2 n) (n+1)).reject (plugin x)

theorem decision_measurable (n m : ℕ) (p : Index) :
    Measurable (decision (n:=n) m p) :=
  (asTest _ _).measurable.comp (plugin_measurable _ _)

theorem decision_mem (p : Index) (x : Columns (n+1) × Columns m) :
    decision m p x ∈ Icc (0:ℝ) 1 := (asTest _ _).bounds _

theorem decision_int (m : ℕ) (p : Index) (v : Fin (n+1) → ℝ) :
    Integrable (decision m p) (law m v) := by
  refine Integrable.of_bound (decision_measurable n m p).aestronglyMeasurable 1
    (ae_of_all _ fun x => ?_)
  rw [norm_of_nonneg (decision_mem p x).1]
  exact (decision_mem p x).2

theorem decision_mono {p r : Index} (h : p < r) (x : Columns (n+1) × Columns m) :
    decision m p x ≤ decision m r x := by
  unfold decision
  obtain ⟨S,T⟩ := plugin x
  rw [level_reject,level_reject]
  have he := critical_strict n (colSq T) h
  change cutoff r.2 n (colSq T) < cutoff p.2 n (colSq T) at he
  split_ifs <;> norm_num
  linarith

theorem boundary_null (m : ℕ) (p : Index) (v : Fin (n+1) → ℝ) :
    ∀ᵐ x ∂law (m+2) v, det p (plugin x) ≠ 0 := by
  have hh : MeasurableSet {Y | det (n:=n) p Y ≠ 0} :=
    (measurableSet_eq_fun (det_cont n p).measurable measurable_const).compl
  rw [law,ae_prod_reverse (show MeasurableSet {x | det p (plugin x) ≠ 0} from
    plugin_measurable _ _ hh)]
  filter_upwards [residual_positive m] with r hr
  rw [plugin_ae_iff v r _ hh]
  refine ae_of_all _ fun T => ?_
  filter_upwards [directions_unit (0:Fin (n+1))] with u hu
  have he : ∀ᵐ d ∂chiSqLaw (n+1),
      d ≠ rayCut p (firstSD r) u ((secondSD r)⁻¹ • T) := by rw [ae_iff];simp
  filter_upwards [chi_pos n,he] with d hd he'
  rw [det_ray _ hr.1 hu _ hd.le]
  exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr he')
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (critical_pos _ _ _)).ne')
      (sq_pos_of_pos hr.1).ne'

private theorem decision_ray (p : Index) (hσ : 0 < x)
    {u : Fin (n+1) → ℝ} (hu : colSq u = 1) (T : Fin (n+1) → ℝ) (hd : 0 < y) :
    (asTest (levelRule p.2 n) (n+1)).reject (x⁻¹ • (√y • u),T) =
      if rayCut p x u T < y then 1 else 0 := by
  have hh := add_pos_of_nonneg_of_pos (sq_nonneg (colDot u T)) (critical_pos n p (colSq T))
  rw [reject_det,det_ray p hσ hu _ hd.le]
  apply if_congr _ rfl rfl
  rw [lt_div_iff₀ (sq_pos_of_pos hσ),zero_mul,
    mul_pos_iff_of_pos_right hh,sub_pos]

private theorem decisions_differ (m : ℕ) {p r : Index} (h : p < r) (v : Fin (n+1) → ℝ) :
    ¬ decision (m+2) p =ᵐ[law (m+2) v] decision (m+2) r := by
  intro he
  have h' := Measure.ae_ae_of_ae_prod
    (ae_of_ae_map (μ:=(columnsLaw (0:Fin (m+2) → ℝ) 0).prod (columnsLaw 0 v))
      measurable_swap.aemeasurable (p:=fun z => decision (m+2) p z = decision (m+2) r z)
      (by rw [Measure.prod_swap];exact he))
  obtain ⟨w,hew,hw⟩ := (h'.and (residual_positive m)).exists
  let H : Columns (n+1) → Prop := fun Y =>
    (asTest (levelRule p.2 n) (n+1)).reject Y = (asTest (levelRule r.2 n) (n+1)).reject Y
  have hm : MeasurableSet {Y | H Y} :=
    measurableSet_eq_fun (asTest _ _).measurable (asTest _ _).measurable
  obtain ⟨T,hT⟩ := ((plugin_ae_iff v w H hm).mp hew).exists
  obtain ⟨u,he',hu⟩ := (hT.and (directions_unit 0)).exists
  let W := (secondSD w)⁻¹ • T
  have hpos := rayCut_pos r hw.1 u W
  have hl := chiSqLaw_interval n hpos.le (rayCut_strict hw.1 u W h)
  rw [ae_iff] at he'
  apply hl.ne'
  refine measure_mono_null ?_ he'
  intro d hd hd'
  have hd₀ := hpos.trans hd.1
  change (asTest (levelRule p.2 n) (n+1)).reject ((firstSD w)⁻¹ • (√d • u),W) =
    (asTest (levelRule r.2 n) (n+1)).reject ((firstSD w)⁻¹ • (√d • u),W) at hd'
  rw [decision_ray p hw.1 hu _ hd₀,decision_ray r hw.1 hu _ hd₀,
    ite_eq_right hd.2.not_gt,ite_eq_left hd.1] at hd'
  exact zero_ne_one hd'

theorem rejection_strict (m : ℕ) (v : Fin (n+1) → ℝ) :
    StrictMono (fun p : Index => rejection n (m+2) p.2 v) := by
  intro p r h
  have hp := decision_int (m+2) p v
  have hr := decision_int (m+2) r v
  have H := decision_mono (m:=m+2) (n:=n) h
  refine (integral_mono hp hr H).lt_of_ne ?_
  intro he
  have he' : ∫ x, decision (m+2) r x - decision (m+2) p x ∂law (m+2) v = 0 := by
    rw [integral_sub hr hp,he,sub_self]
  have hn := (integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ (fun x => sub_nonneg.mpr (H x))) (hr.sub hp)).mp he'
  exact decisions_differ m h v (hn.mono (fun _ hh => (sub_eq_zero.mp hh).symm))

end CLRT.PlugSize
