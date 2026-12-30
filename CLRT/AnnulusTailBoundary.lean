module
public import CLRT.AnnulusTailCompare
public import CLRT.AnnulusCenter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric Real WithLp
namespace CLRT.Annulus.Tail
open Conditional (gaussian)
open FirstOrder

variable {n k J : ℕ} {α a M R δ B : ℝ} {W : ℝ → ℝ}

variable {K : Columns (n+2) → ℝ} {m : ℕ} {A : ℝ}


variable {ν : ℕ} {P : ℕ → ℝ → ℝ}

open ABC (dStat dStat_measurable dStat_nonneg yStat_nonneg)

theorem boundary_meas (hm : Measurable K) (hα : α ∈ Ioo (0:ℝ) 1) :
    Measurable (fun p : Columns (n+2) => boundaryValue K α (strength p.2) (dStat p)) := by
  have hh (i : Fin (n+2)) : Measurable (fun t : ℝ => (Pi.single i t : Fin (n+2) → ℝ)) := by
    apply Measurable.of_eval
    intro j
    simp only [Pi.single_apply]
    split <;> fun_prop
  have ht : Measurable (fun p : Columns (n+2) => strength p.2) := by
    unfold strength colSq; fun_prop
  have hc := (knownCritical_measurable n hα).comp (ht.pow_const 2)
  have hy : Measurable (fun p : Columns (n+2) => Reserve.Y n α (strength p.2) (dStat p)) :=
    hc.mul (measurable_const.sub (dStat_measurable.div ((ht.pow_const 2).add hc)))
  exact ((average_meas hm).comp ((((hh 0).comp hy.sqrt).add
    ((hh 1).comp dStat_measurable.sqrt)).prodMk ((hh 0).comp ht))).sub
    ((average_meas hm).comp ((((hh 0).comp hc.sqrt).add
    (measurable_const (a := (Pi.single 1 (√(0:ℝ)) : Fin (n+2) → ℝ)))).prodMk ((hh 0).comp ht)))

theorem boundary_bound (h : Envelope K A W m) (hα : α ∈ Ioo (0:ℝ) 1)
    (p : Columns (n+2)) :
    |boundaryValue K α (strength p.2) (dStat p)| ≤
    (2*A*exp (knownCritical n α 0/4))*mass W m p := by
  let T := (Pi.single 0 (strength p.2) : Fin (n+2) → ℝ)
  have ht : colSq T = colSq p.2 := by
    simp [T,colSq,Pi.single_apply,ite_pow,show strength p.2 ^ 2 = _ from strength_sq p.2]
  have hp : 0 ≤ colSq p.1 := by rw [←strength_sq]; positivity
  have hc : 0 < knownCritical n α 0 := cutoff_positive (n+1) hα _
  have ha := h.pos
  have hx (y d : ℝ) (hy : y ≤ knownCritical n α 0) (hd : d ≤ colSq p.1) :
      |reduced K (strength p.2) y d| ≤ (A*exp (knownCritical n α 0/4))*mass W m p := by
    let S := plane n (√y) (√d)
    have hs : colSq S ≤ knownCritical n α 0 + colSq p.1 := by
      rw [plane_sq,sq_sqrt',sq_sqrt']
      exact add_le_add (max_le hy hc.le) (max_le hd hp)
    have h₂ := average_bound h S T (δ := 0) (s := 0)
      (fun r _ _ => add_nonneg le_rfl (sq_nonneg _))
    rw [noise_radial h.weight m ht,sub_zero,zero_div,exp_zero,mul_one] at h₂
    apply h₂.trans
    have he : exp (colSq S/4) ≤ exp (knownCritical n α 0/4) * size p.1 := by
      rw [size,←exp_add,exp_le_exp]
      linarith
    rw [mass,←mul_assoc,mul_assoc A _ (size p.1)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he ha.le) (noise_nonneg h.weight m _)
  have hd : dStat p ≤ colSq p.1 := sub_le_self _ (yStat_nonneg _)
  have hc' : 0 < knownCritical n α ((strength p.2)^2) := cutoff_positive (n+1) hα _
  have hu : knownCritical n α ((strength p.2)^2) ≤ knownCritical n α 0 :=
    cutoff_upper (n+1) hα _
  have hy : Reserve.Y n α (strength p.2) (dStat p) ≤ knownCritical n α 0 :=
    (mul_le_of_le_one_right hc'.le (sub_le_self _
      (div_nonneg (dStat_nonneg _) (add_nonneg (sq_nonneg _) hc'.le)))).trans hu
  exact (abs_sub _ _).trans ((add_le_add (hx _ _ hy hd) (hx _ 0 hu hp)).trans_eq (by ring))

theorem Q_boundary_radial (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ W : ℝ → ℝ, RadialWeight W →
      Integrable (fun p => |boundaryValue (n:=n) (quadratic W) α (strength p.2) (dStat p)|)
        (reference (n+2)) ∧
      (∫ p, |boundaryValue (n:=n) (quadratic W) α (strength p.2) (dStat p)|
        ∂reference (n+2)) ≤ C * ∫ r in Ioi (0:ℝ), W r * r^(n+3) := by
  let A := 2*5*exp (knownCritical n α 0/4)
  let C := A * gaussianFactor (n+2) * spatialFactor n
  refine ⟨|C|+1,by positivity,?_⟩
  intro W hW
  have h := quadratic_env n hW
  have hm := (mass_int (n+2) hW 2).1.const_mul A
  have hb : Measurable (fun p : Columns (n+2) => |boundaryValue (n:=n) (quadratic W) α
      (strength p.2) (dStat p)|) := by
    simpa only [Real.norm_eq_abs] using (boundary_meas h.symmetric.meas hα).norm
  have hi := hm.mono' hb.aestronglyMeasurable
    (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs,abs_abs]
      exact boundary_bound h hα p)
  refine ⟨hi,(integral_mono hi hm (boundary_bound h hα)).trans ?_⟩
  rw [integral_const_mul,(mass_int _ hW 2).2,radial_exact,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
    (setIntegral_nonneg measurableSet_Ioi
      (fun r hr => mul_nonneg (hW.nonneg _ (le_of_lt hr)) (pow_nonneg (le_of_lt hr) _)))

theorem Q_boundary_clip (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (N D : ℕ) (hν : 0 < ν)
    (hp : P 0 = profile ν bump) (hr : ∀ j ≤ J, RegularProfile ν (P j)) :
    ∀ᶠ B : ℝ in atTop,
      let Wn := fun r => max (-tapered J D P B r) 0
      IntegrableOn (fun p => |boundaryValue (n:=n) (quadratic Wn) α
        (strength p.2) (dStat p)|) (core (n+2) B (4*B^D)) (reference (n+2)) ∧
      (∫ p in core (n+2) B (4*B^D), |boundaryValue (n:=n) (quadratic Wn) α
        (strength p.2) (dStat p)| ∂reference (n+2)) ≤ 1/B^N := by
  obtain ⟨C,hC,h⟩ := Q_boundary_radial n hα
  filter_upwards [absorb_clip hC N D hν hp hr (n+3),eventually_gt_atTop (0:ℝ)] with B he hB
  obtain ⟨hi,hh⟩ := h _ (negative_radial D hr hB)
  exact ⟨hi.integrableOn, (setIntegral_le_integral hi
    (ae_of_all _ fun _ => abs_nonneg _)).trans (hh.trans he)⟩

end CLRT.Annulus.Tail

