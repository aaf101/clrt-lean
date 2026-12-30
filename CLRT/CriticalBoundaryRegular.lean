module

public import CLRT.CriticalBoundaryDisk
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Regularity of the lag-integrated boundary slope in `eq:ABC`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory CLRT.Volterra
namespace CLRT.ABC

variable {V : Set ℂ} {s F : ℂ → ℂ} {w : ℂ → ℕ → ℝ → ℂ}
  {D ν ε v x q c d : ℝ} {z : ℂ}

private theorem slope_l (q c d x : ℝ) : Continuous (fun l => boundarySlope l q c d x) := by
  unfold boundarySlope J
  split_ifs <;> fun_prop

private theorem slope_lx (q c d : ℝ) :
    ContinuousOn (fun p : ℂ × ℝ => boundarySlope p.1 q c d p.2) (univ ×ˢ Ioc (0:ℝ) v) := by
  let f (p : ℂ × ℝ) := J p.1 q (Y c q d) d p.2 - J p.1 q c 0 p.2
  have hc : Continuous f := by unfold f J;fun_prop
  refine ((hc.continuousOn (s := univ ×ˢ Ioc (0:ℝ) v)).div
    (Complex.continuous_ofReal.comp continuous_snd).continuousOn
    (fun _ hp => Complex.ofReal_ne_zero.mpr hp.2.1.ne')).congr ?_
  exact fun _ hp => ite_eq_right hp.2.1.ne'

theorem boundarySlope_analytic (q c d x ξ : ℝ) (z : ℂ) :
    AnalyticAt ℂ (fun a => boundarySlope (a-ξ) q c d x) z := by
  unfold boundarySlope J
  have hl : AnalyticAt ℂ (fun a => a-(ξ:ℂ)) z := analyticAt_id.sub analyticAt_const
  split_ifs
  · exact (((hl.mul analyticAt_const).div_const).cexp.mul hl.div_const).mul
      (analyticAt_const.add ((analyticAt_const.add (hl.mul analyticAt_const)).mul analyticAt_const))
  · simp only [Complex.cosh]
    have hc (t : ℂ) : AnalyticAt ℂ (fun a => (Complex.exp ((a-ξ)*t) +
        Complex.exp (-((a-ξ)*t)))/2) z :=
      ((hl.mul analyticAt_const).cexp.add (hl.mul analyticAt_const).neg.cexp).div_const
    exact (((hl.mul analyticAt_const).cexp.mul (hc _)).sub
      ((hl.mul analyticAt_const).cexp.mul (hc _))).div_const

theorem W_analytic (h : CriticalBranch V s) (hw : Solution V F s w 1 D ν ε)
    (hv : 0 < v) (he : v*(1+Real.exp ε)<1) (ho : ∀ z ∈ V, 0 < (exponent ν z).re)
    (q c d : ℝ) (hx : x ∈ Icc 0 v) :
    AnalyticOnNhd ℂ (fun z => W s w ν D z q c d x) V := by
  let f (z : ℂ) (ξ : ℝ) := A s w z ξ x * boundarySlope (z-ξ) q c d x
  have hc : ContinuousOn (Function.uncurry f) (V ×ˢ Icc (0:ℝ) D) :=
    ((h.A_continuous hw hv he).comp (f := fun p => (p,x)) (by fun_prop)
      (fun _ hp => ⟨hp,hx⟩)).mul (((slope_l q c d x).comp
        (show Continuous (fun p : ℂ × ℝ => p.1-(p.2:ℂ)) by fun_prop)).continuousOn)
  unfold W
  simp_rw [mul_assoc]
  refine power_analytic (a := fun z => exponent ν z-1) (f := f) h.opened
    (fun z hz => (analytic_exponent ν V z hz).sub analyticAt_const)
    (fun z hz => by rw [Complex.sub_re,Complex.one_re];linarith [ho z hz]) ?_ ?_ ?_
  · intro z hz
    exact hc.comp (f := fun ξ => (z,ξ)) (by fun_prop) (fun _ hξ => ⟨hz,Ioc_subset_Icc_self hξ⟩)
  · exact fun ξ hξ z hz =>
      (h.A_analytic hw hv he (Ioc_subset_Icc_self hξ) hx z hz).mul
        (boundarySlope_analytic _ _ _ _ _ _)
  · intro K hK hsub
    obtain ⟨M,hM⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn
      (hc.mono (Set.prod_mono hsub Subset.rfl))
    exact ⟨M,fun z hz ξ hξ => hM (z,ξ) ⟨hz,Ioc_subset_Icc_self hξ⟩⟩

theorem W_continuousOn (h : CriticalBranch V s) (hw : Solution V F s w 1 D ν ε)
    (hv : 0 < v) (he : v*(1+Real.exp ε)<1) (hz : z ∈ V) (ho : 0 < (exponent ν z).re)
    (q c d : ℝ) : ContinuousOn (W s w ν D z q c d) (Ioc 0 v) := by
  let f (x ξ : ℝ) := A s w z ξ x * boundarySlope (z-ξ) q c d x
  have hc : ContinuousOn (Function.uncurry f) (Ioc (0:ℝ) v ×ˢ Icc (0:ℝ) D) :=
    ((h.A_continuous hw hv he).comp (s := Ioc (0:ℝ) v ×ˢ Icc (0:ℝ) D)
      (f := fun p : ℝ × ℝ => ((z,p.2),p.1)) (by fun_prop)
      (fun _ hp => ⟨⟨hz,hp.2⟩,Ioc_subset_Icc_self hp.1⟩)).mul
        ((slope_lx (v := v) q c d).comp (f := fun p : ℝ × ℝ => (z-p.2,p.1))
          (by fun_prop) (fun _ hp => ⟨mem_univ _,hp.1⟩))
  intro x hx
  let E := Icc (x/2) v
  have hE : E ⊆ Ioc 0 v := Icc_subset_Ioc_left (half_pos hx.1)
  have hK := hc.mono (Set.prod_mono hE Subset.rfl)
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hK
  have hp := power_continuousOn (a := fun _ => exponent ν z-1) (f := f) (v := D)
    (show IsCompact E from isCompact_Icc) continuousOn_const
    (fun _ _ => by rw [Complex.sub_re,Complex.one_re];linarith) (hK.mono
      (Set.prod_mono Subset.rfl Ioc_subset_Icc_self))
    ⟨M,fun y hy ξ hξ => hM (y,ξ) ⟨hy,Ioc_subset_Icc_self hξ⟩⟩
  unfold W
  simp_rw [mul_assoc]
  exact hp.continuousWithinAt (show x ∈ E from ⟨half_le_self hx.1.le,hx.2⟩) |>.mono_of_mem_nhdsWithin
    (inter_mem ((le_mem_nhds (half_lt_self hx.1)).filter_mono nhdsWithin_le_nhds)
      (mem_of_superset self_mem_nhdsWithin (show Ioc 0 v ⊆ Iic v from fun _ hy => hy.2)))

theorem W_measurable {X : Type*} [MeasurableSpace X] {q c d x : X → ℝ}
    (hw : Solution V F s w 1 D ν ε) (hz : z ∈ V) (hd : 0 ≤ D)
    (hq : Measurable q) (hc : Measurable c) (hb : Measurable d) (hx : Measurable x) :
    Measurable (fun u => W s w ν D z (q u) (c u) (d u) (x u)) := by
  let clip := fun ξ : ℝ => max 0 (min D ξ)
  have hclip (ξ : ℝ) : clip ξ ∈ Icc 0 D :=
    ⟨le_max_left _ _,max_le hd (min_le_left _ _)⟩
  have hm (m : ℕ) : Measurable (fun p : X × ℝ => w z m (clip p.2)) :=
    ((hw.cont z hz m).comp_continuous (f := clip)
      (by unfold clip; fun_prop) hclip).measurable.comp measurable_snd
  have ha : Measurable (fun p : X × ℝ => A s w z (clip p.2) (x p.1)) := by
    unfold A Kummer.amplitude
    exact Measurable.mul (by fun_prop) (Measurable.tsum fun j => (hm j).mul (by fun_prop))
  have hs : Measurable (fun p : X × ℝ =>
      boundarySlope (z-p.2) (q p.1) (c p.1) (d p.1) (x p.1)) := by
    unfold boundarySlope J Y
    exact Measurable.ite ((hx.comp measurable_fst) (measurableSet_singleton 0))
      (by fun_prop) (by fun_prop)
  have hi : Measurable (fun p : X × ℝ =>
      (p.2:ℂ)^(exponent ν z-1) * A s w z (clip p.2) (x p.1) *
        boundarySlope (z-p.2) (q p.1) (c p.1) (d p.1) (x p.1)) :=
    (Measurable.mul (by fun_prop) ha).mul hs
  convert (hi.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioc (0:ℝ) D))).measurable using 1
  funext u
  apply setIntegral_congr_fun measurableSet_Ioc
  intro ξ hξ
  simp only [clip,min_eq_right hξ.2,max_eq_right hξ.1.le]

theorem renorm_W_measurable {X : Type*} [MeasurableSpace X] {q c d : X → ℝ}
    (hw : Solution V F s w 1 D ν ε) (hz : z ∈ V) (hd : 0 ≤ D)
    (hq : Measurable q) (hc : Measurable c) (hb : Measurable d) (v : ℝ) :
    Measurable (fun u => renorm (s z) v (W s w ν D z (q u) (c u) (d u))) := by
  have hm := W_measurable hw hz hd hq hc hb (measurable_const (a := (0:ℝ)))
  have hx := W_measurable hw hz hd (hq.comp measurable_fst) (hc.comp measurable_fst)
    (hb.comp measurable_fst) (measurable_snd (β := ℝ))
  have hi := Measurable.mul (show Measurable (fun p : X × ℝ => (p.2:ℂ)^(s z)) by fun_prop)
    (hx.sub (hm.comp measurable_fst))
  exact (measurable_const.mul hm).add (measurable_const.mul
    (hi.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc (0:ℝ) v))).measurable)

end CLRT.ABC
