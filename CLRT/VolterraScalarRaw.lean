module

public import CLRT.VolterraDomain
public import CLRT.VolterraDivided
public import CLRT.VolterraIntegralFamily
import Mathlib.Tactic.FunProp

/-!
# The initial Volterra row on a common scale neighborhood

A compact restriction of the scale domain supplies a uniform
contraction factor. The continuous divided difference converts the
raw kernel to the normalized operator without changing its value at zero.
-/

@[expose] public section
noncomputable section

open Set
namespace CLRT.Volterra

variable {U V : Set ℂ} {f : ℂ → ℂ → ℝ → ℂ} {ω : ℂ → ℂ} {L a d : ℝ}

private theorem scalar_ratio {K : Set ℂ} (hk : IsCompact K)
    (hw : ContinuousOn ω K) (hr : ∀ z ∈ K, ‖ω z‖ < 1 + (ω z).re) :
    ∃ q ∈ Ico (0:ℝ) 1, ∀ z ∈ K, ‖ω z‖/(1 + (ω z).re) ≤ q := by
  have hp (z : ℂ) (hz : z ∈ K) : 0 < 1 + (ω z).re := (norm_nonneg _).trans_lt (hr z hz)
  have hc : ContinuousOn (fun z => ‖ω z‖ / (1 + (ω z).re)) K :=
    hw.norm.div (continuousOn_const.add (Complex.continuous_re.comp_continuousOn hw))
      (fun z hz => (hp z hz).ne')
  by_cases h : K.Nonempty
  · obtain ⟨z,hz,hm⟩ := hk.exists_isMaxOn h hc
    exact ⟨_,⟨div_nonneg (norm_nonneg _) (hp z hz).le,(div_lt_one (hp z hz)).mpr (hr z hz)⟩,
      fun _ hy => hm hy⟩
  · exact ⟨0,⟨le_rfl,zero_lt_one⟩,fun z hz => (h ⟨z,hz⟩).elim⟩

private theorem divided_control (hU : IsOpen U) (hV : IsOpen V) (h0 : (0:ℂ) ∈ V)
    (hc : ContinuousOn (fun p : ℂ × ℂ × ℝ => f p.1 p.2.1 p.2.2)
      (U ×ˢ V ×ˢ Icc 0 1))
    (hy : ∀ z ∈ U, ∀ t ∈ Icc (0:ℝ) 1, AnalyticOnNhd ℂ (fun y => f z y t) V)
    (hz : ∀ y ∈ V, ∀ t ∈ Icc (0:ℝ) 1, AnalyticOnNhd ℂ (fun z => f z y t) U)
    (hI : Complex.ofReal '' Icc (0:ℝ) d ⊆ V) (hd : 0 < d)
    (hw : AnalyticOnNhd ℂ ω U) (ha : 0 < a) (hb : ∀ z ∈ U, a ≤ (ω z).re)
    (hr : ∀ z ∈ U, ‖ω z‖ < 1 + (ω z).re)
    {S : Set ℂ} (ho : IsOpen S) (hk : IsCompact (closure S)) (hs : closure S ⊆ U) :
    ∃ B W q, ScalarControl S ω (fun z x t => divided f z x t) d a B W q := by
  have hsu : S ⊆ U := subset_closure.trans hs
  have hw' := hw.continuousOn.mono hs
  obtain ⟨q,hq,hrq⟩ := scalar_ratio hk hw' (fun z h => hr z (hs h))
  obtain ⟨W,hW⟩ := hk.exists_bound_of_continuousOn hw'
  have hvc (x : ℝ) (hx : x ∈ Icc 0 d) : (x:ℂ) ∈ V := hI ⟨x,hx,rfl⟩
  have hdc : ContinuousOn (fun p : ℂ × ℝ × ℝ => divided f p.1 p.2.1 p.2.2)
      (closure S ×ˢ Icc 0 d ×ˢ Icc 0 1) := by
    have ht : Continuous (fun p : ℂ × ℝ × ℝ => (p.1,(p.2.1:ℂ),p.2.2)) := by fun_prop
    exact (divided_joint hU hV h0 hc hy).comp ht.continuousOn
      (fun _ hp => ⟨hs hp.1,hvc _ hp.2.1,hp.2.2⟩)
  obtain ⟨B,hB⟩ := (hk.prod (isCompact_Icc.prod isCompact_Icc)).exists_bound_of_continuousOn hdc
  refine ⟨max B 0,W,q,ho,hd.le,ha,le_max_right _ _,hq,hw.mono hsu,fun z h => hb z (hsu h),
    fun z h => hW z (subset_closure h),fun z h => hrq z (subset_closure h),?_,?_,?_⟩
  · intro z h
    exact hdc.comp (continuousOn_const.prodMk continuousOn_id) (fun _ ht => ⟨subset_closure h,ht⟩)
  · intro x hx t ht
    exact (divided_analytic hU hV h0 hc hy hz x (hvc _ hx) t (Ioc_subset_Icc_self ht)).mono hsu
  · intro z h x hx t ht
    exact (hB (z,x,t) ⟨subset_closure h,hx,ht⟩).trans (le_max_left _ _)

/-- `lem:flat`, zeroth row of `eq:volterra`. After restricting the
scale domain around the full real segment the raw first kernel admits
a uniformly bounded solution normalized at zero. -/
theorem scalar_raw (hU : IsOpen U) (hV : IsOpen V) (h0 : (0:ℂ) ∈ V)
    (hc : ContinuousOn (fun p : ℂ × ℂ × ℝ => f p.1 p.2.1 p.2.2)
      (U ×ˢ V ×ˢ Icc 0 1))
    (hy : ∀ z ∈ U, ∀ t ∈ Icc (0:ℝ) 1, AnalyticOnNhd ℂ (fun y => f z y t) V)
    (hz : ∀ y ∈ V, ∀ t ∈ Icc (0:ℝ) 1, AnalyticOnNhd ℂ (fun z => f z y t) U)
    (hI : Complex.ofReal '' Icc (0:ℝ) d ⊆ V) (hd : 0 < d) (hi : scales L ⊆ U)
    (h₀ : ∀ z ∈ U, ∀ t ∈ Icc (0:ℝ) 1, f z 0 t = ω z)
    (hw : AnalyticOnNhd ℂ ω U) (ha : 0 < a) (hb : ∀ z ∈ U, a ≤ (ω z).re)
    (hr : ∀ z ∈ U, ‖ω z‖ < 1 + (ω z).re) :
    ∃ U' : Set ℂ, IsOpen U' ∧ scales L ⊆ U' ∧ U' ⊆ U ∧
    ∃ (w : ℂ → ℝ → ℂ) (C : ℝ), 0 < C ∧
      (∀ z ∈ U', Continuous (w z)) ∧ (∀ z ∈ U', w z 0 = 1) ∧
      (∀ z ∈ U', ∀ x ∈ Icc 0 d, ‖w z x‖ ≤ C) ∧
      (∀ x ∈ Icc 0 d, AnalyticOnNhd ℂ (fun z => w z x) U') ∧
      (∀ z ∈ U', (ω z).im = 0 →
        (∀ x ∈ Icc 0 d, ∀ t ∈ Icc (0:ℝ) 1, (f z x t).im = 0) →
        ∀ x ∈ Icc 0 d, (w z x).im = 0) ∧
      (∀ z ∈ U', ∀ x ∈ Icc 0 d, w z x = ∫ t in (0:ℝ)..1,
        (t:ℂ)^(ω z-1) * f z x t * w z (t*x)) := by
  obtain ⟨S,ho,hi',hk,hs⟩ := shrink_scales hU hi
  have hsu : S ⊆ U := subset_closure.trans hs
  obtain ⟨B,W,q,h⟩ := divided_control hU hV h0 hc hy hz hI hd hw ha hb hr ho hk hs
  obtain ⟨w,C,hC,hc',h0',hB,hA,hR,hE⟩ := scalar_family h
  refine ⟨S,ho,hi',hsu,w,C,hC,hc',h0',hB,hA,?_,?_⟩
  · intro z hzu hw' hf
    apply hR z hzu hw'
    intro x hx t ht
    have ht' := Ioc_subset_Icc_self ht
    exact divided_real hd (hy _ (hsu hzu) t ht' 0 h0) (fun y h => hf y h t ht') x hx
  · intro z hzu x hx
    apply (hE z hzu x hx).trans
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hn := recover_divided f z x t
    rw [h₀ z (hsu hzu) t ht] at hn
    dsimp only [normalized]
    rw [hn]

end CLRT.Volterra
