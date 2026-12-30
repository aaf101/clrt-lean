module

public import CLRT.VolterraDividedLimit
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic.FunProp

/-!
# Regularity of the first Volterra kernel after division by x

Joint continuity, holomorphy in the parameter and reality on the real
axis survive passage to the continuous divided difference.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
namespace CLRT.Volterra

variable {U V : Set ℂ} {f : ℂ → ℂ → ℝ → ℂ}

/-- `lem:flat`. The slope including its derivative value at zero is
jointly continuous in all three arguments. -/
theorem divided_joint (hU : IsOpen U) (hV : IsOpen V) (h0 : (0:ℂ) ∈ V)
    (hc : ContinuousOn (fun p : ℂ × ℂ × ℝ => f p.1 p.2.1 p.2.2)
      (U ×ˢ V ×ˢ Icc 0 1))
    (hy : ∀ z ∈ U, ∀ t ∈ Icc (0:ℝ) 1, AnalyticOnNhd ℂ (fun y => f z y t) V) :
    ContinuousOn (fun p : ℂ × ℂ × ℝ => divided f p.1 p.2.1 p.2.2) (U ×ˢ V ×ˢ Icc 0 1) := by
  rintro ⟨z,y,t⟩ hp
  have hz : z ∈ U := hp.1
  have ht : t ∈ Icc (0:ℝ) 1 := hp.2.2
  let S := U ×ˢ V ×ˢ Icc (0:ℝ) 1
  have hv : Tendsto (fun p : ℂ × ℂ × ℝ => p.2.1) (𝓝[S] (z,y,t)) (𝓝 y) :=
    (continuous_fst.comp continuous_snd).continuousWithinAt
  by_cases hn : y = 0
  · subst y
    obtain ⟨r,hr,hr'⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hz)
    have hu := divided_limit hV h0 hc hy (isCompact_closedBall _ _) hr' hv
    have hzero := divided_zero_continuous hV h0 hc hy (isCompact_closedBall _ _) hr'
    have htend : Tendsto (fun p : ℂ × ℂ × ℝ => (p.1,p.2.2)) (𝓝[S] (z,0,t))
        (𝓝[closedBall z r ×ˢ Icc 0 1] (z,t)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨(continuous_fst.prodMk
        (continuous_snd.comp continuous_snd)).continuousWithinAt,?_⟩
      have hf : Tendsto Prod.fst (𝓝[S] (z,0,t)) (𝓝 z) := continuous_fst.continuousWithinAt
      filter_upwards [hf.eventually (closedBall_mem_nhds z hr),eventually_mem_nhdsWithin] with q hq hs
      exact ⟨hq,hs.2.2⟩
    exact hu.tendsto_comp (hzero (z,t) ⟨mem_closedBall_self hr.le,ht⟩) htend
  · have hc₀ : ContinuousOn (fun p : ℂ × ℂ × ℝ => f p.1 0 p.2.2) S :=
      hc.comp (continuousOn_fst.prodMk (continuousOn_const.prodMk
        (continuous_snd.comp continuous_snd).continuousOn)) (fun _ hq => ⟨hq.1,h0,hq.2.2⟩)
    apply (((hc _ hp).sub (hc₀ _ hp)).div hv hn).congr_of_eventuallyEq
    · filter_upwards [hv.eventually (isOpen_ne.mem_nhds hn)] with q hq
      exact divided_nonzero f q.1 q.2.1 q.2.2 hq
    · exact divided_nonzero f z y t hn

/-- `lem:flat`. Holomorphy of H in the cutoff parameter, including
the case y = 0 where H is a derivative in the other argument. -/
theorem divided_analytic (hU : IsOpen U) (hV : IsOpen V) (h0 : (0:ℂ) ∈ V)
    (hc : ContinuousOn (fun p : ℂ × ℂ × ℝ => f p.1 p.2.1 p.2.2)
      (U ×ˢ V ×ˢ Icc 0 1))
    (hy : ∀ z ∈ U, ∀ t ∈ Icc (0:ℝ) 1, AnalyticOnNhd ℂ (fun y => f z y t) V)
    (hz : ∀ y ∈ V, ∀ t ∈ Icc (0:ℝ) 1, AnalyticOnNhd ℂ (fun z => f z y t) U) :
    ∀ y ∈ V, ∀ t ∈ Icc (0:ℝ) 1, AnalyticOnNhd ℂ (fun z => divided f z y t) U := by
  intro y hv t ht
  have h (v : ℂ) (hv : v ∈ V) (hne : v ≠ 0) :
      AnalyticOnNhd ℂ (fun z => divided f z v t) U := by
    simp only [divided_nonzero f _ v _ hne]
    exact fun z hzu => ((hz v hv t ht z hzu).sub (hz 0 h0 t ht z hzu)).div analyticAt_const hne
  by_cases hn : y = 0
  · subst y
    intro z hzu
    obtain ⟨r,hr,hr'⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hzu)
    have htend : Tendsto id (𝓝[≠] (0:ℂ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have hu := divided_limit hV h0 hc hy (isCompact_closedBall _ _) hr' htend
    have hu' : TendstoUniformlyOn (fun v z => divided f z v t)
        (fun z => divided f z 0 t) (𝓝[≠] 0) (ball z r) :=
      (hu.comp (fun z => (z,t))).mono (fun _ hq => ⟨ball_subset_closedBall hq,ht⟩)
    apply DifferentiableOn.analyticAt _ (ball_mem_nhds z hr)
    apply hu'.tendstoLocallyUniformlyOn.differentiableOn _ isOpen_ball
    filter_upwards [eventually_mem_nhdsWithin,htend.eventually (hV.mem_nhds h0)] with v hn hv
    exact (h v hv hn).differentiableOn.mono (ball_subset_closedBall.trans hr')
  · exact h y hv hn

/-- `lem:flat`. Real data on a nondegenerate real interval imply a
real slope up to and including the derivative at the left endpoint. -/
theorem divided_real {z : ℂ} {d t : ℝ} (hd : 0 < d)
    (ha : AnalyticAt ℂ (fun y => f z y t) 0)
    (hr : ∀ x ∈ Icc (0:ℝ) d, (f z x t).im = 0)
    (x : ℝ) (hx : x ∈ Icc (0:ℝ) d) : (divided f z x t).im = 0 := by
  have hr₀ : (f z 0 t).im = 0 := by simpa only [Complex.ofReal_zero] using hr 0 ⟨le_rfl,hd.le⟩
  have h (x : ℝ) (hx : x ∈ Ioc 0 d) : (divided f z x t).im = 0 := by
    rw [divided_nonzero _ _ _ _ (Complex.ofReal_ne_zero.mpr hx.1.ne'),Complex.div_im,
      Complex.sub_im,hr x (Ioc_subset_Icc_self hx),hr₀,Complex.ofReal_im]
    simp
  rcases hx.1.eq_or_lt with he|hp
  · subst x
    rw [Complex.ofReal_zero]
    have hc : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have ht := (continuousAt_dslope_same.mpr ha.differentiableAt).tendsto.comp hc
    exact (isClosed_eq Complex.continuous_im continuous_const).mem_of_tendsto ht
      (Eventually.mono (Ioc_mem_nhdsGT hd) h)
  · exact h x ⟨hp,hx.2⟩

end CLRT.Volterra
