module

public import CLRT.ABCAnalyticKernel
import Mathlib.Tactic.FunProp

/-! Regularity of the mixed angular kernel in `eq:ABC`. -/

@[expose] public section
noncomputable section
open Set Metric MeasureTheory CLRT.Volterra
namespace CLRT.ABC

variable {V : Set ℂ} {s F : ℂ → ℂ} {w : ℂ → ℕ → ℝ → ℂ}
  {c L d ν v ε : ℝ}

private theorem mixed_eq (s : ℂ → ℂ) (w : ℂ → ℕ → ℝ → ℂ) (z : ℂ)
    (ν v q y b : ℝ) (hd : 0 < d) :
    mixedJ (s z) z (exponent ν z) (w z) v d q y b =
      ∫ ξ in Ioc (0:ℝ) d, (ξ:ℂ)^(exponent ν z - 1) * innerJ s w z ξ q y b v := by
  rw [mixedJ,intervalIntegral.integral_of_le hd.le]
  rfl

private theorem exp_lower {z : ℂ} (h : 0 < (exponent ν z).re) :
    -1 < (exponent ν z - 1).re := by
  rw [Complex.sub_re,Complex.one_re,neg_lt_sub_iff_lt_add,lt_add_iff_pos_right]
  exact h

/-- `eq:ABC`. For every data point the mixed kernel is holomorphic
in the scale throughout the common solution domain. -/
theorem mixedJ_analytic (h : Branch V s c L) (hw : Solution V F s w c d ν ε)
    (hv : 0 < v) (he : v*(1+Real.exp ε) < 1) (hd : 0 < d)
    (ho : ∀ z ∈ V, 0 < (exponent ν z).re) (q y b : ℝ) :
    AnalyticOnNhd ℂ (fun z => mixedJ (s z) z (exponent ν z) (w z) v d q y b) V := by
  simp_rw [mixed_eq _ _ _ _ _ _ _ _ hd]
  refine power_analytic (f := fun z ξ => innerJ s w z ξ q y b v)
    (a := fun z => exponent ν z - 1) h.opened
    (fun z hz => (analytic_exponent ν V z hz).sub analyticAt_const)
    (fun _ hz => exp_lower (ho _ hz)) ?_
    (fun _ hx => innerJ_analytic h hw hv he (Ioc_subset_Icc_self hx) q y b) ?_
  · intro z hz
    exact (innerJ_continuous (z := fun _ => z) (ξ := id) h hw hv he
      isCompact_Icc (fun _ _ => hz) (mapsTo_id _) continuousOn_const continuousOn_id
      continuousOn_const continuousOn_const continuousOn_const).mono Ioc_subset_Icc_self
  · intro K hK hsub
    have hc := innerJ_continuous (z := Prod.fst) (ξ := Prod.snd)
      (q := fun _ => q) (y := fun _ => y) (b := fun _ => b) h hw hv he
      (hK.prod isCompact_Icc) (fun _ hp => hsub hp.1) (fun _ hp => hp.2)
      continuousOn_fst continuousOn_snd continuousOn_const continuousOn_const continuousOn_const
    obtain ⟨M,hM⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn hc
    exact ⟨M,fun z hz x hx => hM (z,x) ⟨hz,Ioc_subset_Icc_self hx⟩⟩

/-- `eq:ABC`. The mixed kernel is jointly continuous on compact families
of scales and data. No strict positivity is required of the data. -/
theorem mixedJ_continuousOn {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {D : Set X} {z : X → ℂ} {q y b : X → ℝ}
    (h : Branch V s c L) (hw : Solution V F s w c d ν ε)
    (hv : 0 < v) (he : v*(1+Real.exp ε) < 1) (hd : 0 < d)
    (ho : ∀ z ∈ V, 0 < (exponent ν z).re) (hD : IsCompact D)
    (hV : MapsTo z D V) (hz : ContinuousOn z D)
    (hq : ContinuousOn q D) (hy : ContinuousOn y D) (hb : ContinuousOn b D) :
    ContinuousOn (fun u => mixedJ (s (z u)) (z u) (exponent ν (z u)) (w (z u))
      v d (q u) (y u) (b u)) D := by
  let f := fun u ξ => innerJ s w (z u) ξ (q u) (y u) (b u) v
  have hp : MapsTo Prod.fst (D ×ˢ Icc (0:ℝ) d) D := fun _ hu => hu.1
  have hc : ContinuousOn (Function.uncurry f) (D ×ˢ Icc (0:ℝ) d) :=
    innerJ_continuous h hw hv he (hD.prod isCompact_Icc)
      (hV.comp hp) (fun _ hu => hu.2) (hz.comp continuousOn_fst hp) continuousOn_snd
      (hq.comp continuousOn_fst hp) (hy.comp continuousOn_fst hp) (hb.comp continuousOn_fst hp)
  obtain ⟨M,hM⟩ := (hD.prod isCompact_Icc).exists_bound_of_continuousOn hc
  simp_rw [mixed_eq _ _ _ _ _ _ _ _ hd]
  exact power_continuousOn (a := fun u => exponent ν (z u) - 1) (f := f) hD
    (((analytic_exponent ν V).continuousOn.comp hz hV).sub continuousOn_const)
    (fun _ hu => exp_lower (ho _ (hV hu))) (hc.mono (Set.prod_mono Subset.rfl Ioc_subset_Icc_self))
    ⟨M,fun z hz x hx => hM (z,x) ⟨hz,Ioc_subset_Icc_self hx⟩⟩

/-- `eq:ABC`. At each fixed scale the data dependence is continuous,
including the faces of the nonnegative octant. -/
theorem mixedJ_continuous (h : Branch V s c L) (hw : Solution V F s w c d ν ε)
    (hv : 0 < v) (he : v*(1+Real.exp ε) < 1) (hd : 0 < d)
    (ho : ∀ z ∈ V, 0 < (exponent ν z).re) {z : ℂ} (hz : z ∈ V) :
    Continuous (fun p : ℝ × ℝ × ℝ =>
      mixedJ (s z) z (exponent ν z) (w z) v d p.1 p.2.1 p.2.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have hc := mixedJ_continuousOn (X := ℝ × ℝ × ℝ) (z := fun _ => z) (q := Prod.fst)
    (y := fun t => t.2.1) (b := fun t => t.2.2) h hw hv he hd ho (isCompact_closedBall p 1)
    (fun _ _ => hz) continuousOn_const continuousOn_fst (by fun_prop) (by fun_prop)
  exact hc.continuousAt (closedBall_mem_nhds p zero_lt_one)

end CLRT.ABC
