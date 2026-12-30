module

public import CLRT.ABCLagAnalytic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Compact bounds for the lag integrals of `eq:ABC`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory CLRT.Volterra
namespace CLRT.ABC

variable {V U : Set ℂ} {s F : ℂ → ℂ} {w : ℂ → ℕ → ℝ → ℂ}
  {c L ν ε D v x : ℝ} {f G : ℂ → ℂ}

private theorem small_bound (K : Set ((ℂ × ℝ) × ℝ))
    (hK : IsCompact K) (hd : 0 < D)
    (hω : ∀ p ∈ K, 0 < (exponent ν p.1.1).re)
    (h : ContinuousOn (fun t : ((ℂ × ℝ) × ℝ) × ℝ =>
      A s w t.1.1.1 t.2 t.1.2 * G (t.1.1.1-t.2) * Complex.exp (f (t.1.1.1-t.2)*t.1.1.2))
      (K ×ˢ Icc (0:ℝ) D)) :
    ContinuousOn (fun p : (ℂ × ℝ) × ℝ => lag s w ν D f G p.1.1 p.1.2 p.2) K := by
  obtain ⟨M,hM⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn h
  have h₁ (p) (hp : p ∈ K) : -1 < (exponent ν p.1.1-1).re := by
    rw [Complex.sub_re,Complex.one_re]
    linarith [hω p hp]
  simp_rw [lag_eq s w ν hd]
  exact power_continuousOn (a := fun p : (ℂ × ℝ) × ℝ => exponent ν p.1.1-1)
    (f := fun p ξ => A s w p.1.1 ξ p.2 * G (p.1.1-ξ) * Complex.exp (f (p.1.1-ξ)*p.1.2))
    hK (by unfold exponent; fun_prop) h₁
    (h.mono (Set.prod_mono Subset.rfl Ioc_subset_Icc_self))
    ⟨M,fun p hp ξ hξ => hM (p,ξ) ⟨hp,Ioc_subset_Icc_self hξ⟩⟩

theorem lag_continuous_lag (h : LagBranch V s c L) (hw : Solution V F s w c D ν ε)
    (hd : 0 < D) (hν : 0 < ν) (hv : 0 < v) (he : v*(1+Real.exp ε) < 1)
    (hu : IsCompact U) (hi : U ⊆ V) (hr : ∀ z ∈ U, D < z.re)
    (hf : AnalyticOnNhd ℂ f {z | 0 < z.re}) (hG : AnalyticOnNhd ℂ G {z | 0 < z.re})
    (B : ℝ) :
    ContinuousOn (fun p : (ℂ × ℝ) × ℝ => lag s w ν D f G p.1.1 p.1.2 p.2)
      ((U ×ˢ Icc (0:ℝ) B) ×ˢ Icc (0:ℝ) v) := by
  let K := (U ×ˢ Icc (0:ℝ) B) ×ˢ Icc (0:ℝ) v
  have hK : IsCompact K := (hu.prod isCompact_Icc).prod isCompact_Icc
  have hc := lag_base_cont_lag (W := K ×ˢ Icc (0:ℝ) D)
    (z := fun p => p.1.1.1) (P := fun p => p.1.1.2) (x := fun p => p.1.2) (ξ := Prod.snd)
    h hw hv he hf hG (by fun_prop) (by fun_prop) (by fun_prop) continuousOn_snd
    (fun _ hp => hi hp.1.1.1) (fun _ hp => hr _ hp.1.1.1) (fun _ hp => hp.1.2) (fun _ hp => hp.2)
  exact small_bound K hK hd (fun _ hp => exponent_pos hν (hd.trans (hr _ hp.1.1))) hc

theorem lag_continuous (h : Branch V s c L) (hw : Solution V F s w c D ν ε)
    (hd : 0 < D) (hν : 0 < ν) (hv : 0 < v) (he : v*(1+Real.exp ε) < 1)
    (hu : IsCompact U) (hi : U ⊆ V) (hr : ∀ z ∈ U, D < z.re)
    (hf : AnalyticOnNhd ℂ f {z | 0 < z.re}) (hG : AnalyticOnNhd ℂ G {z | 0 < z.re})
    (B : ℝ) :
    ContinuousOn (fun p : (ℂ × ℝ) × ℝ => lag s w ν D f G p.1.1 p.1.2 p.2)
      ((U ×ˢ Icc (0:ℝ) B) ×ˢ Icc (0:ℝ) v) :=
  lag_continuous_lag (Or.inl h) hw hd hν hv he hu hi hr hf hG B

theorem lag_bounded_lag (h : LagBranch V s c L) (hw : Solution V F s w c D ν ε)
    (hd : 0 < D) (hν : 0 < ν) (hv : 0 < v) (he : v*(1+Real.exp ε) < 1)
    (hu : IsCompact U) (hi : U ⊆ V) (hr : ∀ z ∈ U, D < z.re)
    (hf : AnalyticOnNhd ℂ f {z | 0 < z.re}) (hG : AnalyticOnNhd ℂ G {z | 0 < z.re})
    (B : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ z ∈ U, ∀ P ∈ Icc (0:ℝ) B, ∀ x ∈ Icc (0:ℝ) v,
      ‖lag s w ν D f G z P x‖ ≤ M := by
  obtain ⟨M,hM⟩ := ((hu.prod isCompact_Icc).prod isCompact_Icc).exists_bound_of_continuousOn
    (lag_continuous_lag h hw hd hν hv he hu hi hr hf hG B)
  exact ⟨max 1 M, zero_lt_one.trans_le (le_max_left _ _),
    fun z hz P hP x hx => (hM ((z,P),x) ⟨⟨hz,hP⟩,hx⟩).trans (le_max_right _ _)⟩

theorem lag_bounded (h : Branch V s c L) (hw : Solution V F s w c D ν ε)
    (hd : 0 < D) (hν : 0 < ν) (hv : 0 < v) (he : v*(1+Real.exp ε) < 1)
    (hu : IsCompact U) (hi : U ⊆ V) (hr : ∀ z ∈ U, D < z.re)
    (hf : AnalyticOnNhd ℂ f {z | 0 < z.re}) (hG : AnalyticOnNhd ℂ G {z | 0 < z.re})
    (B : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ z ∈ U, ∀ P ∈ Icc (0:ℝ) B, ∀ x ∈ Icc (0:ℝ) v,
      ‖lag s w ν D f G z P x‖ ≤ M :=
  lag_bounded_lag (Or.inl h) hw hd hν hv he hu hi hr hf hG B

theorem phase_H_analytic : AnalyticOnNhd ℂ (fun z : ℂ => 1-1/z) {z | 0 < z.re} := by
  intro z hz
  have hn : z ≠ 0 := by
    change 0 < z.re at hz
    exact fun he => by simp [he] at hz
  exact analyticAt_const.sub (analyticAt_const.div analyticAt_id hn)

theorem prefactor_H_analytic (k : ℕ) : AnalyticOnNhd ℂ
    (fun z : ℂ => (2 * (Real.pi:ℂ) * z) ^ (-((k:ℂ)/2))) {z | 0 < z.re} := by
  intro z hz
  refine (analyticAt_const.mul analyticAt_id).cpow analyticAt_const
    (Complex.mem_slitPlane_iff.mpr (Or.inl ?_))
  change 0 < (2 * (Real.pi:ℂ) * z).re
  rw [← Complex.ofReal_ofNat 2,← Complex.ofReal_mul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact mul_pos (by positivity) hz

/-- `eq:ABC`. The gain integral is analytic also at bounded P, including zero. -/
theorem H_analytic_lag (h : LagBranch V s c L) (hw : Solution V F s w c D ν ε)
    (hd : 0 < D) (hν : 0 < ν) (hv : 0 < v) (he : v*(1+Real.exp ε) < 1)
    (hr : ∀ z ∈ V, D < z.re) (k : ℕ) (P : ℝ) (hx : x ∈ Icc (0:ℝ) v) :
    AnalyticOnNhd ℂ (fun z => H s w ν D z k P x) V :=
  lag_analytic_lag h hw hd hν hv he hr phase_H_analytic (prefactor_H_analytic k) P hx

theorem H_analytic (h : Branch V s c L) (hw : Solution V F s w c D ν ε)
    (hd : 0 < D) (hν : 0 < ν) (hv : 0 < v) (he : v*(1+Real.exp ε) < 1)
    (hr : ∀ z ∈ V, D < z.re) (k : ℕ) (P : ℝ) (hx : x ∈ Icc (0:ℝ) v) :
    AnalyticOnNhd ℂ (fun z => H s w ν D z k P x) V :=
  H_analytic_lag (Or.inl h) hw hd hν hv he hr k P hx

/-- `eq:ABC`. Analyticity of each conditional loss integral. -/
theorem Ji_analytic_lag (h : LagBranch V s c L) (hw : Solution V F s w c D ν ε)
    (hd : 0 < D) (hν : 0 < ν) (hv : 0 < v) (he : v*(1+Real.exp ε) < 1)
    (hr : ∀ z ∈ V, D < z.re) (i : ℕ) (P : ℝ) (hx : x ∈ Icc (0:ℝ) v) :
    AnalyticOnNhd ℂ (fun z => Ji s w ν D z i P x) V :=
  lag_analytic_lag (f := id) (G := fun z => z^i) h hw hd hν hv he hr
    (fun _ _ => analyticAt_id) (fun _ _ => analyticAt_id.pow i) P hx

theorem Ji_analytic (h : Branch V s c L) (hw : Solution V F s w c D ν ε)
    (hd : 0 < D) (hν : 0 < ν) (hv : 0 < v) (he : v*(1+Real.exp ε) < 1)
    (hr : ∀ z ∈ V, D < z.re) (i : ℕ) (P : ℝ) (hx : x ∈ Icc (0:ℝ) v) :
    AnalyticOnNhd ℂ (fun z => Ji s w ν D z i P x) V :=
  Ji_analytic_lag (Or.inl h) hw hd hν hv he hr i P hx

theorem H_bounded_lag (h : LagBranch V s c L) (hw : Solution V F s w c D ν ε)
    (hd : 0 < D) (hν : 0 < ν) (hv : 0 < v) (he : v*(1+Real.exp ε) < 1)
    (hu : IsCompact U) (hi : U ⊆ V) (hr : ∀ z ∈ U, D < z.re) (k : ℕ) (B : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ z ∈ U, ∀ P ∈ Icc (0:ℝ) B, ∀ x ∈ Icc (0:ℝ) v,
      ‖H s w ν D z k P x‖ ≤ M :=
  lag_bounded_lag h hw hd hν hv he hu hi hr phase_H_analytic (prefactor_H_analytic k) B

theorem H_bounded (h : Branch V s c L) (hw : Solution V F s w c D ν ε)
    (hd : 0 < D) (hν : 0 < ν) (hv : 0 < v) (he : v*(1+Real.exp ε) < 1)
    (hu : IsCompact U) (hi : U ⊆ V) (hr : ∀ z ∈ U, D < z.re) (k : ℕ) (B : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ z ∈ U, ∀ P ∈ Icc (0:ℝ) B, ∀ x ∈ Icc (0:ℝ) v,
      ‖H s w ν D z k P x‖ ≤ M :=
  H_bounded_lag (Or.inl h) hw hd hν hv he hu hi hr k B

theorem Ji_bounded_lag (h : LagBranch V s c L) (hw : Solution V F s w c D ν ε)
    (hd : 0 < D) (hν : 0 < ν) (hv : 0 < v) (he : v*(1+Real.exp ε) < 1)
    (hu : IsCompact U) (hi : U ⊆ V) (hr : ∀ z ∈ U, D < z.re) (i : ℕ) (B : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ z ∈ U, ∀ P ∈ Icc (0:ℝ) B, ∀ x ∈ Icc (0:ℝ) v,
      ‖Ji s w ν D z i P x‖ ≤ M :=
  lag_bounded_lag (f := id) (G := fun z => z^i) h hw hd hν hv he hu hi hr
    (fun _ _ => analyticAt_id) (fun _ _ => analyticAt_id.pow i) B

theorem Ji_bounded (h : Branch V s c L) (hw : Solution V F s w c D ν ε)
    (hd : 0 < D) (hν : 0 < ν) (hv : 0 < v) (he : v*(1+Real.exp ε) < 1)
    (hu : IsCompact U) (hi : U ⊆ V) (hr : ∀ z ∈ U, D < z.re) (i : ℕ) (B : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ z ∈ U, ∀ P ∈ Icc (0:ℝ) B, ∀ x ∈ Icc (0:ℝ) v,
      ‖Ji s w ν D z i P x‖ ≤ M :=
  Ji_bounded_lag (Or.inl h) hw hd hν hv he hu hi hr i B

end CLRT.ABC
