module

public import CLRT.ABCLagStrip
public import CLRT.LagBranch
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Holomorphy and compact bounds for the lag integrals of `eq:ABC`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory CLRT.Volterra
namespace CLRT.ABC

variable {V U : Set ℂ} {s F : ℂ → ℂ} {w : ℂ → ℕ → ℝ → ℂ}
  {c L ν ε D v x : ℝ} {f G : ℂ → ℂ}

/-- The common angular integral for both choices of exponential phase. -/
def lag (s : ℂ → ℂ) (w : ℂ → ℕ → ℝ → ℂ) (ν D : ℝ) (f G : ℂ → ℂ) (z : ℂ) (P x : ℝ) :=
  ∫ ξ in (0:ℝ)..D, (ξ:ℂ)^(exponent ν z - 1) * A s w z ξ x * G (z-ξ) *
    Complex.exp (f (z-ξ)*P)

theorem exponent_pos {z : ℂ} (hν : 0 < ν) (hz : 0 < z.re) : 0 < (exponent ν z).re := by
  simp only [exponent,Complex.div_ofNat_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero]
  positivity

private theorem exp_range {z : ℂ} (hν : 0 < ν) (hz : 0 < z.re) :
    -1 < (exponent ν z-1).re := by
  rw [Complex.sub_re,Complex.one_re]
  linarith [exponent_pos hν hz]

theorem lag_eq (s : ℂ → ℂ) (w : ℂ → ℕ → ℝ → ℂ) (ν : ℝ) (hd : 0 < D)
    (f G : ℂ → ℂ) (z : ℂ) (P x : ℝ) :
    lag s w ν D f G z P x =
      ∫ ξ in Ioc (0:ℝ) D, (ξ:ℂ)^(exponent ν z-1) *
        (A s w z ξ x * G (z-ξ) * Complex.exp (f (z-ξ)*P)) := by
  simp only [lag,intervalIntegral.integral_of_le hd.le,mul_assoc]

theorem lag_shift {z : ℂ} {ξ : ℝ} (hz : D < z.re) (hξ : ξ ∈ Icc 0 D) :
    0 < (z-ξ).re := by
  rw [Complex.sub_re,Complex.ofReal_re]
  exact sub_pos.mpr (hξ.2.trans_lt hz)

theorem lag_base_cont_lag {X : Type*} [TopologicalSpace X] {W : Set X}
    (h : LagBranch V s c L) (hw : Solution V F s w c D ν ε)
    (hv : 0 < v) (he : v*(1+Real.exp ε) < 1)
    (hf : AnalyticOnNhd ℂ f {z | 0 < z.re}) (hG : AnalyticOnNhd ℂ G {z | 0 < z.re})
    {z : X → ℂ} {P x ξ : X → ℝ} (hz : ContinuousOn z W) (hP : ContinuousOn P W)
    (hx : ContinuousOn x W) (hξ : ContinuousOn ξ W)
    (hz' : MapsTo z W V) (hr : ∀ t ∈ W, D < (z t).re)
    (hx' : MapsTo x W (Icc 0 v)) (hξ' : MapsTo ξ W (Icc 0 D)) :
    ContinuousOn (fun t => A s w (z t) (ξ t) (x t) * G (z t-ξ t) *
      Complex.exp (f (z t-ξ t)*P t)) W := by
  have hA := (LagBranch.A_continuous h hw hv he).comp ((hz.prodMk hξ).prodMk hx)
    (fun _ ht => ⟨⟨hz' ht,hξ' ht⟩,hx' ht⟩)
  have hc := hz.sub (Complex.continuous_ofReal.comp_continuousOn hξ)
  have hi : MapsTo (fun t => z t-ξ t) W {z | 0 < z.re} :=
    fun t ht => lag_shift (hr t ht) (hξ' ht)
  exact (hA.mul (hG.continuousOn.comp hc hi)).mul (Complex.continuous_exp.comp_continuousOn
    ((hf.continuousOn.comp hc hi).mul (Complex.continuous_ofReal.comp_continuousOn hP)))

theorem lag_base_cont {X : Type*} [TopologicalSpace X] {W : Set X}
    (h : Branch V s c L) (hw : Solution V F s w c D ν ε)
    (hv : 0 < v) (he : v*(1+Real.exp ε) < 1)
    (hf : AnalyticOnNhd ℂ f {z | 0 < z.re}) (hG : AnalyticOnNhd ℂ G {z | 0 < z.re})
    {z : X → ℂ} {P x ξ : X → ℝ} (hz : ContinuousOn z W) (hP : ContinuousOn P W)
    (hx : ContinuousOn x W) (hξ : ContinuousOn ξ W)
    (hz' : MapsTo z W V) (hr : ∀ t ∈ W, D < (z t).re)
    (hx' : MapsTo x W (Icc 0 v)) (hξ' : MapsTo ξ W (Icc 0 D)) :
    ContinuousOn (fun t => A s w (z t) (ξ t) (x t) * G (z t-ξ t) *
      Complex.exp (f (z t-ξ t)*P t)) W :=
  lag_base_cont_lag (Or.inl h) hw hv he hf hG hz hP hx hξ hz' hr hx' hξ'

theorem lag_analytic_lag (h : LagBranch V s c L) (hw : Solution V F s w c D ν ε)
    (hd : 0 < D) (hν : 0 < ν) (hv : 0 < v) (he : v*(1+Real.exp ε) < 1)
    (hr : ∀ z ∈ V, D < z.re)
    (hf : AnalyticOnNhd ℂ f {z | 0 < z.re}) (hG : AnalyticOnNhd ℂ G {z | 0 < z.re})
    (P : ℝ) (hx : x ∈ Icc (0:ℝ) v) :
    AnalyticOnNhd ℂ (fun z => lag s w ν D f G z P x) V := by
  simp_rw [lag_eq s w ν hd]
  refine power_analytic (f := fun z ξ => A s w z ξ x * G (z-ξ) * Complex.exp (f (z-ξ)*P))
    (a := fun z => exponent ν z-1) h.opened
    (fun z hz => (analytic_exponent ν V z hz).sub analyticAt_const)
    (fun z hz => exp_range hν (hd.trans (hr z hz))) ?_ ?_ ?_
  · intro z hz
    exact lag_base_cont_lag h hw hv he hf hG continuousOn_const continuousOn_const
      continuousOn_const continuousOn_id (fun _ _ => hz) (fun _ _ => hr z hz)
      (fun _ _ => hx) (fun _ hp => Ioc_subset_Icc_self hp)
  · intro ξ hξ z hz
    have hi := lag_shift (hr z hz) (Ioc_subset_Icc_self hξ)
    have ha : AnalyticAt ℂ (fun y => y-(ξ:ℂ)) z := analyticAt_id.sub analyticAt_const
    exact ((LagBranch.A_analytic h hw hv he (Ioc_subset_Icc_self hξ) hx z hz).mul
      ((hG _ hi).comp (f := fun y => y-(ξ:ℂ)) ha)).mul (((hf _ hi).comp (f := fun y => y-(ξ:ℂ)) ha).mul analyticAt_const).cexp
  · intro K hK hsub
    have hc := lag_base_cont_lag (W := K ×ˢ Icc (0:ℝ) D) (z := Prod.fst) (ξ := Prod.snd)
      (P := fun _ => P) (x := fun _ => x) h hw hv he hf hG
      continuousOn_fst continuousOn_const continuousOn_const continuousOn_snd
      (fun _ hp => hsub hp.1) (fun _ hp => hr _ (hsub hp.1)) (fun _ _ => hx) (fun _ hp => hp.2)
    obtain ⟨B,hB⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn hc
    exact ⟨B,fun z hz ξ hξ => hB (z,ξ) ⟨hz,Ioc_subset_Icc_self hξ⟩⟩

theorem lag_analytic (h : Branch V s c L) (hw : Solution V F s w c D ν ε)
    (hd : 0 < D) (hν : 0 < ν) (hv : 0 < v) (he : v*(1+Real.exp ε) < 1)
    (hr : ∀ z ∈ V, D < z.re)
    (hf : AnalyticOnNhd ℂ f {z | 0 < z.re}) (hG : AnalyticOnNhd ℂ G {z | 0 < z.re})
    (P : ℝ) (hx : x ∈ Icc (0:ℝ) v) :
    AnalyticOnNhd ℂ (fun z => lag s w ν D f G z P x) V :=
  lag_analytic_lag (Or.inl h) hw hd hν hv he hr hf hG P hx

end CLRT.ABC
