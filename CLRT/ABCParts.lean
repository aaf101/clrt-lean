module

public import CLRT.ABCRegular
public import CLRT.LossTailBound
public import CLRT.ABCTailAnalytic
public import CLRT.GainTail
import Mathlib.Tactic.FunProp

/-! The five actual integrals for `eq:ABC` with positive weights
on the retained sets of `lem:singularity`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory CLRT.FirstOrder CLRT.AngularMixture
namespace CLRT.ABC

variable {C : Coordinates} {n : ℕ} {α : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}
    {ψ : Test (Columns (n+2))} {V : Set ℂ} {s f : ℂ → ℂ} {K : ℂ → ℝ → ℝ → ℂ}
    {v b ν M N L r B δ P₀ R t σ : ℝ}

/-- The gain after integrating out the lag. The retained weight is
the test's power improvement divided by the angle. -/
def gainPart (hf : Rates.feasible C n hα ψ) (hv : v < 1) (δ : ℝ) (hR : 0 < R)
    (s : ℂ → ℂ) (ν : ℝ) (K : ℂ → ℝ → ℝ → ℂ) :
    Part ((Fin (n+2) → ℝ) × ℝ) where
  μ := gainLaw (n+2) v
  F := gainSide ψ (clrtLevel n hα).1 s K
  W := gainFactor ψ (clrtLevel n hα).1
  keep := gainKeep (n+2) v δ R
  T p := asTerm s (fun z => 1-1/z) ν K (Q p.1) p.2
  measurable := by
    have hq : Measurable (fun p : (Fin (n+2) → ℝ) × ℝ => Q p.1) := by
      unfold Q colSq
      fun_prop
    exact (measurable_snd measurableSet_Ioc).inter ((measurableSet_le measurable_const hq).inter
      (measurableSet_le ((measurable_const.mul hq).exp) measurable_snd))
  weight := (signedGain_continuous _ _).measurable.div measurable_snd
  positive p hp := (gainFactor_bounds hf p ⟨hp.1.1,hp.1.2.trans hv.le⟩).1
  formula p hp z := by
    rw [gainSide,asTerm_eq _ _ _ _ (hR.trans_le hp.2.1),mul_assoc]

/-- One of the four loss contributions, including the length of the
gap traced out in the parallel coordinate. -/
def lossPart (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns (n+2)))
    (hv : v < 1) (δ : ℝ) (hR : 0 < R) (s : ℂ → ℂ) (ν : ℝ)
    (K : ℂ → ℝ → ℝ → ℂ) (i : ℕ) (σ : ℝ) : Part (Columns (n+2) × ℝ × ℝ × ℝ) where
  μ := lossLaw (n+2) v
  F := lossSide n hα ψ s K i σ
  W := lossFactor n hα ψ i
  keep := lossKeep n α v δ R i σ
  T p := asTerm s id ν K (lossPhase n α i σ p) p.2.1
  measurable := loss_keep_meas n hα v δ R i σ
  weight := lossFactor_measurable n hα ψ i
  positive p hp := (lossFactor_mem n hα ψ i p ⟨hp.1.1.le,hp.1.2.trans hv.le⟩).1
  formula p hp z := by
    rw [lossSide,asTerm_eq _ _ _ _ (hR.trans_le hp.2.1),mul_assoc]

private theorem profile_analytic (h : Profile V s f ν v b M N K)
    (W P : ℝ) {x : ℝ} (hx : x ∈ Ioc (0:ℝ) v) :
    AnalyticOnNhd ℂ (fun z => (W:ℂ) * (x:ℂ)^(s z) * K z P x) V := by
  intro z hz
  have ha : AnalyticAt ℂ (fun z => (x:ℂ)^(s z)) z :=
    analyticAt_const.cpow (h.analytic_s z hz) (Complex.ofReal_mem_slitPlane.mpr hx.1)
  exact (analyticAt_const.mul ha).mul (h.analytic P x (Ioc_subset_Icc_self hx) z hz)

theorem gain_tails (hf : Rates.feasible C n hα ψ) (hv : v < 1)
    (hδ : 0 < δ) (hR : 0 < R)
    (h : Profile V s (fun z => 1-1/z) ν v b M N K) (ht : (t:ℂ) ∈ V) :
    (gainPart hf hv δ hR s ν K).Tails t := by
  apply Part.tails_of_bound _ (h.opened.mem_nhds ht) _ (h.gain_envelope ht hf hδ hR)
  filter_upwards [gainLaw_mem (n+2) v] with p hp
  exact profile_analytic h (gainFactor ψ (clrtLevel n hα).1 p) (Q p.1) hp

theorem loss_tails (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns (n+2)))
    (hv : v < 1) (hδ : 0 < δ) (hR : 0 < R)
    (h : Profile V s id ν v b M N K) (ht : (t:ℂ) ∈ V)
    (ht' : t ∈ Ioc (0:ℝ) 2) (i : ℕ) (hσ : σ ∈ Icc (-1:ℝ) 1) :
    (lossPart n hα ψ hv δ hR s ν K i σ).Tails t := by
  apply Part.tails_of_bound _ (h.opened.mem_nhds ht) _
    (h.loss_envelope ht ht' n hα ψ i hσ hδ hR)
  filter_upwards [lossLaw_mem (n+2) v] with p hp
  exact profile_analytic h (lossFactor n hα ψ i p) (lossPhase n α i σ p) hp.1

end CLRT.ABC
