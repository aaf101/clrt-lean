module

public import CLRT.CriticalMake
public import CLRT.CriticalGain
import Mathlib.Tactic.FunProp

/-! Positive gain weights on the endpoint and interior paths in `eq:ABC`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory CLRT.ABC CLRT.FirstOrder CLRT.AngularMixture
namespace CLRT.Critical

variable {C : Coordinates} {n : ℕ} {α : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}
  {ψ : Test (Columns (n+2))} {v η R δ N : ℝ}

theorem gainCut_large {P x : ℝ} (hx : x ∈ Ioc (gainCut v η R P) v) : R ≤ P := by
  by_contra! h
  exact hx.2.not_gt (by simpa [gainCut,h] using hx.1)

/-- `sec:rapid`. At the zero angle the gain weight takes its derivative
value, while the interior uses the normalized gain. -/
def gainLayout (hf : Rates.feasible C n hα ψ) (hv : v ∈ Ioo (0:ℝ) 1)
    (hη : 0 < η) (hR : 0 < R) (hcut : Real.exp (-η*R) ≤ v) :
    Layout (Fin (n+2) → ℝ) v := by
  have hq : Measurable (Q (k := n+2)) := by unfold Q colSq; fun_prop
  have hm : Measurable (fun p : Fin (n+2) → ℝ => gainCut v η R (Q p)) := by
    unfold gainCut
    exact Measurable.ite (measurableSet_lt hq measurable_const) measurable_const
      ((measurable_const.mul hq).exp)
  exact {
    μ := volume
    finite := inferInstance
    P := fun p _ => Q p
    W := edgeRatio ψ (clrtLevel n hα).1
    d := fun p => gainCut v η R (Q p)
    B := {p | R ≤ Q p}
    J := {p | p.2 ∈ Ioc (gainCut v η R (Q p.1)) v}
    cut := fun p => gainCut_mem hv.1 hη hcut (Q p)
    outside := fun p hp => ite_eq_left (show Q p < R from not_le.mp hp)
    measurable_d := hm
    measurable_B := measurableSet_le measurable_const hq
    measurable_J := (measurableSet_lt (hm.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
    paths := ae_of_all _ fun _ _ => Iff.rfl
    weight := edgeRatio_measurable hf
    positive_W := fun p _ => (edgeRatio_mem hf p ⟨le_rfl,zero_le_one⟩).1
    positive_L := fun p hp => (edgeRatio_mem hf p.1
      ⟨((gainCut_mem hv.1 hη hcut (Q p.1)).1.trans hp.1).le,hp.2.trans hv.2.le⟩).1
    positive_P := fun _ hp => hR.trans_le hp
    positive_Q := fun _ hp => hR.trans_le (gainCut_large hp) }

/-- Every retained gain path falls within the angular and radial ranges
of the common thresholds for `lem:singularity`. -/
theorem gainLayout_large (hf : Rates.feasible C n hα ψ) (hv : v ∈ Ioo (0:ℝ) 1)
    (hη : 0 < η) (hR : 0 < R) (hcut : Real.exp (-η*R) ≤ v)
    (hN : N ≤ R) (hδ : η ≤ δ) : (gainLayout hf hv hη hR hcut).Large δ N := by
  have hh (P : ℝ) (hp : R ≤ P) : Real.exp (-δ*P) ≤ gainCut v η R P := by
    rw [gainCut,ite_eq_right hp.not_gt]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hδ) (hR.le.trans hp))
  refine ⟨fun p hp => ⟨hN.trans hp,hh (Q p) hp⟩,?_⟩
  intro p hp
  change p.2 ∈ Ioc (gainCut v η R (Q p.1)) v at hp
  have hq := gainCut_large hp
  exact ⟨hN.trans hq,⟨(gainCut_mem hv.1 hη hcut _).1.trans hp.1,hp.2⟩,
    (hh _ hq).trans hp.1.le⟩

end CLRT.Critical
