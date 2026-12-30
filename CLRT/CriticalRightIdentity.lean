module

public import CLRT.CriticalRightPoint
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Fixed-angle identity including the lag integral in `eq:ABC`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory CLRT.Volterra CLRT.Kummer CLRT.AngularMixture CLRT.FirstOrder
namespace CLRT.ABC
open FixedAngle

variable {V : Set ℂ} {s F : ℂ → ℂ} {w : ℂ → ℕ → ℝ → ℂ}
  {t α η D ν ε v x q c d : ℝ} {z : ℂ}

variable {n k i : ℕ} {C : Coordinates} {hα : α ∈ Ioo (0:ℝ) 1}
  {ψ : Test (Columns (n+2))} {l ξ σ : ℝ}

theorem angle_integrable (hf : Rates.feasible C n hα ψ)
    (h : CriticalBranch V s) (hw : Solution V F s w 1 D ν ε)
    (hv : v ∈ Ioc (0:ℝ) (1/8)) (he : v*(1+Real.exp ε)<1) (hD : D ∈ Ioc (0:ℝ) (1/4))
    (hν : 0 < ν) (hz : (t:ℂ) ∈ V) (ht : t ∈ Ico (3/4:ℝ) 1) (hx : x ∈ Icc 0 v) :
    Integrable (fun p => gainAngle ψ (clrtLevel n hα).1 (fun z => H s w ν D z (n+2)) p t x) ∧
    ∀ i : ℕ, ∀ σ ∈ Icc (-1:ℝ) 1, Integrable
      (fun p => lossAngle n hα ψ (fun z => Ji s w ν D z i) i σ p t x) (lossBaseLaw (n+2)) := by
  have ha := lag_integrable h hw hv.1 he hν hz ht hx
  have hx' : x ∈ Icc (0:ℝ) 1 := ⟨hx.1,hx.2.trans (hv.2.trans (by norm_num))⟩
  have ht' : t ∈ Ioo D 1 := ⟨by linarith [ht.1,hD.2],ht.2⟩
  exact ⟨(gain_lagged hf hx' hD.1 ht' ha).1,
    fun i _ hσ => (loss_lagged n hα ψ hx' i hσ hD.1 ht' ha).1⟩

/-- The five fixed-angle terms in `eq:ABC` sum to the signed boundary
difference at all angles including zero. -/
theorem angle_identity (hf : Rates.feasible C n hα ψ)
    (h : CriticalBranch V s) (hw : Solution V F s w 1 D ν ε)
    (hv : v ∈ Ioc (0:ℝ) (1/8)) (he : v*(1+Real.exp ε)<1) (hD : D ∈ Ioc (0:ℝ) (1/4))
    (hν : 0 < ν) (hz : (t:ℂ) ∈ V) (ht : t ∈ Ico (3/4:ℝ) 1) (hx : x ∈ Icc 0 v) :
    (∫ p, gainAngle ψ (clrtLevel n hα).1 (fun z => H s w ν D z (n+2)) p t x) +
      (((∫ p, lossAngle n hα ψ (fun z => Ji s w ν D z 1) 1 1 p t x ∂lossBaseLaw (n+2)) +
        (∫ p, lossAngle n hα ψ (fun z => Ji s w ν D z 1) 1 (-1) p t x ∂lossBaseLaw (n+2))) +
      ((∫ p, lossAngle n hα ψ (fun z => Ji s w ν D z 2) 2 1 p t x ∂lossBaseLaw (n+2)) +
        (∫ p, lossAngle n hα ψ (fun z => Ji s w ν D z 2) 2 (-1) p t x ∂lossBaseLaw (n+2)))) =
      ∫ p, rightAngle n α ψ (clrtLevel n hα).1 s w ν D t x p ∂columnsLaw 0 0 := by
  have ha := lag_integrable h hw hv.1 he hν hz ht hx
  have hx' : x ∈ Icc (0:ℝ) 1 := ⟨hx.1,hx.2.trans (hv.2.trans (by norm_num))⟩
  have ht' : t ∈ Ioo D 1 := ⟨by linarith [ht.1,hD.2],ht.2⟩
  have hg := gain_lagged hf hx' hD.1 ht' ha
  have hb := fun i σ (hσ : σ ∈ Icc (-1:ℝ) 1) => loss_lagged n hα ψ hx' i hσ hD.1 ht' ha
  have hr := rhs_lagged n hα ψ (clrtLevel n hα).1 ⟨hx.1,hx.2.trans hv.2⟩ hD.2 ht ha
  have hp : (1:ℝ) ∈ Icc (-1:ℝ) 1 := ⟨by norm_num,le_rfl⟩
  have hm : (-1:ℝ) ∈ Icc (-1:ℝ) 1 := ⟨le_rfl,by norm_num⟩
  let f := fun i σ (ξ : ℝ) => FixedAngle.lag s w ν t x ξ *
    ∫ p, loss n hα ψ x i σ ((t:ℂ)-ξ) p ∂lossBaseLaw (n+2)
  have hi : ∀ i : ℕ, ∀ σ ∈ Icc (-1:ℝ) 1,
      Integrable (f i σ) (volume.restrict (Ioc 0 D)) := fun i σ hσ => (hb i σ hσ).2.1
  rw [hg.2.2,(hb 1 1 hp).2.2,(hb 1 (-1) hm).2.2,(hb 2 1 hp).2.2,(hb 2 (-1) hm).2.2,
    hr.2.2,← four_integral hi,← integral_add hg.2.1 (four_integrable hi)]
  refine setIntegral_congr_fun measurableSet_Ioc fun ξ hξ => ?_
  have hl : t-ξ ∈ Ioo (0:ℝ) 1 :=
    ⟨sub_pos.mpr (hξ.2.trans_lt ht'.1),(sub_le_self _ hξ.1.le).trans_lt ht.2⟩
  dsimp only [four,f]
  simp only [← Complex.ofReal_sub,← mul_add]
  rw [← unlagged hf hx' hl, four_integral (f:=fun i σ => loss n hα ψ x i σ (↑(t-ξ)))
    (fun i σ hσ => loss_integrable n hα ψ hx' i hσ hl)]

end CLRT.ABC
