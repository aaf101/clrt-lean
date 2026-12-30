module

public import CLRT.ABCPositivePoint
public import CLRT.ABCPositiveIntegrable
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Lag-kernel representation of the conditional loss representation in `eq:ABC`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory CLRT.Volterra CLRT.FirstOrder
namespace CLRT.ABC

variable {n : ℕ} {α L D ν v σ : ℝ} {s : ℂ → ℂ} {w : ℂ → ℕ → ℝ → ℂ}

theorem four_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : ℕ → ℝ → X → ℂ}
    (hi : ∀ i : ℕ, ∀ σ ∈ Icc (-1:ℝ) 1, Integrable (f i σ) μ) :
    Integrable (four f) μ := by
  have hp : (1:ℝ) ∈ Icc (-1:ℝ) 1 := ⟨by norm_num,le_rfl⟩
  have hm : (-1:ℝ) ∈ Icc (-1:ℝ) 1 := ⟨le_rfl,by norm_num⟩
  exact ((hi 1 1 hp).add (hi 1 (-1) hm)).add ((hi 2 1 hp).add (hi 2 (-1) hm))

theorem four_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : ℕ → ℝ → X → ℂ}
    (hi : ∀ i : ℕ, ∀ σ ∈ Icc (-1:ℝ) 1, Integrable (f i σ) μ) :
    (∫ p, four f p ∂μ) =
      ((∫ p, f 1 1 p ∂μ) + (∫ p, f 1 (-1) p ∂μ)) +
        ((∫ p, f 2 1 p ∂μ) + (∫ p, f 2 (-1) p ∂μ)) := by
  have hp : (1:ℝ) ∈ Icc (-1:ℝ) 1 := ⟨by norm_num,le_rfl⟩
  have hm : (-1:ℝ) ∈ Icc (-1:ℝ) 1 := ⟨le_rfl,by norm_num⟩
  unfold four
  rw [← integral_add (hi 1 1 hp) (hi 1 (-1) hm),← integral_add (hi 2 1 hp) (hi 2 (-1) hm)]
  exact integral_add ((hi 1 1 hp).add (hi 1 (-1) hm)) ((hi 2 1 hp).add (hi 2 (-1) hm))

private theorem angles_integral {f : ℝ × ℝ × ℝ → ℂ}
    (hi : Integrable f (angleLaw v)) :
    (∫ p, f p ∂angleLaw v) =
      ∫ x in Ioc (0:ℝ) v, ∫ t in Ioc (0:ℝ) 1, ∫ r in Ioc (0:ℝ) 1, f (x,t,r) := by
  unfold angleLaw at *
  rw [integral_prod _ hi]
  refine integral_congr_ae ?_
  filter_upwards [hi.prod_right_ae] with x hx
  exact integral_prod _ hx

private theorem loss_fubini {k : ℕ} {g : ℝ × ℝ × Columns k → ℂ}
    {f : (Columns k × ℝ × ℝ × ℝ) × ℝ → ℂ}
    (hg : Integrable g (joint D v (columnsLaw 0 0)))
    (hf : Integrable f ((lossLaw k v).prod (volume.restrict (Ioc (0:ℝ) D))))
    (he : ∀ ξ : ℝ, ∀ x ∈ Ioc (0:ℝ) v, ∀ p : Columns k,
      g (ξ,x,p) = ∫ t in Ioc (0:ℝ) 1, ∫ r in Ioc (0:ℝ) 1, f ((p,x,t,r),ξ)) :
    (∫ p, g p ∂joint D v (columnsLaw 0 0)) =
      ∫ p, f p ∂(lossLaw k v).prod (volume.restrict (Ioc (0:ℝ) D)) := by
  unfold joint at hg ⊢
  rw [integral_prod _ hg,integral_prod_symm _ hf]
  refine integral_congr_ae ?_
  filter_upwards [hg.prod_right_ae,hf.prod_left_ae] with ξ hξ hξ'
  unfold lossLaw at hξ' ⊢
  rw [integral_prod_symm _ hξ,integral_prod _ hξ']
  refine integral_congr_ae ?_
  filter_upwards [hξ'.prod_right_ae] with p hp
  rw [angles_integral hp]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact he ξ x hx p

theorem lossTerm_integral (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns (n+2)))
    (hD : D ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) (hL : L ∈ Ioo D 1)
    (hs : -1 < (s L).re) (hω : 0 < (exponent ν L).re)
    (hc : ContinuousOn (fun p : ℝ × ℝ => A s w L p.1 p.2) (Icc 0 D ×ˢ Icc 0 v))
    (i : ℕ) (hσ : σ ∈ Icc (-1:ℝ) 1) :
    (∫ p, lossAtom n hα ψ s w ν L i σ p ∂(lossLaw (n+2) v).prod
      (volume.restrict (Ioc (0:ℝ) D))) =
      ∫ p, lossTerm n hα ψ s w ν D L i σ p ∂lossLaw (n+2) v := by
  rw [integral_prod _ (lossAtom_integrable n hα ψ hD hv hL hs hω hc i hσ)]
  exact integral_congr_ae (ae_of_all _ fun p => (lossTerm_eq n hα ψ s w ν hD.1.le L i σ p).symm)

/-- The representation of B in `sec:logproof` with the lag integrated first.
The affine parameter along the gap contributes its length in `lossFactor`.
The argument covers every test, including the truncated boundary region. -/
theorem loss_representation (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns (n+2)))
    (hD : D ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) (hL : L ∈ Ioo D 1)
    (hs : -1 < (s L).re) (hω : 0 < (exponent ν L).re)
    (hc : ContinuousOn (fun p : ℝ × ℝ => A s w L p.1 p.2) (Icc 0 D ×ˢ Icc 0 v)) :
    (∫ p, diffTerm ψ (clrtLevel n hα).1 (s L) L (exponent ν L) (w L)
      (yBound n α) dStat yStat dStat p ∂joint D v (columnsLaw 0 0)) =
      ∫ p, four (lossTerm n hα ψ s w ν D L) p ∂lossLaw (n+2) v := by
  have hg := diffTerm_integrable ψ (clrtLevel n hα).1 hD hv hL hs hω hc
    (stats_bound n hα) (stats_data n hα)
  have hi (i : ℕ) (σ : ℝ) (hσ : σ ∈ Icc (-1:ℝ) 1) :=
    lossAtom_integrable n hα ψ hD hv hL hs hω hc i hσ
  have hj (i : ℕ) (σ : ℝ) (hσ : σ ∈ Icc (-1:ℝ) 1) :=
    lossTerm_integrable n hα ψ hD hv hL hs hω hc i hσ
  refine (loss_fubini hg (four_integrable hi) (fun ξ x hx p =>
    diffTerm_path n hα ψ s w ν L p ξ ⟨hx.1,hx.2.trans hv.2.le⟩)).trans ?_
  have hp : (1:ℝ) ∈ Icc (-1:ℝ) 1 := ⟨by norm_num,le_rfl⟩
  have hm : (-1:ℝ) ∈ Icc (-1:ℝ) 1 := ⟨le_rfl,by norm_num⟩
  rw [four_integral hi,four_integral hj,
    lossTerm_integral n hα ψ hD hv hL hs hω hc 1 hp,
    lossTerm_integral n hα ψ hD hv hL hs hω hc 1 hm,
    lossTerm_integral n hα ψ hD hv hL hs hω hc 2 hp,
    lossTerm_integral n hα ψ hD hv hL hs hω hc 2 hm]

end CLRT.ABC
