module

public import CLRT.ABCExistence
public import CLRT.ABCDiff
public import CLRT.ABCGain
public import CLRT.ABCSubtract
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# The gain, the conditional loss and the analytic difference

The angular finite parts cancel before the order of integration is
changed. Both left-hand integrals are absolutely convergent at real
scales between the upper lag and one.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory CLRT.Volterra CLRT.FirstOrder
namespace CLRT.ABC

variable {α D v ε ν c L l : ℝ} {n : ℕ} {C : Coordinates}
  {hα : α ∈ Ioo (0:ℝ) 1} {ψ : Test (Columns (n+2))}
  {V : Set ℂ} {s F : ℂ → ℂ} {w : ℂ → ℕ → ℝ → ℂ}

private theorem fixed_continuous (h : Branch V s c L) (hw : Solution V F s w c D ν ε)
    (hv : 0 < v) (he : v*(1+Real.exp ε)<1) {z : ℂ} (hz : z ∈ V) :
    ContinuousOn (fun p : ℝ × ℝ => A s w z p.1 p.2) (Icc 0 D ×ˢ Icc 0 v) :=
  (A_continuous h hw hv he).comp (f := fun p : ℝ × ℝ => ((z,p.1),p.2))
    (by fun_prop) (fun _ hp => ⟨⟨hz,hp.1⟩,hp.2⟩)


/-- `eq:ABC`. Both left-hand integrals exist at subcritical scales.
The two differences on the data side are integrable jointly in the
lag, the angular argument and both columns. -/
theorem left_integrable (h : Branch V s c L) (hw : Solution V F s w c D ν ε)
    (hD : D ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1)
    (he : v*(1+Real.exp ε)<1) (ho : ∀ z ∈ V, 0 < (exponent ν z).re)
    (hl : l ∈ Ioo D 1) (hz : (l:ℂ) ∈ V) (hf : Rates.feasible C n hα ψ) :
    let φ := (clrtLevel n hα).1
    let z := (l:ℂ)
    let ω := exponent ν z
    Integrable (gainTerm ψ φ (s z) z ω (w z)) (joint D v volume) ∧
    Integrable (diffTerm ψ φ (s z) z ω (w z) (yBound n α) dStat yStat dStat)
        (joint D v (columnsLaw 0 0)) ∧
    Integrable (diffTerm ψ φ (s z) z ω (w z) yStat dStat (yRef n α) (fun _ => 0))
        (joint D v (columnsLaw 0 0)) := by
  intro φ z ω
  have hs := (h.strip z hz).1
  have hω := ho z hz
  have hc := fixed_continuous h hw hv.1 he hz
  exact ⟨gainTerm_integrable hf hl hD hv hs hω hc,
    diffTerm_integrable ψ φ hD hv hl hs hω hc (stats_bound n hα) (stats_data n hα),
    diffTerm_integrable ψ φ hD hv hl hs hω hc (stats_data n hα) (stats_ref n hα)⟩

/-- `eq:ABC`. The sum of the shift-side gain and the data-side
conditional loss equals the analytic boundary difference. -/
theorem identity (h : Branch V s c L) (hw : Solution V F s w c D ν ε)
    (hD : D ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1)
    (he : v*(1+Real.exp ε)<1) (ho : ∀ z ∈ V, 0 < (exponent ν z).re)
    (hl : l ∈ Ioo D 1) (hz : (l:ℂ) ∈ V) (hf : Rates.feasible C n hα ψ) :
    let φ := (clrtLevel n hα).1
    let z := (l:ℂ)
    let ω := exponent ν z
    (∫ p, gainTerm ψ φ (s z) z ω (w z) p ∂joint D v volume) +
    (∫ p, diffTerm ψ φ (s z) z ω (w z) (yBound n α) dStat yStat dStat p
      ∂joint D v (columnsLaw 0 0)) = right n α ψ φ (s z) z ω (w z) v D := by
  intro φ z ω
  obtain ⟨hg,hb,hd⟩ := left_integrable h hw hD hv he ho hl hz hf
  have hr := diffTerm_integrable ψ φ hD hv hl (h.strip z hz).1 (ho z hz)
    (fixed_continuous h hw hv.1 he hz) (stats_bound n hα) (stats_ref n hα)
  refine Eq.trans ?_ (integral_diffTerm h hw hv.1 he hD.1 ho hz ψ φ
    (yBound n α) dStat (yRef n α) (fun _ => 0) hr)
  rw [gainTerm_eq_diffTerm hf hl hv hg hd,← integral_add hd hb]
  apply integral_congr_ae
  filter_upwards with p
  dsimp only [diffTerm,φ,z,ω]
  ring

end CLRT.ABC
