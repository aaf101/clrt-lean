module

public import CLRT.CriticalFamily
public import CLRT.CriticalRightIdentity
public import CLRT.CriticalRadial
public import CLRT.ABCStartDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Passing from the angle identities to a loss bound at the threshold. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Metric CLRT.ABC CLRT.Volterra CLRT.FirstOrder
namespace CLRT.Critical

variable {n : ℕ} {C : Coordinates} {α : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}
  {ψ : Test (Columns (n+2))} {v η R δ N D ε r b M P₀ : ℝ}
  {U : Set ℂ} {s : ℂ → ℂ} {w : ℂ → ℕ → ℝ → ℂ}

/-- The five kernels have two different base spaces. -/
def Base (n : ℕ) : Side → Type
  | .gain => Fin (n+2) → ℝ
  | .firstPlus | .firstMinus | .secondPlus | .secondMinus => LossBase (n+2)

instance (n : ℕ) : (i : Side) → MeasurableSpace (Base n i)
  | .gain => inferInstanceAs (MeasurableSpace (Fin (n+2) → ℝ))
  | .firstPlus | .firstMinus | .secondPlus | .secondMinus =>
    inferInstanceAs (MeasurableSpace (LossBase (n+2)))

def five (A : Piece (Fin (n+2) → ℝ) s v)
    (B : ℕ → ∀ σ : ℝ, σ ∈ Icc (-1:ℝ) 1 → Piece (LossBase (n+2)) s v) :
    (i : Side) → Piece (Base n i) s v
  | .gain => A
  | .firstPlus => B 1 1 (by norm_num)
  | .firstMinus => B 1 (-1) (by norm_num)
  | .secondPlus => B 2 1 (by norm_num)
  | .secondMinus => B 2 (-1) (by norm_num)

private theorem congr_renorm {f g : ℝ → ℂ} (a : ℂ) (hv : 0 < v)
    (he : EqOn f g (Icc 0 v)) : renorm a v f = renorm a v g := by
  rw [renorm,renorm,he (left_mem_Icc.mpr hv.le)]
  congr 2
  exact setIntegral_congr_fun measurableSet_Ioc (fun x hx => by rw [he (Ioc_subset_Icc_self hx)])

/-- Apply `extend_family` using the actual analytic right side, including
its limiting value under the zero-angle identity. -/
theorem five_extend (hα : α ∈ Ioo (0:ℝ) 1) (ht : α = alphaZero)
    (ψ : Test (Columns (n+2))) (h : CriticalBranch U s)
    (hw : Solution U (Laplace.C₀ n hα) s w 1 D ((n:ℝ)+1) ε)
    (hv : v ∈ Ioc (0:ℝ) (1/8)) (he : v*(1+Real.exp ε)<1)
    (hd : D ∈ Ioc (0:ℝ) (1/4)) (hc : Cutoffs 1 r b M δ P₀)
    (A : ∀ i, Piece (Base n i) s v) (ha : ∀ i, (A i).Valid r b M δ P₀)
    (hid : ∀ t : ℝ, (t:ℂ) ∈ U → t ∈ Ico (3/4:ℝ) 1 → ∀ x ∈ Icc (0:ℝ) v,
      (∑ i, (A i).angular t x) = ∫ p, rightAngle n α ψ (clrtLevel n hα).1 s w
        ((n:ℝ)+1) D t x p ∂columnsLaw 0 0) :
    ∀ᶠ z in 𝓝 (1:ℂ), ∀ i, IntegrableOn (fun p => ((A i).d p:ℂ)^(s z+1) * (A i).g p z 0)
      (A i).B (A i).μ := by
  let φ := (clrtLevel n hα).1
  obtain ⟨ρ,hρ,_,hG⟩ := criticalRight_analytic n hα ht h hw hv he hd
  have hh : ∀ᶠ t : ℝ in 𝓝[<] 1, (t:ℂ) ∈ U ∧ t ∈ Ico (3/4:ℝ) 1 := by
    have hu : ((1:ℝ):ℂ) ∈ U := by rw [Complex.ofReal_one];exact h.contains
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      ((Complex.continuous_ofReal.tendsto 1) (h.opened.mem_nhds hu)),
      Ioo_mem_nhdsLT (by norm_num : (3/4:ℝ)<1)] with t hz ht'
    exact ⟨hz,ht'.1.le,ht'.2⟩
  apply extend_family A hv.1 (h.analytic _ h.contains) h.base hc ha
    ((hG ψ φ).1 1 (mem_ball_self hρ))
  · have hd' : D ∈ Ioo (0:ℝ) 1 := ⟨hd.1,hd.2.trans_lt (by norm_num)⟩
    refine ((critical_zero_limit n hα ht ψ φ h hw hd' hv.1 he).mono_left
      (nhdsWithin_mono _ Iio_subset_Iic_self)).congr' ?_
    filter_upwards [hh] with t hu
    exact (hid t hu.1 hu.2 0 (left_mem_Icc.mpr hv.1.le)).symm
  · filter_upwards [hh,eventually_all.mpr fun i => (ha i).1.left] with t hu hi
    rw [sum_total A (z := t) hi,criticalRight_renorm n hα ψ φ h hw hv he hd
      (by positivity) hu.1 hu.2]
    exact congr_renorm _ hv.1 (fun _ hx => hid t hu.1 hu.2 _ hx)

end CLRT.Critical
