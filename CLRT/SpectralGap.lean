module

public import CLRT.SpectralGapTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open Set
namespace CLRT.Scale
open Gap

private theorem gap_left {δ d : ℝ} (hδ : 0 < δ) (hd : δ ≤ (1-d^2)/2)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) {z : ℝ} (hz : z ∈ Icc (0:ℝ) d) (h : g z = 0) :
    gapInequality (3+δ) g 0 z := by
  apply gap_from_supersolution (h := left δ) (v := fun t => -2*t) (j := fun _ => -2)
    hz.1 hg (Or.inr (by simp)) h (deriv_left δ) deriv_left_slope continuous_const
  exact fun _ hx => left_bound hδ hd ⟨hx.1,hx.2.trans hz.2⟩

private theorem gap_right {C L ε δ : ℝ} (hC : 1 < C) (hL : C+6 ≤ L) (hε : 0 < ε)
    (hε' : ε ≤ 1) (hsmall : ε*L*E L C ≤ 1) (hδ : 0 < δ) (hd : δ*(C^2+2) ≤ ε)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) {z : ℝ} (hz : z ∈ Icc (1-ε/4) C)
    (h : g z = 0) (h' : g C = 0) : gapInequality (3+δ) g z C := by
  apply gap_from_supersolution hz.2 hg (Or.inl h) h' (deriv_right L ε) (deriv_v L ε)
    (continuous_j L ε)
  exact fun _ hx => right_bound hC hL hε hε' hsmall hδ hd ⟨hz.1.trans hx.1,hx.2⟩


/-- A strict spectral gap for the argument leading to `eq:profile`.
The split point and the exponent are fixed before choosing g, and the
bounds persist if the two subintervals are shortened at the split. -/
theorem spectral_gap {C : ℝ} (hC : 1 < C) :
    ∃ d ∈ Ioo (0:ℝ) 1, ∃ M : ℝ, 3 < M ∧ ∀ g : ℝ → ℝ, ContDiff ℝ 1 g →
      (∀ z ∈ Icc (0:ℝ) d, g z = 0 → gapInequality M g 0 z) ∧
      (∀ z ∈ Icc d C, g z = 0 → g C = 0 → gapInequality M g z C) ∧
      (g d = 0 → g C = 0 → gapInequality M g 0 C) := by
  let L := C+6
  have hL : 0 < L := by unfold L; linarith
  let ε := min 1 (1/(L*E L C))
  have he : 0 < L*E L C := mul_pos hL (Real.exp_pos _)
  have hε : 0 < ε := lt_min zero_lt_one (one_div_pos.mpr he)
  have hε' : ε ≤ 1 := min_le_left _ _
  have hs : ε*L*E L C ≤ 1 := by
    rw [mul_assoc]
    exact (le_div_iff₀ he).mp (min_le_right _ _)
  let d := 1-ε/4
  have hd : d ∈ Ioo (0:ℝ) 1 := by unfold d; constructor <;> linarith
  let δ := min ((1-d^2)/2) (ε/(C^2+2))
  have hδ : 0 < δ := lt_min (by nlinarith [hd.1,hd.2]) (by positivity)
  have h₁ : δ ≤ (1-d^2)/2 := min_le_left _ _
  have h₂ : δ*(C^2+2) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨d,hd,3+δ,by linarith,?_⟩
  intro g hg
  have hl := fun z (hz : z ∈ Icc (0:ℝ) d) => gap_left hδ h₁ hg hz
  have hr := fun z (hz : z ∈ Icc d C) =>
    gap_right hC le_rfl hε hε' hs hδ h₂ hg hz
  refine ⟨hl,hr,?_⟩
  intro h h'
  exact (hl d ⟨hd.1.le,le_rfl⟩ h).join (hr d ⟨le_rfl,hd.2.le.trans hC.le⟩ h h') hg

end CLRT.Scale

