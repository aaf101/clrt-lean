module

public import CLRT.ABCGainSide
public import CLRT.ABCPositiveBounds

/-! Conditional loss after the lag integral in `eq:ABC`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory CLRT.FirstOrder
namespace CLRT.ABC

variable {α : ℝ}

def gap (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns (n+2))) (p : Columns (n+2)) :=
  |ψ.reject p - (clrtLevel n hα).1.reject p| * |yBound n α p - yStat p| / 4

def lossSide (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns (n+2)))
    (s : ℂ → ℂ) (K : ℂ → ℝ → ℝ → ℂ) (i : ℕ) (σ : ℝ)
    (p : Columns (n+2) × ℝ × ℝ × ℝ) (z : ℂ) :=
  (lossFactor n hα ψ i p : ℂ) * (p.2.1:ℂ)^(s z) * K z (lossPhase n α i σ p) p.2.1

def lossKeep (n : ℕ) (α : ℝ) (v δ R : ℝ) (i : ℕ) (σ : ℝ) :
    Set (Columns (n+2) × ℝ × ℝ × ℝ) :=
  {p | keepAt v δ R (lossPhase n α i σ p) p.2.1}

end CLRT.ABC
