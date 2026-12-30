module

public import CLRT.CriticalPiece
public import CLRT.ABCLag

/-! The three normalized kernels at the threshold in `sec:rapid`. -/

@[expose] public section
noncomputable section
open Set CLRT.Singularity CLRT.ABC CLRT.Volterra
namespace CLRT.Critical

def term (f : ℂ → ℂ) (ν : ℝ) (K : ℂ → ℝ → ℝ → ℂ) (P x d : ℝ)
    (a m : ℂ → ℂ) : Term :=
  ⟨P,d,f,a,exponent ν,fun z => m z * strip f (fun z => K z P x) ν P z⟩

structure Regular (s f : ℂ → ℂ) (ν v r b M δ P₀ N : ℝ) (K : ℂ → ℝ → ℝ → ℂ) : Prop where
  plain : ∀ P ≥ N, ∀ d ∈ Ioc (0:ℝ) 1, Real.exp (-δ*P) ≤ d →
    (term f ν K P 0 d (fun _ => 0) (fun _ => 1)).Regular 1 r b M δ P₀
  edge : ∀ P ≥ N, ∀ d ∈ Ioc (0:ℝ) 1, Real.exp (-δ*P) ≤ d →
    (term f ν K P 0 d (fun z => s z+1) (fun _ => 1)).Regular 1 r b M δ P₀
  inside : ∀ P ≥ N, ∀ x ∈ Ioc (0:ℝ) v, Real.exp (-δ*P) ≤ x →
    (term f ν K P x x s (dslope s 1)).Regular 1 r b M δ P₀

end CLRT.Critical
