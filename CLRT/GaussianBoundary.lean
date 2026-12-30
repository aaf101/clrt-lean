module

public import CLRT.Evolution
public import CLRT.SmallGaussian
public import CLRT.AngularKernelSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory
namespace CLRT.Scale
open Nuisance GaussianLimit

variable {n : ℕ} {α ξ c τ M : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}
  {μ : ℕ → FinitePrior Alt} {A : ℕ → ℝ} {f : ℂ × ℂ → ℂ}

/-- Appendix D.3, `eq:gaussian-transform`. Smallness of the calibrated
comparison implies the Dirichlet condition on the actual limiting PDE.
The two limits use the same dyadic scale, weights and normalization. -/
theorem Vanishing.boundary (hv : Vanishing n hα ξ τ μ A)
    (ht : Tiny n (axisCut n α) μ A) (hc : 0 < c)
    (he : (chiSqLaw 1).real (Iic c) = 1-α)
    (hτ : 0 < τ) (hM : 3 < M) {m : ℕ → ℕ}
    (hm : ∀ j, Best (0 : Fin (n+2)) (μ j) (A j) τ M (m j))
    (hb : Tendsto (fun j => (2:ℝ)^m j / A j) atTop (𝓝 0))
    (hl : Tracks n τ μ A (fun j => 2^m j) f) (hd : Evolution M f) :
    Dirichlet (Real.sqrt (c/τ)) f := by
  obtain ⟨r,hr,h⟩ := ht.axis_gaussian hα hc he hv.growth hv.positive hτ hM hm hv.scale
  apply hd.boundary hr.1
  intro t ht'
  obtain ⟨hx,hz⟩ := h t ht'
  have hcomp := gaussian_average (0 : Fin (n+2)) hτ ⟨ht'.1,ht'.2.trans_le hr.2⟩
    hc (by linarith : 0 < M) hv.growth hm hb hx (Eventually.of_forall hv.scale)
  have hm' : ((t:ℂ),(Real.sqrt (c/τ):ℂ)) ∈ domain := ht'.1
  have hg := (TendstoLocallyUniformlyOn.tendsto_at hl hm').const_mul (2*(τ:ℂ))
  have hu := tendsto_nhds_unique (hz.sub hg) hcomp
  exact (mul_eq_zero.mp (sub_eq_zero.mp hu).symm).resolve_left (by positivity)


/-- Appendices D.1–D.3. A single implication from the real part of
`eq:tiny` to the normalized boundary-value problem. The nuisance exponent
M is arbitrary above three at this stage. -/
theorem Vanishing.extract_evolution (hv : Vanishing n hα ξ τ μ A)
    (ht : Tiny n (axisCut n α) μ A) (hc : 0 < c)
    (he : (chiSqLaw 1).real (Iic c) = 1-α)
    (hτ : 0 < τ) (hu : τ < min (1/2) (c/2)) (hM : 3 < M) :
    ∃ (p m : ℕ → ℕ) (f : ℂ × ℂ → ℂ), StrictMono p ∧
      (∀ j, Best (0 : Fin (n+2)) (μ (p j)) (A (p j)) τ M (m j)) ∧
      Tendsto (fun j => (2:ℝ)^m j / A (p j)) atTop (𝓝 0) ∧
      Tracks n τ (μ ∘ p) (A ∘ p) (fun j => 2^m j) f ∧
      Evolution M f ∧ Dirichlet (Real.sqrt (c/τ)) f := by
  obtain ⟨p,hp,hv',ht',hs⟩ := hv.prepare hc he hτ hu hM ht
  obtain ⟨q,m,f,hq,hm,hb,hl,hd⟩ := hs.extract
  exact ⟨p ∘ q,m,f,hp.comp hq,hm,hb,hl,hd,
    (hv'.subseq hq).boundary (ht'.subseq hq) hc he hτ hM hm hb hl hd⟩

end CLRT.Scale
