module

public import CLRT.DualObstruction
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Filter Set Topology MeasureTheory
namespace CLRT.Scale
open GaussianLimit Nuisance

/-- The limiting transform and bounds of `eq:gaussian-transform`,
prior to deriving its boundary values. -/
structure Evolution (M : ℝ) (f : ℂ × ℂ → ℂ) : Prop where
  holomorphic : DifferentiableOn ℂ f domain
  normal : f (1,0) = 1
  even : ∀ t : ℂ, 0 < t.re → ∀ y, f (t, -y) = f (t, y)
  realPDE : RealEvolution f
  growth : ∃ K : ℝ, ∀ t ∈ Ioc (0:ℝ) 1, ∀ y : ℝ, ‖f (t,y)‖ ≤ K * t ^ (-(M/2))

/-- Both endpoints of the real interval in `eq:gaussian-transform`. -/
def Dirichlet (C : ℝ) (f : ℂ × ℂ → ℂ) : Prop :=
  ∀ t : ℝ, 0 < t → f (t,C) = 0 ∧ f (t,-(C:ℂ)) = 0

variable {M C τ c : ℝ} {f : ℂ × ℂ → ℂ}

theorem Evolution.boundary (h : Evolution M f) {r : ℝ} (hr : 0 < r)
    (hz : ∀ t ∈ Ioo (0:ℝ) r, f (t,C) = 0) : Dirichlet C f := by
  have hp := half_pos hr
  have h₀ : (fun t => realPart f t C) =ᶠ[𝓝 (r/2)] (0 : ℝ → ℝ) := by
    filter_upwards [Ioo_mem_nhds hp (half_lt_self hr)] with t ht
    exact congrArg Complex.re (hz t ht)
  have he := (h.realPDE.analyticTime C).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_Ioi hp h₀
  intro t ht
  have hu : f (t,C) = 0 := by
    rw [← h.realPDE.real t ht C, show realPart f t C = 0 from he ht, Complex.ofReal_zero]
  exact ⟨hu,(h.even t ht C).trans hu⟩


/-- `eq:profile`. The two spectral consequences used in Appendix D.4
and Appendix E, at times four and one. -/
def SpectralStep (C M : ℝ) : Prop :=
  ∀ f, Evolution M f → Dirichlet C f →
    ∃ (lam K : ℝ) (g : ℝ → ℝ), lam < 1 ∧
      f (4,0) = (((4:ℝ)^(-1/2-lam) : ℝ) : ℂ) ∧
      FirstProfile C (fun y => f (1,y)) g lam K

/-- Local convergence on the whole complex domain in Appendix D.3. -/
def Tracks (n : ℕ) (τ : ℝ) (μ : ℕ → FinitePrior Alt) (A B : ℕ → ℝ)
    (f : ℂ × ℂ → ℂ) : Prop :=
  TendstoLocallyUniformlyOn (fun j => transform (0 : Fin (n+2)) (μ j) (A j) τ (B j))
    f atTop domain

variable {n : ℕ} {μ : ℕ → FinitePrior Alt} {A : ℕ → ℝ} {m : ℕ → ℕ}

theorem Tracks.subseq {B : ℕ → ℝ} (h : Tracks n τ μ A B f) {p : ℕ → ℕ} (hp : StrictMono p) :
    Tracks n τ (μ ∘ p) (A ∘ p) (B ∘ p) f :=
  by
    intro u hu x hx
    obtain ⟨s,hs,ht⟩ := h u hu x hx
    exact ⟨s,hs,hp.tendsto_atTop.eventually ht⟩

/-- `eq:fixed-scale`. It suffices to fix the scale on the selected
convergent subsequence. The variational inequality already applies there. -/
theorem Tracks.fixed (hM : 3 < M) (ha : ∀ j, 0 < A j)
    (hm : ∀ j, Best (0 : Fin (n+2)) (μ j) (A j) τ M (m j))
    (hl : Tracks n τ μ A (fun j => 2^m j) f)
    {lam : ℝ} (hlam : lam < 1) (hf : f (4,0) = (((4:ℝ)^(-1/2-lam) : ℝ) : ℂ)) :
    ∀ᶠ j in atTop, (2:ℝ)^m j = 1 := by
  apply eventually_one (0 : Fin (n+2)) hM hlam ha hm
  have hx : ((4,0) : ℂ × ℂ) ∈ domain := by simp [domain]
  have ht := TendstoLocallyUniformlyOn.tendsto_at hl hx
  rw [hf] at ht
  exact fun p hp => ⟨id,strictMono_id,ht.comp hp.tendsto_atTop⟩


theorem Tracks.replace {B B' : ℕ → ℝ} (h : Tracks n τ μ A B f) (he : B =ᶠ[atTop] B') :
    Tracks n τ μ A B' f := by
  intro u hu x hx
  obtain ⟨s,hs,ht⟩ := h u hu x hx
  refine ⟨s,hs,?_⟩
  filter_upwards [ht,he] with j hj hB
  rwa [← hB]

/-- Pass to the same subsequence in the scale, the finite priors and
all of the transform estimates. -/
theorem Prepared.extract (h : Prepared n τ M μ A) :
    ∃ (p m : ℕ → ℕ) (f : ℂ × ℂ → ℂ), StrictMono p ∧
      (∀ j, Best (0 : Fin (n+2)) (μ (p j)) (A (p j)) τ M (m j)) ∧
      Tendsto (fun j => (2:ℝ)^m j / A (p j)) atTop (𝓝 0) ∧
      Tracks n τ (μ ∘ p) (A ∘ p) (fun j => 2^m j) f ∧ Evolution M f := by
  obtain ⟨m,hm,_,hb,_,p,f,hp,hd,h1,he,hv,hr,hg⟩ := h
  refine ⟨p,m ∘ p,f,hp,fun j => hm (p j),hb.comp hp.tendsto_atTop,?_,
    hd,h1,he,hr,hg⟩
  exact hv []

end CLRT.Scale
