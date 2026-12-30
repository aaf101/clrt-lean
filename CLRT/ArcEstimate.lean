module

public import CLRT.ArcContinuation
public import CLRT.UniformLinear
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace CLRT

variable {T : Type*} [TopologicalSpace T] {n : ℕ} {α r R : ℝ} {D : T → ℂ → ℂ}

/-- A path of approximate solutions in `lem:exact`. All three paths
describe known quantities. The displacement variable h ranges over a
fixed disk, and the required approximation only concerns values. -/
structure ApproxArc (n : ℕ) (α : ℝ) (D : T → ℂ → ℂ) (ρ δ R : ℝ) where
  z : unitInterval → ℂ
  b : unitInterval → ℂ
  x : unitInterval → T
  cz : Continuous z
  cb : Continuous b
  cx : Continuous x
  start : ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ z 0 = u ∧ b 0 = v
  stop : z 1 = R * Complex.I
  approx : ∀ t, ∀ h ∈ closedBall (0:ℂ) ρ,
    ‖residual n α (z t) (b t) h - D (x t) h‖ ≤ δ

/-- The uniform approximation step following `eq:continuation-sectors`.
The square-root center at the far endpoint only needs to be o(1/R).
Here the far endpoint has c = −R². -/
def ArcApproximation (n : ℕ) (α : ℝ) (D : T → ℂ → ℂ) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∀ δ : ℝ, 0 < δ → ∀ L : ℝ, 1 ≤ L →
    ∃ R : ℝ, ∃ A : ApproxArc n α D ρ δ R, L ≤ R ∧ R * ‖A.b 1‖ ≤ 1/L


private theorem makeTrial {ρ δ : ℝ} (hr : 0 < r) (hrρ : 2*r ≤ ρ)
    (ha : ∀ t, deriv (D t) 0 ≠ 0)
    (hc : Continuous (fun p : T × ℂ => deriv (D p.1) p.2))
    (hb : ∀ t (H : ℂ → ℂ),
      (∀ z ∈ closedBall (0:ℂ) (2*r), ‖H z - D t z‖ ≤ δ) →
       ∀ z ∈ closedBall (0:ℂ) (2*r), ‖H z / deriv (D t) 0 - z‖ ≤ r/4)
    (A : ApproxArc n α D ρ δ R) :
    ∃ B : TrialArc n α r R, B.b = A.b := by
  have h (t : unitInterval) := hb (A.x t) (residual n α (A.z t) (A.b t))
    (fun z hz => A.approx t z (closedBall_subset_closedBall hrρ hz))
  refine ⟨⟨A.z,A.b,fun t => deriv (D (A.x t)) 0,A.cz,A.cb,
    hc.comp (A.cx.prodMk continuous_const),A.start,A.stop,fun t => ha _,
    fun t => ?_,fun t => ?_⟩,rfl⟩
  · simpa only [sub_zero] using h t 0 (mem_closedBall_self (by linarith))
  · exact MovingRoot.deriv_bound_of_approx hr
      (fun w _ => residual_differentiable _ _ _ _ w) (h t)


/-- `lem:exact`. Uniform approximation by a compact family of simple
zeros suffices, with no derivative approximation required as input. -/
theorem trials_of_approx [CompactSpace T]
    (h0 : ∀ t, D t 0 = 0) (ha : ∀ t, deriv (D t) 0 ≠ 0)
    (hc : Continuous (fun p : T × ℂ => deriv (D p.1) p.2))
    (hd : ∀ t, Differentiable ℂ (D t)) (he : ArcApproximation n α D) :
    TrialArcs n α := by
  obtain ⟨ρ,hρ,h⟩ := he
  obtain ⟨r,δ,hr,hrρ,hδ,hb⟩ := MovingRoot.uniform_approx h0 ha hc hd (half_pos hρ)
  let L (j : ℕ) := (j:ℝ)+1
  have hL (j : ℕ) : 1 ≤ L j := by simp [L]
  have hL' : Tendsto L atTop atTop :=
    tendsto_atTop_mono (fun j => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  choose R A hR hs using fun j => h δ hδ (L j) (hL j)
  choose B hg using fun j => makeTrial hr (by linarith : 2*r ≤ ρ) ha hc hb (A j)
  have hl : Tendsto (fun j => 1/L j) atTop (𝓝 0) := by
    simp only [one_div]
    exact hL'.inv_tendsto_atTop
  have hu (j : ℕ) : R j * ‖(B j).b 1‖ ≤ 1/L j := by rw [hg]; exact hs j
  refine ⟨r,hr,R,B,tendsto_atTop_mono hR hL',?_,?_⟩
  · refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) hl
    exact (le_mul_of_one_le_left (norm_nonneg _) ((hL j).trans (hR j))).trans (hu j)
  · exact squeeze_zero (fun j => mul_nonneg (zero_le_one.trans ((hL j).trans (hR j)))
      (norm_nonneg _)) hu hl

end CLRT
