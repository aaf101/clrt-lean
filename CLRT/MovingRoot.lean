module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.Linarith

/-!
# Simple zeros near moving centers

The contraction h ↦ h − H(h)/a gives the simple zero needed for
Appendix B.1, `lem:exact`. The same bound controls its displacement
from any approximate zero. All estimates use the same closed disk.
-/

@[expose] public section
noncomputable section

open Set Filter Metric Topology
open scoped NNReal

namespace CLRT.MovingRoot
variable {H : ℂ → ℂ} {a z w : ℂ} {r : ℝ}

private theorem contraction
    (hd : ∀ z ∈ closedBall (0 : ℂ) r, DifferentiableAt ℂ H z)
    (hb : ∀ z ∈ closedBall (0 : ℂ) r, ‖deriv H z / a - 1‖ ≤ 1 / 2) :
    LipschitzOnWith (1/2) (fun z => z - H z / a) (closedBall (0 : ℂ) r) := by
  refine (convex_closedBall (0:ℂ) r).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (f' := fun z => 1 - deriv H z / a) (fun z hz => ?_) (fun z hz => ?_)
  · exact ((hasDerivAt_id' z).sub ((hd z hz).hasDerivAt.div_const a)).hasDerivWithinAt
  · rw [← NNReal.coe_le_coe]
    simpa only [coe_nnNorm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
      norm_sub_rev (1:ℂ)] using hb z hz

/-- `lem:exact`. The normalized residual bounds the distance to the
root, uniformly over all members of the family. -/
theorem root_dist_le
    (hd : ∀ z ∈ closedBall (0 : ℂ) r, DifferentiableAt ℂ H z)
    (hb : ∀ z ∈ closedBall (0 : ℂ) r, ‖deriv H z / a - 1‖ ≤ 1 / 2)
    (hz : z ∈ closedBall (0 : ℂ) r) (hzero : H z = 0) (hw : w ∈ closedBall (0 : ℂ) r) :
    dist z w ≤ 2 * ‖H w / a‖ := by
  have hc := (contraction hd hb).dist_le_mul z hz w hw
  simp only [hzero, zero_div, sub_zero, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at hc
  have ht := dist_triangle z (w - H w / a) w
  rw [dist_comm (w - H w / a) w, dist_eq_norm w, sub_sub_cancel] at ht
  linarith

private theorem maps_disk (hr : 0 < r)
    (hd : ∀ z ∈ closedBall (0 : ℂ) r, DifferentiableAt ℂ H z)
    (h0 : ‖H 0 / a‖ ≤ r / 4)
    (hb : ∀ z ∈ closedBall (0 : ℂ) r, ‖deriv H z / a - 1‖ ≤ 1 / 2) :
    MapsTo (fun z => z - H z / a) (closedBall (0 : ℂ) r) (closedBall (0 : ℂ) r) := by
  intro z hz
  have hc := (contraction hd hb).dist_le_mul z hz 0 (mem_closedBall_self hr.le)
  simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at hc
  refine mem_closedBall.mpr ((dist_triangle _ (0 - H 0 / a) _).trans ?_)
  have h1 : dist (0 - H 0 / a) 0 ≤ r / 4 := by simpa using h0
  linarith [mem_closedBall.mp hz]

/-- `lem:exact`. A holomorphic perturbation of the nonzero linear map
h ↦ a h has a unique simple zero on the closed disk. The zero lies
in the disk of half the radius. -/
theorem exists_root (hr : 0 < r) (ha : a ≠ 0)
    (hd : ∀ z ∈ closedBall (0 : ℂ) r, DifferentiableAt ℂ H z)
    (h0 : ‖H 0 / a‖ ≤ r / 4)
    (hb : ∀ z ∈ closedBall (0 : ℂ) r, ‖deriv H z / a - 1‖ ≤ 1 / 2) :
    ∃ z : ℂ, ‖z‖ ≤ r / 2 ∧ H z = 0 ∧ deriv H z ≠ 0 ∧
      ∀ w ∈ closedBall (0 : ℂ) r, H w = 0 → w = z := by
  have hm := maps_disk hr hd h0 hb
  have hc : ContractingWith (1/2) (hm.restrict _ _ _) :=
    ⟨by norm_num, fun x y => contraction hd hb x.property y.property⟩
  obtain ⟨z, hz, hf, _⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete hm hc (mem_closedBall_self hr.le) (edist_ne_top _ _)
  have he : H z = 0 := by
    have h : z - H z / a = z := hf
    exact (div_eq_zero_iff.mp (sub_eq_self.mp h)).resolve_right ha
  refine ⟨z, ?_, he, ?_, ?_⟩
  · have h := root_dist_le hd hb hz he (mem_closedBall_self hr.le)
    rw [dist_zero_right] at h
    linarith
  · intro h
    have ht := hb z hz
    simp only [h, zero_div, zero_sub, norm_neg, norm_one] at ht
    norm_num at ht
  · intro w hw hw'
    have h := root_dist_le hd hb hw hw' hz
    simpa [he] using h

variable {T : Type*} [TopologicalSpace T] {s : Set T} {p : T}
  {F : T → ℂ → ℂ} {b g : T → ℂ}

/-- `lem:exact`. To obtain continuity at p, it suffices that the
normalized residual at the old root tends to zero. Only nearby
members of the family need satisfy the uniform derivative bound. -/
theorem continuousWithinAt_root
    (hd : ∀ᶠ t in 𝓝[s] p, ∀ z ∈ closedBall (0 : ℂ) r, DifferentiableAt ℂ (F t) z)
    (hb : ∀ᶠ t in 𝓝[s] p, ∀ z ∈ closedBall (0 : ℂ) r, ‖deriv (F t) z / b t - 1‖ ≤ 1 / 2)
    (hz : ∀ᶠ t in 𝓝[s] p, g t ∈ closedBall (0 : ℂ) r ∧ F t (g t) = 0)
    (hp : g p ∈ closedBall (0 : ℂ) r)
    (ht : Tendsto (fun t => F t (g p) / b t) (𝓝[s] p) (𝓝 0)) :
    ContinuousWithinAt g s p := by
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  have h : Tendsto (fun t => 2 * ‖F t (g p) / b t‖) (𝓝[s] p) (𝓝 0) := by
    simpa using ht.norm.const_mul 2
  refine Tendsto.squeeze' tendsto_const_nhds h (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [hd, hb, hz] with t hdt hbt hzt
  exact root_dist_le hdt hbt hzt.1 hzt.2 hp

/-- `lem:exact`. A common disk and the contraction estimates produce a
continuous branch of simple roots along an arbitrary parameter set.
Continuity in the parameter is only needed at fixed disk coordinates. -/
theorem exists_branch (hr : 0 < r) (ha : ∀ t ∈ s, b t ≠ 0)
    (hd : ∀ t ∈ s, ∀ z ∈ closedBall (0 : ℂ) r, DifferentiableAt ℂ (F t) z)
    (h0 : ∀ t ∈ s, ‖F t 0 / b t‖ ≤ r / 4)
    (hb : ∀ t ∈ s, ∀ z ∈ closedBall (0 : ℂ) r, ‖deriv (F t) z / b t - 1‖ ≤ 1 / 2)
    (hc : ContinuousOn b s)
    (hf : ∀ w ∈ closedBall (0 : ℂ) r, ContinuousOn (fun t => F t w) s) :
    ∃ g : T → ℂ, ContinuousOn g s ∧ ∀ t ∈ s,
      ‖g t‖ ≤ r / 2 ∧ F t (g t) = 0 ∧ deriv (F t) (g t) ≠ 0 ∧
      ∀ w ∈ closedBall (0 : ℂ) r, F t w = 0 → w = g t := by
  choose! g hg using fun t ht => exists_root hr (ha t ht) (hd t ht) (h0 t ht) (hb t ht)
  have hmem (t) (ht : t ∈ s) : g t ∈ closedBall (0 : ℂ) r :=
    mem_closedBall_zero_iff.mpr ((hg t ht).1.trans (by linarith))
  refine ⟨g, ?_, hg⟩
  intro p hp
  refine continuousWithinAt_root (F := F) (b := b) (r := r)
    (eventually_mem_nhdsWithin.mono hd) (eventually_mem_nhdsWithin.mono hb)
    (eventually_mem_nhdsWithin.mono fun t ht => ⟨hmem t ht, (hg t ht).2.1⟩)
    (hmem p hp) ?_
  have h := (hf _ (hmem p hp) p hp).tendsto.div (hc p hp).tendsto (ha p hp)
  rw [show F p (g p) / b p = 0 by rw [(hg p hp).2.1, zero_div]] at h
  exact h

/-- `lem:exact`. A uniform estimate on the function values on the
larger disk yields the derivative estimate on the smaller disk by
Schwarz's lemma. -/
theorem deriv_bound_of_approx (hr : 0 < r)
    (hd : ∀ w ∈ closedBall (0 : ℂ) (2*r), DifferentiableAt ℂ H w)
    (he : ∀ w ∈ closedBall (0 : ℂ) (2*r), ‖H w / a - w‖ ≤ r/4)
    (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) r) : ‖deriv H z / a - 1‖ ≤ 1/2 := by
  let E (w : ℂ) := H w / a - w
  have hsub : ball z r ⊆ closedBall (0 : ℂ) (2*r) := by
    intro w hw
    refine mem_closedBall.mpr ((dist_triangle w z _).trans ?_)
    linarith [mem_ball.mp hw, mem_closedBall.mp hz]
  have hd' (w : ℂ) (hw : w ∈ ball z r) : HasDerivAt E (deriv H w / a - 1) w :=
    ((hd w (hsub hw)).hasDerivAt.div_const a).sub (hasDerivAt_id' w)
  have hm : MapsTo E (ball z r) (closedBall (E z) (r/2)) := by
    intro w hw
    refine mem_closedBall.mpr ((dist_triangle (E w) 0 (E z)).trans ?_)
    rw [dist_zero_right, dist_zero_left]
    unfold E
    linarith [he w (hsub hw), he z (hsub (mem_ball_self hr))]
  rw [← (hd' z (mem_ball_self hr)).deriv]
  refine (Complex.norm_deriv_le_div_of_mapsTo_ball
    (fun w hw => (hd' w hw).differentiableAt.differentiableWithinAt) hm hr).trans ?_
  rw [div_le_iff₀ hr]
  linarith

/-- `lem:exact`. A continuous parameter family uniformly close to its
linear approximation on the closed disk of radius 2r admits a continuous
branch in the disk of radius r/2. -/
theorem exists_branch_of_approx (hr : 0 < r) (ha : ∀ t ∈ s, b t ≠ 0)
    (hd : ∀ t ∈ s, ∀ z ∈ closedBall (0 : ℂ) (2*r), DifferentiableAt ℂ (F t) z)
    (he : ∀ t ∈ s, ∀ z ∈ closedBall (0 : ℂ) (2*r), ‖F t z / b t - z‖ ≤ r/4)
    (hc : ContinuousOn b s)
    (hf : ∀ w ∈ closedBall (0 : ℂ) r, ContinuousOn (fun t => F t w) s) :
    ∃ g : T → ℂ, ContinuousOn g s ∧ ∀ t ∈ s,
      ‖g t‖ ≤ r / 2 ∧ F t (g t) = 0 ∧ deriv (F t) (g t) ≠ 0 ∧
      ∀ w ∈ closedBall (0 : ℂ) r, F t w = 0 → w = g t := by
  refine exists_branch hr ha (fun t ht z hz =>
    hd t ht z (closedBall_subset_closedBall (by linarith : r ≤ 2*r) hz)) ?_
    (fun t ht => deriv_bound_of_approx hr (hd t ht) (he t ht)) hc hf
  intro t ht
  simpa only [sub_zero] using he t ht 0 (mem_closedBall_self (by linarith))

end CLRT.MovingRoot
