module

public import CLRT.AngularAmplitudeBound
public import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic.Positivity

/-!
# Analyticity of the angular amplitude

The common summable bound controls both fixed weights and parameter
families. The strict radius condition allows an open disk containing
the entire closed disk of interest.
-/

@[expose] public section
noncomputable section

open Set Metric
namespace CLRT.Kummer

variable {ε R W : ℝ}

/-- `lem:angular`. Continuity under parameter changes in the exponent,
the weights and the evaluation point. -/
theorem amplitude_continuousOn {X : Type*} [TopologicalSpace X] {U : Set X}
    {s x : X → ℂ} {w : X → ℕ → ℂ}
    (hR : 0 < R) (hε : R*(1+Real.exp ε) < 1) (hW : 0 ≤ W)
    (hs : ∀ z ∈ U, ‖s z + 1/2‖ ≤ 1)
    (hw : ∀ z ∈ U, ∀ m : ℕ, ‖w z m‖ ≤ W*Real.exp (ε*m))
    (hx : ∀ z ∈ U, x z ∈ closedBall (0:ℂ) R)
    (cs : ContinuousOn s U) (cw : ∀ m, ContinuousOn (fun z => w z m) U)
    (cx : ContinuousOn x U) :
    ContinuousOn (fun z => amplitude (s z) (w z) (x z)) U := by
  obtain ⟨u,hu,hb⟩ := amplitude_majorant ε R W hR hε hW
  have hslit := fun z hz => amplitude_slit (amplitude_radius hR hε) (hx z hz)
  simp only [amplitude,← tsum_mul_left]
  refine continuousOn_tsum ?_ hu (fun m z hz => hb (s z) (w z) (hs z hz) (hw z hz) m _ (hx z hz))
  intro m
  have hc : ContinuousOn (fun z => 1-x z) U := continuousOn_const.sub cx
  exact (hc.cpow (cs.neg.sub continuousOn_const) hslit).mul ((cw m).mul
    ((cx.div hc (fun _ hz => Complex.slitPlane_ne_zero (hslit _ hz))).pow m))

/-- `lem:angular`. Holomorphic dependence is preserved when all the
inputs vary analytically on one common open domain. -/
theorem amplitude_analytic_curve {U : Set ℂ} {s x : ℂ → ℂ} {w : ℂ → ℕ → ℂ}
    (ho : IsOpen U) (hR : 0 < R) (hε : R*(1+Real.exp ε) < 1) (hW : 0 ≤ W)
    (hs : ∀ z ∈ U, ‖s z + 1/2‖ ≤ 1)
    (hw : ∀ z ∈ U, ∀ m : ℕ, ‖w z m‖ ≤ W*Real.exp (ε*m))
    (hx : ∀ z ∈ U, x z ∈ closedBall (0:ℂ) R)
    (cs : AnalyticOnNhd ℂ s U) (cw : ∀ m, AnalyticOnNhd ℂ (fun z => w z m) U)
    (cx : AnalyticOnNhd ℂ x U) :
    AnalyticOnNhd ℂ (fun z => amplitude (s z) (w z) (x z)) U := by
  obtain ⟨u,hu,hb⟩ := amplitude_majorant ε R W hR hε hW
  simp only [amplitude,← tsum_mul_left]
  apply DifferentiableOn.analyticOnNhd _ ho
  refine Complex.differentiableOn_tsum_of_summable_norm hu ?_ ho
    (fun m z hz => hb (s z) (w z) (hs z hz) (hw z hz) m _ (hx z hz))
  intro m
  apply AnalyticOnNhd.differentiableOn
  intro z hz
  have hslit := amplitude_slit (amplitude_radius hR hε) (hx z hz)
  have hc : AnalyticAt ℂ (fun z => 1-x z) z := analyticAt_const.sub (cx z hz)
  exact (hc.cpow ((cs z hz).neg.sub analyticAt_const) hslit).mul ((cw m z hz).mul
    (((cx z hz).div hc (Complex.slitPlane_ne_zero hslit)).pow m))

/-- `lem:angular`. The angular amplitude is analytic on a neighborhood
of the closed disk and uniformly bounded over every allowed exponent
and weight sequence. -/
theorem amplitude_bound (ε R W : ℝ) (hR : 0 < R)
    (hε : R*(1+Real.exp ε) < 1) (hW : 0 ≤ W) :
    ∃ K : ℝ, 0 < K ∧ ∀ (s : ℂ) (w : ℕ → ℂ), ‖s+1/2‖ ≤ 1 →
      (∀ m : ℕ, ‖w m‖ ≤ W * Real.exp (ε*m)) →
      AnalyticOnNhd ℂ (amplitude s w) (closedBall 0 R) ∧
      ∀ x ∈ closedBall (0:ℂ) R, ‖amplitude s w x‖ ≤ K := by
  have hpos : 0 < 1+Real.exp ε := by positivity
  obtain ⟨R',hr,hr'⟩ := exists_between ((lt_div_iff₀ hpos).mpr hε)
  obtain ⟨u,hu,hb⟩ := amplitude_majorant ε R W hR hε hW
  refine ⟨max 1 (∑' m, u m),zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro s w hs hw
  constructor
  · have ha := amplitude_analytic_curve (U := ball (0:ℂ) R')
      (s := fun _ => s) (w := fun _ => w) (x := id) isOpen_ball
      (hR.trans hr) ((lt_div_iff₀ hpos).mp hr') hW (fun _ _ => hs)
      (fun _ _ => hw) (fun _ hz => ball_subset_closedBall hz)
      (fun _ _ => analyticAt_const) (fun _ _ _ => analyticAt_const)
      (fun _ _ => analyticAt_id)
    exact ha.mono (closedBall_subset_ball hr)
  · intro x hx
    have he := (amplitude_summable hR hε hW hw hx).hasSum.mul_left
      ((1-x)^(-s-1/2))
    exact (he.norm_le_of_bounded hu.hasSum (fun m => hb s w hs hw m x hx)).trans
      (le_max_right _ _)

end CLRT.Kummer
