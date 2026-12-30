module

public import CLRT.ArcSetBand

/-! The CLRT arc length is asymptotic to twice the limiting normal cutoff divided by R. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Real ENNReal
namespace CLRT.Arc
open Inversion Rates FirstOrder
variable {k n l : ℕ} {C : Coordinates} {α : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}
  {φ ψ : Test (Columns k)} {u : Fin k → ℝ} {v : ℝ × ℝ} {p : ℝ → ℝ × ℝ}

private theorem axial_tendsto (a : ℝ) :
    Tendsto (fun R : ℝ => |R*Real.sqrt (1-(a/R)^2)|) atTop atTop := by
  have h : Tendsto (fun R : ℝ => Real.sqrt (1-(a/R)^2)) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub
      ((tendsto_id.const_div_atTop a).pow 2)).sqrt
  exact tendsto_atTop_mono (fun R => le_abs_self _) (tendsto_id.atTop_mul_pos zero_lt_one h)

private theorem center_limit {F : ℝ → ℝ → ℝ} {K γ z : ℝ} (hz : 0 ≤ z)
    (hK : 0 ≤ K) (hγ : 0 < γ) (hc : Continuous (Function.uncurry F))
    (hb : ∀ a b, ‖F a b‖ ≤ K*Real.exp (-γ*a^2))
    (hl : ∀ a : ℝ, Tendsto (fun R : ℝ => F a (R*Real.sqrt (1-(a/R)^2)))
      atTop (𝓝 (miss z a))) :
    Tendsto (fun R => R*centered R F) atTop (𝓝 (2*z)) := by
  let A := fun R a : ℝ => F a (R*Real.sqrt (1-(a/R)^2))
  have ha (R : ℝ) (_ : 0 < R) : Measurable (A R) :=
    (hc.comp (show Continuous (fun a : ℝ => (a,R*Real.sqrt (1-(a/R)^2))) by fun_prop)).measurable
  have h₁ := central_limit density_local hz hγ A ha (fun R _ a => hb _ _) hl
  rw [density_zero,mul_one] at h₁
  have h₂ : Tendsto (fun R : ℝ => R *
      ∫ t in coreᶜ ∩ angles, F (R*Real.sin t) (R*Real.cos t)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tail_vanishes (C := K * volume.real (coreᶜ ∩ angles)) (mul_nonneg hK measureReal_nonneg)
      (show 0 < γ/4 by positivity))
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    rw [norm_mul,Real.norm_of_nonneg hR.le]
    exact mul_le_mul_of_nonneg_left (outer_bound R hK hγ hb) hR.le
  have hsum := h₁.add h₂
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  have ht : Continuous (fun t => F (R*Real.sin t) (R*Real.cos t)) :=
    hc.comp (show Continuous (fun t => (R*Real.sin t,R*Real.cos t)) by fun_prop)
  simp only [A,mul_div_cancel_left₀ _ hR.ne',centered_split R ht,mul_add]

theorem reject_continuous (ψ : Test (Columns k)) (u : Fin k → ℝ) :
    Continuous (Function.uncurry (rejectAt ψ u)) :=
  by
    have h := (continuous_power ψ).comp (show Continuous (fun p : ℝ × ℝ => (p.1 • u,p.2 • u)) by fun_prop)
    exact h

/-- `cor:setsrate`. At each level, for every fixed true line, the
CLRT expected arc length has first-order coefficient twice the normal cutoff. -/
theorem clrt_limit (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) {w : Fin (n+2) → ℝ}
    (hw : colSq w = 1) (hv : v.1^2+v.2^2 = 1) :
    Tendsto (fun R => R*expected (clrtLevel n hα).1 R w v) atTop (𝓝 (2*zStar hα)) := by
  let τ := (clrtLevel n hα).1
  have h : τ.Binary := fun x => known_binary n hα (statistic x)
  have hi : invariant τ := invariant_data _
  change Tendsto (fun R => R*expected τ R w v) atTop _
  simp_rw [expected_center h hi _ hw hv]
  obtain ⟨K,γ,hK,hγ,hb⟩ := miss_bound (n+1) hα
  refine center_limit (F := fun a b => 1-rejectAt τ w a b) (z := zStar hα) (zStar_spec hα).1.le hK.le hγ
    (continuous_const.sub (reject_continuous τ w)) ?_ ?_
  · intro a b
    have hn : 0 ≤ 1 - rejectAt τ w a b := (missAt_mem τ (a,b) w).1
    rw [Real.norm_of_nonneg hn]
    exact hb a b w hw
  · exact fun a => miss_limit (n+1) hα w hw a (axial_tendsto a)

end CLRT.Arc

