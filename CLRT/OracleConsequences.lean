module

public import CLRT.OracleLeading

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace CLRT.Oracle
open FirstOrder Inversion

/-- The second limit after `cor:rate` with the independent uniform
direction integrated explicitly, as in the definition of W_R. -/
theorem averaged_advantage (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (C : Coordinates) {w : ℝ → ℝ} (hw : Measurable w) (hn : ∀ β, 0 ≤ w β)
    (hi : (∫ β, w β) = 1) (hc : ContinuousAt w C.β₀) :
    Tendsto (fun R : ℝ => R^3 * ∫ β, (∫ v : Fin (n+2) → ℝ, (1 -
      miss (zStar hα) (R*(coefficient C β).1) - meanPower (knownRule n hα)
        (R*(coefficient C β).1) (R*(coefficient C β).2) v) ∂directions (n+2)) * w β) atTop
      (𝓝 (((n:ℝ)+1) * zStar hα * (|C.r₂/C.r₁| * w C.β₀))) := by
  obtain ⟨u,hu⟩ := (directions_unit (0 : Fin (n+2))).exists
  refine (direction_average_limit n hα C hw hn hi hc u hu).congr ?_
  intro R
  apply congrArg (R^3 * ·)
  apply integral_congr_ae
  refine ae_of_all _ fun β => ?_
  apply congrArg (· * w β)
  let a := R*(coefficient C β).1
  let b := R*(coefficient C β).2
  let c := 1 - meanPower (knownRule n hα) a b u - miss (zStar hα) a
  have he : c = ∫ _v, c ∂directions (n+2) := by simp
  refine he.trans (integral_congr_ae ?_)
  filter_upwards [directions_unit 0] with v hv
  unfold c a b
  rw [meanPower_independent _ _ _ hu hv,sub_right_comm]


/-- Local alternatives in `sec:direction`: every weak improvement shares
the known-direction power limit when β = β₀+h/r and r tends to infinity. -/
theorem local_power (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (C : Coordinates) (ψ : Test (Columns (n+2)))
    (hw : WeaklyImproves (structuralLaw C (n+2)) (fun θ => θ.1 = C.β₀) ψ
      (clrtLevel n hα).1) (u : Fin (n+2) → ℝ) (hu : colSq u = 1) (h : ℝ) :
    Tendsto (fun r => power (structuralLaw C (n+2)) ψ (C.β₀ + h/r,r • u)) atTop
      (𝓝 (1 - miss (zStar hα) (C.r₁*h))) := by
  let b := fun r : ℝ => r*C.r₂ + C.r₃*h
  have hb : Tendsto (fun r => |b r|) atTop atTop := by
    have ht := (tendsto_atTop_mono (fun r : ℝ => le_abs_self r) tendsto_id).atTop_mul_const
      (abs_pos.mpr C.hr₂)
    apply tendsto_atTop_mono _ (tendsto_atTop_add_const_right _ (-|C.r₃*h|) ht)
    intro r
    unfold b
    rw [← abs_mul]
    have h' := abs_add_le (r*C.r₂ + C.r₃*h) (-(C.r₃*h))
    rw [add_neg_cancel_right,abs_neg] at h'
    linarith only [h']
  have hl := (miss_limit (n+1) hα u hu (C.r₁*h) (b := b) hb).const_sub 1
  simp only [sub_sub_cancel] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  all_goals
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    have he : structuralLaw C (n+2) (C.β₀ + h/r,r • u) =
        columnsLaw ((C.r₁*h) • u) (b r • u) := by
      simp only [structuralLaw,smul_smul,add_sub_cancel_left]
      unfold b
      congr 2 <;> field_simp
    unfold power
    rw [he]
  · exact (known_direction n hα C ψ u hu _ _ hw).1
  · exact (known_direction n hα C ψ u hu _ _ hw).2

end CLRT.Oracle
