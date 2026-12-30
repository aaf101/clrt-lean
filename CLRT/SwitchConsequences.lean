module

public import CLRT.Switch
public import CLRT.RateComparison

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
namespace CLRT.Switch
open Rates FirstOrder

variable {n : ℕ} {α : ℝ} {hα : α ∈ Ioo (0:ℝ) 1} {C : Coordinates}

private theorem null_disagreement {ψ : Test (Columns (n+2))} (hψ : feasible C n hα ψ)
    {u : Fin (n+2) → ℝ} (hu : colSq u = 1) (R : ℝ) :
    disagreement (columnsLaw 0 (R • u)) ψ (clrtLevel n hα).1 ≤ D C n hα R := by
  simpa only [zero_smul] using le_D hψ (a := 0) (b := R) (R := R) (by ring) hu

/-- Transfer of the exact CLRT limit to `prop:switch`. This reduction
requires only the little-o bound on D_R, and permits the competing
test and direction to vary with R. -/
theorem uniform_of_negligible (hd : Tendsto (fun R => R^2 * D C n hα R) atTop (𝓝 0))
    (ψ : ℝ → Test (Columns (n+2))) (hw : ∀ R, feasible C n hα (ψ R))
    (u : ℝ → Fin (n+2) → ℝ) (hu : ∀ R, colSq (u R) = 1) :
    Tendsto (fun R => R^2 * disagreement (columnsLaw 0 (R • u R)) (ψ R) (lm (n+2) hα))
      atTop (𝓝 (constant n hα)) :=
  lm_limit (fun R => columnsLaw 0 (R • u R)) ψ (fun _ => (clrtLevel n hα).1)
    (fun _ => lm (n+2) hα)
    (Eventually.of_forall fun R => null_disagreement (hw R) (hu R) R) hd
    (clrt_lm_uniform n hα u hu)

private theorem projection (u : Fin (n+2) → ℝ) (hu : colSq u = 1) (R : ℝ) :
    MeasurePreserving (fun p : Columns (n+2) => colDot u p.2)
      (columnsLaw 0 (R • u)) (gaussianReal R 1) := by
  have he : colDot u (R • u) = R := by
    calc
      _ = R * colSq u := by
        simp only [colDot,colSq,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = R := by rw [hu,mul_one]
  have h : MeasurePreserving (colDot u) (Conditional.gaussian (R • u)) (gaussianReal R 1) :=
    ⟨by unfold colDot; fun_prop, by rw [Oracle.projection_law _ hu,he]⟩
  exact h.comp measurePreserving_snd


/-- `prop:switch`. Even agreement just almost surely under the
central null is impossible given the negligible disagreement bound. -/
theorem no_switch_of_negligible (hd : Tendsto (fun R => R^2 * D C n hα R) atTop (𝓝 0))
    (ψ : Test (Columns (n+2))) (hw : feasible C n hα ψ) (q₀ : ℝ) :
    ¬ ∀ᵐ p ∂columnsLaw 0 0, q₀ < colSq p.2 → ψ.reject p = (lm (n+2) hα).reject p := by
  obtain ⟨u,hu⟩ := (directions_unit (0 : Fin (n+2))).exists
  have hx (R : ℝ) : ∀ᵐ p ∂columnsLaw 0 (R • u), (colDot u p.2)^2 ≤ colSq p.2 := by
    refine ae_of_all _ fun p => ?_
    exact sub_nonneg.mp (Oracle.perp_mem u p.2 hu).1
  intro hs
  apply no_switch (fun R => columnsLaw 0 (R • u)) (fun _ => ψ)
    (fun _ => (clrtLevel n hα).1) (fun _ => lm (n+2) hα) (constant_pos n hα)
    (Eventually.of_forall (null_disagreement hw hu)) hd (clrt_lm_limit n hα u hu)
    (fun _ p => colDot u p.2) (fun _ p => colSq p.2) (projection u hu) hx q₀
  refine Eventually.of_forall fun R => ?_
  have hac : columnsLaw 0 (R • u) ≪ columnsLaw 0 0 :=
    (Conditional.gaussian_ac _ _).prod (Conditional.gaussian_ac _ _)
  exact hac.ae_le hs



private theorem first_stage_cont (C : Coordinates) (β : ℝ) (χ : Test (Columns (n+2))) :
    Continuous (fun v => power (structuralLaw C (n+2)) χ (β,v)) := by
  let L := fun v : Fin (n+2) → ℝ =>
    ((C.r₁*(β-C.β₀)) • v, (C.r₂+C.r₃*(β-C.β₀)) • v)
  have hL : Continuous L := by unfold L; fun_prop
  have h := (continuous_power χ).comp hL
  simpa only [power,structuralLaw,L,Function.comp_def] using h

/-- Last implication in `prop:switch`. Continuity in the first stage
makes it possible to choose the loss at an identified alternative. -/
theorem loss_of_switch (hd : Tendsto (fun R => R^2 * D C n hα R) atTop (𝓝 0))
    (ψ : Test (Columns (n+2)))
    (hl : Level (structuralLaw C (n+2)) (fun θ => θ.1 = C.β₀) α ψ)
    (q₀ : ℝ) (hs : ∀ᵐ p ∂columnsLaw 0 0, q₀ < colSq p.2 → ψ.reject p = (lm (n+2) hα).reject p) :
    ∃ β π, β ≠ C.β₀ ∧ π ≠ 0 ∧ power (structuralLaw C (n+2)) ψ (β,π) <
      power (structuralLaw C (n+2)) (clrtLevel n hα).1 (β,π) := by
  by_contra! h
  apply no_switch_of_negligible hd ψ _ q₀ hs
  refine (feasible_iff C n hα ψ).mpr ⟨hl,?_⟩
  intro β π hβ
  by_cases hp : π = 0
  · subst π
    have hh : (fun v => power (structuralLaw C (n+2)) (clrtLevel n hα).1 (β,v))
        ≤ᶠ[𝓝[≠] 0] (fun v => power (structuralLaw C (n+2)) ψ (β,v)) :=
      eventually_mem_nhdsWithin.mono fun v hv => h β v hβ hv
    exact le_of_tendsto_of_tendsto
      (((first_stage_cont C β (clrtLevel n hα).1).tendsto 0).mono_left nhdsWithin_le_nhds)
      (((first_stage_cont C β ψ).tendsto 0).mono_left nhdsWithin_le_nhds) hh
  · exact h β π hβ hp

end CLRT.Switch
