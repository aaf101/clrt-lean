module

public import CLRT.ConventionalCalibration
public import CLRT.TheoremTwo
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Fixed-covariance example after `thm:rates`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology ProbabilityTheory
namespace CLRT.Conventional
open Rates FirstOrder

variable {n : ℕ} {α : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}

/-- `thm:rates` below the threshold, for every real power of the radius. -/
theorem rapid (C : Coordinates) (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (ht : α < alphaZero) {w : ℝ → ℝ} (hn : ∀ β, 0 ≤ w β) (hi : (∫ β, w β) = 1)
    (m : ℝ) :
    Tendsto (fun R : ℝ => R^m * G C n hα R) atTop (𝓝 0) ∧
    Tendsto (fun R : ℝ => R^m * I C n hα R) atTop (𝓝 0) ∧
    Tendsto (fun R : ℝ => R^m * A C n hα w R) atTop (𝓝 0) ∧
    Tendsto (fun R : ℝ => R^m * D C n hα R) atTop (𝓝 0) :=
  rapid_of_moments C n hα ht hn hi (ABC.moments C n hα ht).1 (ABC.moments C n hα ht).2 m

/-- `prop:switch` below the threshold, including an identified power loss. -/
theorem switch_below (C : Coordinates) (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (ht : α < alphaZero) : SwitchResult C n hα :=
  switch_of_moments (ABC.moments C n hα ht).2

/-- The gain and its supremum along the local path, at concentration t. -/
def pathGain (hα : α ∈ Ioo (0:ℝ) 1) (u : Fin (n+2) → ℝ) (h t : ℝ)
    (ψ : Test (Columns (n+2))) :=
  gain (structuralLaw figure (n+2) (path u h t)) ψ (clrtLevel n hα).1

def pathSup (hα : α ∈ Ioo (0:ℝ) 1) (u : Fin (n+2) → ℝ) (h t : ℝ) :=
  sSup {r | ∃ ψ, feasible figure n hα ψ ∧ r = pathGain hα u h t ψ}

/-- Common limiting power in the fixed-covariance example after `thm:rates`. -/
theorem path_power (hα : α ∈ Ioo (0:ℝ) 1) (u : Fin (n+2) → ℝ) (hu : colSq u = 1)
    (h : ℝ) (ψ : Test (Columns (n+2))) (hf : feasible figure n hα ψ) :
    Tendsto (fun t => power (structuralLaw figure (n+2)) ψ (path u h t))
      atTop (𝓝 (1-miss (zStar hα) h)) := by
  simpa only [figure,zero_add,one_mul,path,Function.comp_def] using
    (Oracle.local_power n hα figure ψ hf u hu h).comp Real.tendsto_sqrt_atTop

/-- In `eq:uniformsharp`, the same logarithmic limit applies to the fixed witness and to the
supremum over all competitors. Both directions and tests can vary in the
uniform bounds used here. -/
theorem path_limits (hupp : UniformUpper figure n hα) {ψ : Test (Columns (n+2))}
    (hf : feasible figure n hα ψ)
    (hlow : ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ a b : ℝ, ∀ u : Fin (n+2) → ℝ,
      colSq u = 1 → a ≠ 0 → a^2+b^2 = R^2 →
        a^2 * Real.exp (-(1/4+ε)*R^2) ≤
          gain (columnsLaw (a • u) (b • u)) ψ (clrtLevel n hα).1)
    {h : ℝ} (hh : h ≠ 0) (u : ℝ → Fin (n+2) → ℝ) (hu : ∀ t, colSq (u t) = 1) :
    Tendsto (fun t => Real.log (pathGain hα (u t) h t ψ) / t) atTop (𝓝 (-(1/3))) ∧
    Tendsto (fun t => Real.log (pathSup hα (u t) h t) / t) atTop (𝓝 (-(1/3))) := by
  have hp := sq_pos_of_ne_zero hh
  have hb (ε : ℝ) (he : 0 < ε) : ∀ᶠ t : ℝ in atTop,
      let bounds := Icc (Real.exp (-(1/4+ε)*kmsSignal h t))
        (Real.exp (-(1/4-ε)*kmsSignal h t))
      pathGain hα (u t) h t ψ / h^2 ∈ bounds ∧ pathSup hα (u t) h t / h^2 ∈ bounds := by
    filter_upwards [eventually_gt_atTop (0:ℝ),
      (jointRadius_top h).eventually (hupp ε he),
      (jointRadius_top h).eventually (hlow ε he)] with t ht hup hlo
    have hr := (signal_eq h ht.le).trans (radius_sq h ht.le).symm
    have hm : h^2 * Real.exp (-(1/4+ε)*kmsSignal h t) ≤ pathGain hα (u t) h t ψ := by
      rw [pathGain,path_law _ _ ht, ← radius_sq h ht.le]
      exact hlo h (shift h t) (u t) (hu t) hh hr
    have hx (r : ℝ) (hr' : ∃ χ, feasible figure n hα χ ∧ r = pathGain hα (u t) h t χ) :
        r ≤ h^2 * Real.exp (-(1/4-ε)*kmsSignal h t) := by
      obtain ⟨χ,hχ,rfl⟩ := hr'
      rw [pathGain,path_law _ _ ht, ← radius_sq h ht.le]
      exact hup χ hχ h (shift h t) (u t) (hu t) hh hr
    let S := {r | ∃ χ, feasible figure n hα χ ∧ r = pathGain hα (u t) h t χ}
    have hi : pathGain hα (u t) h t ψ ∈ S := ⟨ψ,hf,rfl⟩
    have hb' : BddAbove S := ⟨_,fun r h' => hx r h'⟩
    exact ⟨⟨(le_div_iff₀' hp).mpr hm,(div_le_iff₀' hp).mpr (hx _ hi)⟩,
      ⟨(le_div_iff₀' hp).mpr (hm.trans (le_csSup hb' hi)),
        (div_le_iff₀' hp).mpr (csSup_le ⟨_,hi⟩ hx)⟩⟩
  exact ⟨kms_limit hh (fun ε he => (hb ε he).mono fun _ hr => hr.1),
    kms_limit hh (fun ε he => (hb ε he).mono fun _ hr => hr.2)⟩

/-- Fixed-covariance calibration in the discussion after `thm:rates`.
The common witness from `thm:log` works simultaneously for all nonzero h,
all choices of direction and the disagreement objective. -/
theorem figure_four :
    ∃ ψ : Test Data, ∃ δ : ℝ, Improvement 5 (1/20) 0 (knownRule 3 level_five) ψ δ ∧
      (∀ C, feasible C 3 level_five (asTest ψ 5)) ∧ invariant (asTest ψ 5) ∧
      (∀ S T, (asTest ψ 5).reject (-S,T) = (asTest ψ 5).reject (S,T) ∧
              (asTest ψ 5).reject (S,-T) = (asTest ψ 5).reject (S,T)) ∧
      ∀ u : ℝ → Fin 5 → ℝ, (∀ t, colSq (u t) = 1) →
        Tendsto (fun R => Real.log (disagreement (columnsLaw 0 (R • u R))
          (asTest ψ 5) (asTest (knownRule 3 level_five) 5)) / R^2) atTop (𝓝 (-(1/6))) ∧
        ∀ h : ℝ, h ≠ 0 →
          Tendsto (fun t => Real.log (pathGain (n := 3) level_five (u t) h t
            (asTest ψ 5)) / t) atTop (𝓝 (-(1/3))) ∧
          Tendsto (fun t => Real.log (pathSup (n := 3) level_five (u t) h t) / t)
            atTop (𝓝 (-(1/3))) := by
  obtain ⟨_,_,_,_,hupp,ψ,δ,hψ,hf,hr,hs,hlow,hd⟩ :=
    Upper.theorem_two figure 3 level_five five_percent_lt (gaussianPDFReal_nonneg 0 1)
      (integral_gaussianPDFReal_eq_one 0 one_ne_zero)
  exact ⟨ψ,δ,hψ,hf,hr,hs,fun u hu => ⟨hd u hu,fun _ hh =>
    path_limits hupp (hf figure) hlow hh u hu⟩⟩

/-- `prop:switch` at the threshold used in the example. Coinciding with the LM test
above 160 is incompatible with weak dominance. -/
theorem figure_switch (ψ : Test (Columns 5))
    (hl : Level (structuralLaw figure 5) (fun θ => θ.1 = 0) (1/20) ψ)
    (hs : ∀ᵐ p ∂columnsLaw 0 0, 160 < colSq p.2 → ψ.reject p = (Switch.lm 5 level_five).reject p) :
    ∃ β π, β ≠ 0 ∧ π ≠ 0 ∧ power (structuralLaw figure 5) ψ (β,π) <
      power (structuralLaw figure 5) (clrtLevel 3 level_five).1 (β,π) :=
  (switch_below figure 3 level_five five_percent_lt).loss ψ hl 160 hs

end CLRT.Conventional
