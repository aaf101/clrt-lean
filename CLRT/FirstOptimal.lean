module

public import CLRT.FirstProfiles
public import CLRT.FirstPair
public import CLRT.FirstDensityBounds
public import CLRT.FirstLimit

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology
namespace CLRT.FirstOrder

/-- Both limits in `prop:firstorder`. The infimum is taken separately at
each radius, over every measurable randomized level test. The conclusion
also allows a continuous density vanishing at the null. -/
theorem optimal (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (C : Coordinates) {w : ℝ → ℝ}
    (hw : Measurable w) (hn : ∀ β, 0 ≤ w β) (hi : (∫ β, w β) = 1) (hc : ContinuousAt w C.β₀) :
    Tendsto (fun R => R * averageError C w (clrtLevel n hα).1 R) atTop
      (𝓝 (2*zStar hα*|C.r₂/C.r₁| * w C.β₀)) ∧
    Tendsto (fun R => R * ⨅ ψ : LevelTest (n+2) α, averageError C w ψ.1 R) atTop
      (𝓝 (2*zStar hα*|C.r₂/C.r₁| * w C.β₀)) := by
  obtain ⟨ε,B,p,hp⟩ := coefficient_density C hw hn hc
  obtain ⟨K,γ,hK,hγ,h⟩ := avg_envelope n hα
  rw [mul_assoc (2*zStar hα),← hp.value]
  refine first_order (clrtLevel n hα) hp.density (zStar_spec hα).1.le
    (fun ψ => localMiss C ψ.1) (fun ψ => averageError C w ψ.1)
    (fun ψ R _ => localMiss_meas C ψ.1 R) (fun ψ R _ a => avgMiss_mem _ _) ?_ ?_
    hK.le hγ (show 0 < γ*ε^2 from mul_pos hγ (sq_pos_of_pos hp.pos)) ?_ ?_ ?_
  · intro ψ R _ a ha _ _
    exact local_pair 0 C ψ.1 (fun b u hu => paired_columns n hα ψ.1 ψ.2 ha b u hu)
  · intro ψ R hR
    simp_rw [localMiss_scaled C _ hR]
    exact hp.lower hn hi (profile_meas ψ.1 R) (fun _ => avgMiss_mem _ _)
  · intro R _ a
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ localMiss C (clrtLevel n hα).1 R a from
      (avgMiss_mem _ _).1)]
    exact h a _
  · intro a
    exact avg_limit 0 C _ _ _ (fun u hu => miss_limit (n+1) hα u hu a (branch_abs_atTop C a))
  · intro R hR
    simp_rw [localMiss_scaled C _ hR]
    exact hp.upper hn hi (profile_meas _ R) (fun _ => avgMiss_mem _ _) hK.le hγ
      (fun x => h (R*x.1) (R*x.2))


/-- `prop:firstorder`, written in terms of one minus the WAP and the
limiting chi-square critical value. -/
theorem proposition_two (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    {c : ℝ} (hc : 0 < c) (he : (chiSqLaw 1).real (Iic c) = 1-α)
    (C : Coordinates) {w : ℝ → ℝ} (hw : Measurable w) (hn : ∀ β, 0 ≤ w β)
    (hi : (∫ β, w β) = 1) (hcont : ContinuousAt w C.β₀) :
    Tendsto (fun R => R * (1 - fixedWAP C w (clrtLevel n hα).1 R)) atTop
      (𝓝 (2*Real.sqrt c*|C.r₂/C.r₁| * w C.β₀)) ∧
    Tendsto (fun R => R * ⨅ ψ : LevelTest (n+2) α, 1 - fixedWAP C w ψ.1 R) atTop
      (𝓝 (2*Real.sqrt c*|C.r₂/C.r₁| * w C.β₀)) := by
  have e : c = zStar hα ^ 2 :=
    (chiCalibration 0).strict.injOn hc.le (sq_nonneg _) (he.trans (zStar_cdf hα).symm)
  simpa only [e, Real.sqrt_sq (zStar_spec hα).1.le, error_eq C hi] using
    optimal n hα C hw hn hi hcont


open ProbabilityTheory

/-- The normalization in the last sentence of `prop:firstorder` allows
any value of the endogeneity parameter. -/
theorem chj_limit (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (δ : ℝ) :
    let C : Coordinates := ⟨0,1,1,-δ,one_ne_zero,one_ne_zero⟩
    let w := gaussianPDFReal 0 1
    Tendsto (fun R => R * averageError C w (clrtLevel n hα).1 R) atTop
      (𝓝 (2*zStar hα / Real.sqrt (2*Real.pi))) ∧
    Tendsto (fun R => R * ⨅ ψ : LevelTest (n+2) α, averageError C w ψ.1 R) atTop
      (𝓝 (2*zStar hα / Real.sqrt (2*Real.pi))) := by
  let C : Coordinates := ⟨0,1,1,-δ,one_ne_zero,one_ne_zero⟩
  have hh : ContinuousAt (gaussianPDFReal 0 1) C.β₀ := by
    rw [gaussianPDFReal_def]
    fun_prop
  have eq : 2*zStar hα*|C.r₂/C.r₁| * gaussianPDFReal 0 1 C.β₀ =
      2*zStar hα / Real.sqrt (2*Real.pi) := by
    simp [C,gaussianPDFReal,div_eq_mul_inv]
  simpa only [eq] using optimal n hα C (measurable_gaussianPDFReal 0 1)
    (gaussianPDFReal_nonneg 0 1) (integral_gaussianPDFReal_eq_one 0 one_ne_zero) hh

end CLRT.FirstOrder
