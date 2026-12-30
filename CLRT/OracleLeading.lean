module

public import CLRT.OracleSlice
public import CLRT.OracleRadius
public import CLRT.OracleMajorant
public import CLRT.OracleAverage
public import CLRT.OracleWAP

@[expose] public section
noncomputable section
open MeasureTheory Set ProbabilityTheory Filter Topology
namespace CLRT.Oracle
open Conditional (gaussian)
open FirstOrder Inversion

variable {n : ℕ} {α : ℝ}

private def leading (n : ℕ) (z a : ℝ) (u : Fin (n+2) → ℝ) (p : Columns (n+2)) : ℝ :=
  (gaussianPDFReal 0 1 (z+a) - gaussianPDFReal 0 1 (z-a)) * (a * (-perp u p.2/2)) +
  (gaussianPDFReal 0 1 (z+a) + gaussianPDFReal 0 1 (z-a)) * (z * (((n:ℝ)+1)-perp u p.1)/2)

private theorem slice_limit (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (u : Fin (n+2) → ℝ) (hu : colSq u = 1) (a : ℝ) (p : Columns (n+2))
    {ι : Type*} {l : Filter ι} {b : ι → ℝ} (hb : Tendsto (fun i => |b i|) l atTop) :
    Tendsto (fun i => (b i)^2 * (sliceError n α a (b i) u p - miss (zStar hα) a)) l
      (𝓝 (leading n (zStar hα) a u p)) := by
  let T := fun i => b i • u + p.2
  let r := fun i => radius n α (colSq (T i)) (perp (lineUnit (T i)) (a • u + p.1))
  have ht := length_top u p.2 hu hb
  have hd := residual_limit u p.2 p.1 a hu hb
  have hr : Tendsto (fun i => (b i)^2 * (r i - zStar hα)) l
      (𝓝 (zStar hα * (((n:ℝ)+1)-perp u p.1)/2)) := by
    have h := (length_ratio u p.2 hu hb).mul (radius_limit n hα ht hd)
    rw [one_mul] at h
    refine h.congr' ?_
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with i hi
    dsimp [r,T]
    rw [← mul_assoc,div_mul_cancel₀ _ hi.ne']
  have hv : Tendsto (fun i => (b i)^2 * (a * cosLine u (T i) - a)) l
      (𝓝 (a * (-perp u p.2/2))) := by
    refine ((angle_limit u p.2 hu hb).const_mul a).congr ?_
    intro i
    unfold T
    ring
  have hq : Tendsto (fun i => (b i)^2) l atTop := by
    simpa only [← sq,sq_abs] using hb.atTop_mul_atTop₀ hb
  exact miss_expansion hq (zStar_spec hα).1.le (Eventually.of_forall fun _ =>
    Real.sqrt_nonneg _) hv hr


private theorem leading_integral (n : ℕ) (u : Fin (n+2) → ℝ) (hu : colSq u = 1)
    (z a : ℝ) :
    (∫ p, leading n z a u p ∂columnsLaw 0 0) =
      ((n:ℝ)+1)/2 * (a * (gaussianPDFReal 0 1 (z-a) - gaussianPDFReal 0 1 (z+a))) := by
  let μ := gaussian (0 : Fin (n+2) → ℝ)
  let x := gaussianPDFReal 0 1 (z+a)
  let y := gaussianPDFReal 0 1 (z-a)
  have hs := (perp_integrable u hu).comp_fst μ
  have ht := (perp_integrable u hu).comp_snd μ
  have h₁ : (∫ p : Columns (n+2), perp u p.1 ∂μ.prod μ) = (n:ℝ)+1 := by
    rw [integral_prod _ hs]
    simp only [integral_const,probReal_univ,one_smul,perp_integral u hu]
    push_cast
    ring
  have h₂ : (∫ p : Columns (n+2), perp u p.2 ∂μ.prod μ) = (n:ℝ)+1 := by
    rw [integral_prod_symm _ ht]
    simp only [integral_const,probReal_univ,one_smul,perp_integral u hu]
    push_cast
    ring
  have e : leading n z a u = fun p => ((y-x)*a/2)*perp u p.2 +
      ((x+y)*z/2)*((n:ℝ)+1) - ((x+y)*z/2)*perp u p.1 := by
    funext p
    unfold leading x y
    ring
  rw [e]
  change (∫ p : Columns (n+2), _ ∂μ.prod μ) = _
  have hi : Integrable (fun p : Columns (n+2) =>
      ((y-x)*a/2)*perp u p.2 + ((x+y)*z/2)*((n:ℝ)+1)) (μ.prod μ) :=
    (ht.const_mul _).add (integrable_const _)
  rw [integral_sub hi (hs.const_mul _),
    integral_add (ht.const_mul _) (integrable_const _), integral_const_mul,integral_const_mul,
    integral_const_mul,h₁,h₂,integral_const,probReal_univ,one_smul]
  unfold x y
  ring


/-- Exact fixed-shift constant in `sec:direction` and `sec:dirproof`.
The limit allows the second mean to change signs arbitrarily. -/
theorem direction_limit (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (u : Fin (n+2) → ℝ) (hu : colSq u = 1) (a : ℝ) :
    Tendsto (fun b => b^2 * (1 - meanPower (knownRule n hα) a b u - miss (zStar hα) a))
      (comap (fun b : ℝ => |b|) atTop)
      (𝓝 (((n:ℝ)+1)/2 * (a * (gaussianPDFReal 0 1 (zStar hα - a) -
        gaussianPDFReal 0 1 (zStar hα + a))))) := by
  let l := comap (fun b : ℝ => |b|) atTop
  have hb : Tendsto (fun b : ℝ => |b|) l atTop := tendsto_comap
  obtain ⟨K,hK,h⟩ := radius_rate n hα
  obtain ⟨g,hi,hg⟩ := majorant n hα u hu a (radius n α) (fun _ _ => Real.sqrt_nonneg _) hK h
  let F := fun (b : ℝ) p => b^2 * (sliceError n α a b u p - miss (zStar hα) a)
  have he (b : ℝ) : (∫ p, F b p ∂columnsLaw 0 0) =
      b^2 * (1 - meanPower (knownRule n hα) a b u - miss (zStar hα) a) := by
    unfold F
    rw [integral_const_mul,integral_sub (slice_integrable n hα a b u) (integrable_const _),
      integral_const,probReal_univ,one_smul,slice_eq]
  simp_rw [← he, ← leading_integral n u hu (zStar hα) a]
  apply tendsto_integral_filter_of_dominated_convergence g
  · exact Eventually.of_forall fun b =>
      ((((slice_integrable n hα a b u).sub (integrable_const _)).const_mul _).aestronglyMeasurable)
  · filter_upwards [hb.eventually (eventually_gt_atTop 0)] with b hpos
    exact ae_of_all _ (hg b (abs_pos.mp hpos))
  · exact hi
  · exact ae_of_all _ fun p => slice_limit n hα u hu a p (b := id) hb


/-- Exact average constant in `sec:direction`. Rotation invariance lets
us evaluate the directional advantage at any fixed unit vector. -/
theorem direction_average_limit (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (C : Coordinates) {w : ℝ → ℝ} (hw : Measurable w) (hn : ∀ β, 0 ≤ w β)
    (hi : (∫ β, w β) = 1) (hc : ContinuousAt w C.β₀)
    (u : Fin (n+2) → ℝ) (hu : colSq u = 1) :
    Tendsto (fun R : ℝ => R^3 * ∫ β, (1 - meanPower (knownRule n hα)
      (R*(coefficient C β).1) (R*(coefficient C β).2) u -
      miss (zStar hα) (R*(coefficient C β).1)) * w β) atTop
      (𝓝 (((n:ℝ)+1) * zStar hα * (|C.r₂/C.r₁| * w C.β₀))) :=
  average_limit n hα C hw hn hi hc u hu (direction_limit n hα u hu)

end CLRT.Oracle
