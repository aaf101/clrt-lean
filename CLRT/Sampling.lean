module

public import CLRT.WhiteningMatrix

/-!
# From i.i.d. Gaussian rows to the two whitened columns

This file equates the constructive definition of the raw law to the
product of the bivariate Gaussian row errors specified in Section 2.1.
-/

@[expose] public section
noncomputable section
open Matrix MeasureTheory ProbabilityTheory WithLp
open scoped MatrixOrder
namespace CLRT.Raw

abbrev Cov := Matrix (Fin 2) (Fin 2) ℝ

private theorem standard_map {O : Cov} (ho : Oᵀ * O = 1) :
    (stdGaussian (Vec 2)).map (toEuclideanCLM (𝕜 := ℝ) O) = stdGaussian (Vec 2) := by
  have hn (x : Vec 2) : ‖toEuclideanCLM (𝕜 := ℝ) O x‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs,sq_abs]
    simp only [sq]
    change (O *ᵥ x.ofLp) ⬝ᵥ (O *ᵥ x.ofLp) = x.ofLp ⬝ᵥ x.ofLp
    rw [← vecMul_transpose O x.ofLp,← dotProduct_mulVec (x.ofLp) Oᵀ,vecMul_transpose,
      mulVec_mulVec,ho,one_mulVec]
  let H : Vec 2 →ₗᵢ[ℝ] Vec 2 := ⟨(toEuclideanCLM (𝕜 := ℝ) O).toLinearMap,hn⟩
  exact stdGaussian_map (H.toLinearIsometryEquiv rfl)


private abbrev act (O : Cov) := toEuclideanCLM (𝕜 := ℝ) O

private theorem row_mvn (Ω : Cov) (hΩ : Ω.PosDef) (C : Coordinates)
    (hc : (columnMatrix C)ᵀ * Ω * columnMatrix C = 1) :
    (stdGaussian (Vec 2)).map (act (columnMatrix C)⁻¹ᵀ) = multivariateGaussian 0 Ω := by
  let A := columnMatrix C
  let S := CFC.sqrt Ω
  have hS : Sᵀ = S := by
    have hs : S.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Ω)
    simpa [IsHermitian] using hs.1
  let O := Aᵀ * S
  have ho : Oᵀ * O = 1 := by
    apply mul_eq_one_comm.mp
    unfold O
    rw [transpose_mul,transpose_transpose,hS,← Matrix.mul_assoc,Matrix.mul_assoc Aᵀ S S,
      CFC.sqrt_mul_sqrt_self Ω hΩ.posSemidef.nonneg]
    exact hc
  have he : A⁻¹ᵀ * O = S := by
    rw [show O = Aᵀ*S from rfl,← Matrix.mul_assoc,← transpose_mul,
      mul_nonsing_inv _ (columnMatrix_unit C),transpose_one,one_mul]
  have h := congrArg (Measure.map (act A⁻¹ᵀ)) (standard_map ho)
  rw [Measure.map_map (act A⁻¹ᵀ).continuous.measurable (act O).continuous.measurable] at h
  refine h.symm.trans ?_
  unfold multivariateGaussian
  simp only [zero_add]
  change (stdGaussian (Vec 2)).map (act A⁻¹ᵀ ∘ act O) = (stdGaussian (Vec 2)).map (act S)
  conv_rhs => rw [← he,act,map_mul]
  rfl


def rowVec (p : ℝ × ℝ) : Vec 2 := toLp 2 ![p.1,p.2]

private theorem rowVec_map :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map rowVec = stdGaussian (Vec 2) := by
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)
  have he := (measurePreserving_piFinTwo (fun _ : Fin 2 => gaussianReal 0 1)).symm e
  have h : rowVec = toLp 2 ∘ e.symm := by
    funext p
    apply WithLp.ofLp_injective 2
    funext i
    fin_cases i <;> rfl
  rw [h,← Measure.map_map (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).measurable
    e.symm.measurable,he.map_eq,map_pi_eq_stdGaussian]

private theorem rowVec_meas : Measurable rowVec := by
  have h : Measurable (fun p : ℝ × ℝ => ![p.1,p.2]) := by
    apply Measurable.of_eval
    intro i
    fin_cases i
    · exact measurable_fst
    · exact measurable_snd
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).measurable.comp h

def rows {N : ℕ} (Y : Columns N) : Fin N → Vec 2 :=
  fun i => rowVec (Y.1 i,Y.2 i)

private theorem rows_meas (N : ℕ) : Measurable (@rows N) := by
  exact Measurable.of_eval fun i => rowVec_meas.comp
    (((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd))

/-- The independent standard columns, regrouped by row and transformed
by B⁻¹, give precisely the independent Gaussian disturbances of
`eq:experiment`. -/
theorem row_errors (N : ℕ) (Ω : Cov) (hΩ : Ω.PosDef) (C : Coordinates)
    (hc : (columnMatrix C)ᵀ * Ω * columnMatrix C = 1) :
    (columnsLaw 0 0).map (rows ∘ (B C N).symm) =
      Measure.pi (fun _ : Fin N => multivariateGaussian 0 Ω) := by
  let g := gaussianReal 0 1
  let T := act (columnMatrix C)⁻¹ᵀ ∘ rowVec
  have hm : Measurable T := (act _).continuous.measurable.comp rowVec_meas
  have he : (g.prod g).map T = multivariateGaussian 0 Ω := by
    unfold T g
    rw [← Measure.map_map (act _).continuous.measurable rowVec_meas,rowVec_map,row_mvn Ω hΩ C hc]
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin N)
  have hr : MeasurePreserving e (Measure.pi fun _ => g.prod g) (columnsLaw 0 0) :=
    measurePreserving_arrowProdEquivProdArrow _ _ _ (fun _ => g) (fun _ => g)
  have hid : rows ∘ (B C N).symm ∘ e = fun x i => T (x i) := by
    funext x i
    apply WithLp.ofLp_injective 2
    change ![((B C N).symm (e x)).1 i, ((B C N).symm (e x)).2 i] =
      (columnMatrix C)⁻¹ᵀ *ᵥ ![(x i).1,(x i).2]
    rw [B_symm_row,mulVec_transpose]
    rfl
  have : IsProbabilityMeasure ((g.prod g).map T) := by rw [he]; infer_instance
  rw [← hr.map_eq,Measure.map_map ((rows_meas N).comp (B C N).symm.measurable) e.measurable,
    Function.comp_assoc,hid,Measure.pi_map_pi (f := fun _ => T)
      (fun _ => hm.aemeasurable)]
  simp only [he]


variable {N k : ℕ}

/-- Section 2.1. The observed columns of Y with independent rows of
errors distributed as N₂(0,Ω). This definition uses no whitening choice. -/
def samplingLaw (Ω : Cov) (Z : Matrix (Fin N) (Fin k) ℝ)
    (p : ℝ × (Fin k → ℝ)) : Measure (Columns N) :=
  (Measure.pi fun _ : Fin N => multivariateGaussian 0 Ω).map fun V =>
    (p.1 • Z.mulVec p.2,Z.mulVec p.2) +
    ((fun i => (V i).ofLp 0),(fun i => (V i).ofLp 1))

theorem samplingLaw_eq (Ω : Cov) (hΩ : Ω.PosDef) (C : Coordinates)
    (hc : (columnMatrix C)ᵀ * Ω * columnMatrix C = 1) (Z : Matrix (Fin N) (Fin k) ℝ) :
    samplingLaw Ω Z = rawLaw C Z := by
  have he : Measurable (fun V : Fin N → Vec 2 =>
      ((fun i => (V i).ofLp 0),(fun i => (V i).ofLp 1))) := by
    apply Measurable.prodMk <;> apply Measurable.of_eval <;> intro i
    · exact (measurable_pi_apply (0:Fin 2)).comp
        ((PiLp.continuous_ofLp 2 _).measurable.comp (measurable_pi_apply i))
    · exact (measurable_pi_apply (1:Fin 2)).comp
        ((PiLp.continuous_ofLp 2 _).measurable.comp (measurable_pi_apply i))
  funext p
  rw [samplingLaw,← row_errors N Ω hΩ C hc,Measure.map_map (by exact measurable_const.add he)
    ((rows_meas N).comp (B C N).symm.measurable)]
  rfl

end CLRT.Raw
