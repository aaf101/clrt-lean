module

public import CLRT.PlugSizeRawInvar
public import CLRT.PlugSizeRawLength
public import CLRT.PlugSize
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Null rejection from the original data in `sec:plugsize`. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped MatrixOrder
namespace CLRT.PlugRaw
open Real

open Raw (columnMatrix designEquiv)
open Matrix

variable {k n m N : ℕ} {b c t x y α β₀ γ : ℝ}

variable (Z : Matrix (Fin ((n+1)+m)) (Fin (n+1)) ℝ)
    (hz : Function.Injective Z.mulVec) (β₀ : ℝ)
    (H : Vec ((n+1)+m) ≃ₗᵢ[ℝ] Vec ((n+1)+m))
    (hH : ∀ v, rotate H (Z.mulVec v) = Fin.append (designEquiv Z hz v) 0)
    (hm : 2 ≤ m)

include hH hm

private theorem raw_null_fixed (hγ : γ ∈ Ioo (0:ℝ) 1) (v : Fin (n+1) → ℝ) (Ω : Cov)
    {C : Coordinates} (hc : C.β₀ = β₀) (h₁ : 0 < C.r₁) (h₂ : 0 < C.r₂)
    (hC : (columnMatrix C)ᵀ * Ω.1 * columnMatrix C = 1) :
    power (law Z) (rawRule β₀ H hγ) (β₀,v,Ω) =
      PlugSize.rejection n m hγ (C.r₂ • designEquiv Z hz v) := by
  have he := transfer Z hz β₀ H hH hm (β₀,v,Ω) hc h₁ h₂ hC _
    (base_invar n (by omega : 0 < m) hγ)
  simp only [structuralLaw,hc,sub_self,mul_zero,zero_smul,add_zero] at he
  exact he

/-- Null power depends on the first stage and covariance only through
the product of first-stage strength and the norm of the whitened null row. -/
theorem raw_null (hγ : γ ∈ Ioo (0:ℝ) 1) (v : Fin (n+1) → ℝ) (Ω : Cov)
    {u : Fin (n+1) → ℝ} (hu : colSq u = 1) :
    power (law Z) (rawRule β₀ H hγ) (β₀,v,Ω) =
      PlugSize.rejection n m hγ ((stage Z v * rowLength β₀ Ω) • u) := by
  obtain ⟨C,hc,h₁,h₂,hC⟩ := positive_whitening Ω.val Ω.property β₀
  rw [raw_null_fixed Z hz β₀ H hH hm hγ v Ω hc h₁ h₂ hC]
  apply PlugSize.rejection_rotate m ⟨γ,hγ⟩
  rw [colSq_smul,colSq_smul,hu,mul_one,stage_eq Z hz v,rowLength_eq Ω hc hC,
    mul_pow,sq_abs,strength_sq,mul_comm]

/-- At each fixed covariance the null rejection range is precisely that
of the standardized second mean over the whole instrument space. -/
theorem raw_range (hγ : γ ∈ Ioo (0:ℝ) 1) (Ω : Cov) :
    range (fun v => power (law Z) (rawRule β₀ H hγ) (β₀,v,Ω)) =
      range (PlugSize.rejection n m hγ) := by
  obtain ⟨C,hc,h₁,h₂,hC⟩ := positive_whitening Ω.val Ω.property β₀
  simp_rw [raw_null_fixed Z hz β₀ H hH hm hγ _ Ω hc h₁ h₂ hC]
  ext x
  constructor
  · rintro ⟨v,rfl⟩
    exact mem_range_self _
  rintro ⟨w,rfl⟩
  refine ⟨(designEquiv Z hz).symm (C.r₂⁻¹ • w),?_⟩
  simp only [LinearEquiv.apply_symm_apply,smul_inv_smul₀ h₂.ne']

theorem rawSize_eq (hγ : γ ∈ Ioo (0:ℝ) 1) :
    rawSize Z β₀ (rawRule β₀ H hγ) = PlugSize.size n m γ := by
  rw [rawSize,PlugSize.size_eq n m hγ]
  congr 1
  ext x
  constructor
  · rintro ⟨⟨v,Ω⟩,rfl⟩
    rw [←raw_range Z hz β₀ H hH hm hγ Ω]
    exact mem_range_self v
  let Ω : Cov := ⟨1,PosDef.one⟩
  rw [←raw_range Z hz β₀ H hH hm hγ Ω]
  rintro ⟨v,rfl⟩
  exact mem_range_self (v,Ω)


/-- The direction may vary arbitrarily as the first stage strengthens. -/
theorem raw_limit (hγ : γ ∈ Ioo (0:ℝ) 1) (Ω : Cov) {ι : Type*} {l : Filter ι}
    {v : ι → Fin (n+1) → ℝ} (hv : Tendsto (fun i => stage Z (v i)) l atTop) :
    Tendsto (fun i => power (law Z) (rawRule β₀ H hγ) (β₀,v i,Ω)) l
      (𝓝 (PlugSize.Ftail 1 m (zStar hγ ^ 2))) := by
  obtain ⟨u,hu⟩ := (directions_unit (0:Fin (n+1))).exists
  simp_rw [raw_null Z hz β₀ H hH hm hγ _ Ω hu]
  have hB := hv.atTop_mul_const (rowLength_pos β₀ Ω)
  obtain ⟨l',rfl⟩ := Nat.exists_eq_add_of_le' hm
  exact (PlugSize.strong_limit l' hu
    (tendsto_const_nhds (x:=(⟨γ,hγ⟩ : PlugSize.Index))) tendsto_id).comp hB

theorem raw_overreject (hγ : γ ∈ Ioo (0:ℝ) 1) (Ω : Cov) {ι : Type*} {l : Filter ι}
    {v : ι → Fin (n+1) → ℝ} (hv : Tendsto (fun i => stage Z (v i)) l atTop) :
    ∀ᶠ i in l, γ < power (law Z) (rawRule β₀ H hγ) (β₀,v i,Ω) :=
  (raw_limit Z hz β₀ H hH hm hγ Ω hv).eventually_const_lt
    (PlugSize.Ftail_strict (by omega : 0 < m) hγ)

omit hH in
theorem raw_one (Z₁ : Matrix (Fin (1+m)) (Fin 1) ℝ)
    (hz₁ : Function.Injective Z₁.mulVec)
    (H₁ : Vec (1+m) ≃ₗᵢ[ℝ] Vec (1+m))
    (hH₁ : ∀ v, rotate H₁ (Z₁.mulVec v) = Fin.append (designEquiv Z₁ hz₁ v) 0)
    (hγ : γ ∈ Ioo (0:ℝ) 1) (v : Fin 1 → ℝ) (Ω : Cov) :
    power (law Z₁) (rawRule β₀ H₁ hγ) (β₀,v,Ω) =
      PlugSize.Ftail 1 m (zStar hγ ^ 2) := by
  obtain ⟨u,hu⟩ := (directions_unit (0:Fin 1)).exists
  rw [raw_null Z₁ hz₁ β₀ H₁ hH₁ hm hγ v Ω hu]
  exact PlugSize.rejection_one m ⟨γ,hγ⟩ _

end CLRT.PlugRaw
