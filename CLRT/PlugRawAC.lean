module

public import CLRT.PlugRawTransfer
public import CLRT.PlugSingle
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Matrix
open scoped MatrixOrder
namespace CLRT.PlugRaw
open Conditional (gaussian)
variable {n k m N : ℕ} {a b x z y β₀ γ : ℝ}


theorem column_ac (j : Fin N) (hx : 0 < x) (v : Fin N → ℝ) :
    QuasiMeasurePreserving (fun p => v + x • p) (gaussian 0) (gaussian 0) := by
  have ha := (PlugOne.null_ac j 0 0 hx).map measurable_fst
  simp only [PlugOne.law,zero_div,zero_smul,columnsLaw,Measure.map_map measurable_fst
    (by fun_prop : Measurable (fun p : Columns N => (x • p.1,p.2))),
    measurePreserving_fst.map_eq] at ha
  have hs : QuasiMeasurePreserving (fun p => x • p)
      (gaussian (0 : Fin N → ℝ)) (gaussian 0) := by
    refine ⟨by fun_prop,?_⟩
    have he : (columnsLaw (k := N) 0 0).map Prod.fst = gaussian 0 :=
      measurePreserving_fst.map_eq
    rw [← he,Measure.map_map (by fun_prop) measurable_fst,he]
    exact ha
  have hb : QuasiMeasurePreserving (fun p => v+p) (gaussian 0) (gaussian 0) :=
    ⟨by fun_prop,by rw [shifted_gaussian];exact Conditional.gaussian_ac _ _⟩
  exact hb.comp hs

theorem upper_ac (j : Fin N) (hx : 0 < x) (hy : 0 < y) (z : ℝ) :
    (columnsLaw (k := N) 0 0).map (upper x z y) ≪ columnsLaw 0 0 := by
  apply Measure.AbsolutelyContinuous.mk
  intro A hA he
  have hm : Measurable (upper (k := N) x z y) := by unfold upper;fun_prop
  rw [Measure.map_apply hm hA]
  have he' : ∀ᵐ p ∂columnsLaw (k := N) 0 0, p ∉ A := ae_iff.mpr (by simpa using he)
  have hb := (column_ac j hx 0).ae (Measure.ae_ae_of_ae_prod he')
  have hc : ∀ᵐ p ∂columnsLaw (k := N) 0 0, p ∉ upper x z y ⁻¹' A := by
    refine (Measure.ae_prod_iff_ae_ae (hA.preimage hm).compl).mpr ?_
    filter_upwards [hb] with X hX
    simp only [zero_add] at hX
    exact (column_ac j hy (z • X)).ae hX
  simpa [Set.preimage] using ae_iff.mp hc

theorem center_ac (j : Fin N) (Z : Matrix (Fin N) (Fin k) ℝ) (β₀ : ℝ) (p : Param k) :
    (law Z p).map (center β₀ N) ≪ columnsLaw 0 0 := by
  obtain ⟨C,hc,h₁,h₂,hC⟩ := positive_whitening _ p.2.2.2 β₀
  subst β₀
  let g := upper (k := N) C.r₁⁻¹ (-C.r₃/(C.r₁*C.r₂)) C.r₂⁻¹
  have hg : Measurable g := by unfold g upper; fun_prop
  have he : (center C.β₀ N : Columns N → Columns N) = g ∘ Raw.B C N := by
    funext Y
    rw [Function.comp_apply,upper_B]
    exact (upper_inv C.hr₁ C.hr₂ _ _).symm
  rw [he,← Measure.map_map hg (Raw.B C N).measurable,law,
    Raw.samplingLaw_eq _ p.2.2.2 C hC,Raw.rawLaw_map_B]
  exact Measure.AbsolutelyContinuous.trans
    (((Conditional.gaussian_ac _ _).prod (Conditional.gaussian_ac _ _)).map hg)
    (upper_ac j (inv_pos.mpr h₁) (inv_pos.mpr h₂) _)

end CLRT.PlugRaw

