module

public import CLRT.PlugRawPurifyCDF
public import CLRT.PlugCongruence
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


open RotationAverage

def spin (H : Orthogonal m) (p : Columns k × Columns m) := (p.1,joint H p.2)

theorem spin_preserve (H : Orthogonal m) (s t : Fin k → ℝ) :
    MeasurePreserving (spin H) ((columnsLaw s t).prod (columnsLaw 0 0))
      ((columnsLaw s t).prod (columnsLaw 0 0)) := by
  have h : MeasurePreserving (joint H) (columnsLaw 0 0) (columnsLaw 0 0) := by
    simpa only [zero_smul] using joint_preserves H 0 0 0
  exact (MeasurePreserving.id _).prod h

theorem spin_measurable :
    Measurable (fun p : (Columns k × Columns m) × Orthogonal m => spin p.2 p.1) :=
  (measurable_fst.comp measurable_fst).prodMk
    (joint_measurable.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

theorem spin_average (ψ : Test (Columns k × Columns m)) (s t : Fin k → ℝ) :
    (∫ p, ψ.reject p ∂(columnsLaw s t).prod (columnsLaw 0 0)) =
      ∫ p, ∫ H, ψ.reject (spin H p) ∂uniform m ∂(columnsLaw s t).prod (columnsLaw 0 0) := by
  let F : Test ((Columns k × Columns m) × Orthogonal m) :=
    ⟨fun p => ψ.reject (spin p.2 p.1),ψ.measurable.comp spin_measurable,fun _ => ψ.bounds _⟩
  let μ := (columnsLaw s t).prod (columnsLaw (0 : Fin m → ℝ) 0)
  have he (H : Orthogonal m) : (∫ p, ψ.reject (spin H p) ∂μ) = ∫ p, ψ.reject p ∂μ := by
    rw [← integral_map_of_stronglyMeasurable (spin_preserve H s t).measurable
      ψ.measurable.stronglyMeasurable,(spin_preserve H s t).map_eq]
  rw [integral_integral_swap (F.integrable (μ.prod (uniform m)))]
  change (∫ p, ψ.reject p ∂μ) = ∫ H, ∫ p, ψ.reject (spin H p) ∂μ ∂uniform m
  simp only [he,integral_const,probReal_univ,one_smul]

theorem spin_gram (H : Orthogonal m) (p : Columns k × Columns m) :
    Plug.gram (spin H p) = Plug.gram p := by
  have hs (X : Fin m → ℝ) : colSq (act H X) = colSq X := by
    simpa [act,colSq,colDot,sq] using rotate_dot (Unitary.linearIsometryEquiv H) X X
  simp only [Plug.gram,spin,Plug.scatter,joint,Prod.map,hs]
  simp only [act,rotate_dot]

theorem spin_direction (H : Orthogonal m) (X : Fin m → ℝ) :
    direction (act H X) = act H (direction X) := by
  have hs : colSq (act H X) = colSq X := by
    simpa [act,colSq,colDot,sq] using rotate_dot (Unitary.linearIsometryEquiv H) X X
  rw [direction,hs,direction,act,rotate_smul]

theorem scale_direction (hx : 0 < x) (X : Fin m → ℝ) :
    direction (x • X) = direction X := by
  rw [direction,colSq_smul,sqrt_mul (sq_nonneg _),sqrt_sq hx.le,_root_.mul_inv_rev,smul_smul,
    mul_assoc,inv_mul_cancel₀ hx.ne',mul_one]
  rfl

end CLRT.PlugRaw

