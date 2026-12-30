module
public import CLRT.AnnulusGain
import all CLRT.Rotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

import Mathlib.Tactic.FieldSimp

/-! Why the mixtures in `sec:rapid` reduce to (t,y,d). -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Real
namespace CLRT.Annulus

open Conditional (gaussian)
variable {k n : ℕ} {α : ℝ}
open WithLp
open scoped RealInnerProductSpace

private theorem rotate_sq (H : Vec k ≃ₗᵢ[ℝ] Vec k) (v : Fin k → ℝ) :
    colSq (rotate H v) = colSq v := by
  rw [←norm_sq_col,← norm_sq_col,rotate,toLp_ofLp,H.norm_map]

private theorem simultaneous {S T U V : Fin k → ℝ} (hs : colSq S = colSq U)
    (ht : colSq T = colSq V) (hd : colDot T S = colDot V U) :
    ∃ H : Vec k ≃ₗᵢ[ℝ] Vec k, rotate H S = U ∧ rotate H T = V := by
  obtain ⟨G,hG⟩ := rotate_exists T V ht
  let x : Vec k := toLp 2 (rotate G S)
  let y : Vec k := toLp 2 U
  have hn : ‖x‖ = ‖y‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    unfold x y
    rw [norm_sq_col,norm_sq_col,rotate_sq,hs]
  have ho : (toLp 2 V : Vec k) ∈ (ℝ ∙ (x-y))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left,inner_sub_right,sub_eq_zero]
    change inner ℝ (toLp 2 V : Vec k) (toLp 2 (rotate G S)) = inner ℝ (toLp 2 V : Vec k) (toLp 2 U)
    rw [←CLRT.dot_eq,←CLRT.dot_eq,←hd,←hG,rotate_dot]
  let H := (ℝ ∙ (x-y))ᗮ.reflection
  refine ⟨G.trans H,?_,?_⟩
  · have he : H x = y := Submodule.reflection_sub hn
    change (H (G (toLp 2 S))).ofLp = U
    have hx : x = G (toLp 2 S) := rfl
    rw [←hx,he]
  · change rotate H (rotate G T) = V
    rw [hG]
    have he : H (toLp 2 V) = toLp 2 V := Submodule.reflection_mem_subspace_eq_self ho
    rw [rotate,he,ofLp_toLp]

structure SymmetricKernel (K : Columns k → ℝ) : Prop where
  meas : Measurable K
  neg (S T) : K (-S,T) = K (S,T)
  orth (H : Vec k ≃ₗᵢ[ℝ] Vec k) (S T) : K (rotate H S,rotate H T) = K (S,T)

variable {K : Columns k → ℝ}

theorem same_gram (h : SymmetricKernel K) {S T U V : Fin k → ℝ}
    (hs : colSq S = colSq U) (ht : colSq T = colSq V)
    (hd : colDot T S ^ 2 = colDot V U ^ 2) : average K (S,T) = average K (U,V) := by
  have h₁ {W : Fin k → ℝ} (hw : colSq W = colSq U) (he : colDot T W = colDot V U) :
      average K (W,T) = average K (U,V) := by
    obtain ⟨H,rfl,rfl⟩ := simultaneous hw ht he
    have hm : Measurable (fun Z => K (rotate H W,rotate H T+Z)) :=
      h.meas.comp (measurable_const.prodMk (measurable_const.add measurable_id))
    have hm' := integral_map_of_stronglyMeasurable (μ := gaussian 0) (rotate_measurable H)
      hm.stronglyMeasurable
    rw [rotate_gaussian] at hm'
    simp_rw [← rotate_add,h.orth] at hm'
    exact hm'.symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hd with he|he
  · exact h₁ hs he
  have hh := h₁ (W := -S) (by simpa [colSq] using hs) (by
    simp only [colDot,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib] at he ⊢
    exact neg_eq_iff_eq_neg.mpr he)
  simpa only [average,h.neg] using hh

theorem tilted_symmetric {f : ℝ → ℝ} (hf : Measurable f) (a : ℝ) :
    SymmetricKernel (tilted (k := k) a f) := by
  refine ⟨by unfold tilted Scalar.ratio strength direction colDot colSq; fun_prop,?_,?_⟩
  · intro S T
    simp [tilted,Scalar.ratio,colDot,mul_neg,Finset.sum_neg_distrib]
  · intro H S T
    simp only [tilted,strength,direction,rotate_sq,←rotate_smul,rotate_dot]

theorem quadratic_symmetric {f : ℝ → ℝ} (hf : Measurable f) :
    SymmetricKernel (quadratic (k := k) f) := by
  refine ⟨by unfold quadratic strength colDot colSq; fun_prop,?_,?_⟩
  · intro S T
    simp [quadratic,colDot,mul_neg,Finset.sum_neg_distrib]
  · intro H S T
    simp only [quadratic,strength,rotate_sq,rotate_dot]

def plane (n : ℕ) (a b : ℝ) : Fin (n+2) → ℝ := Pi.single 0 a + Pi.single 1 b

theorem plane_dot (v : Fin (n+2) → ℝ) (a b : ℝ) :
    colDot v (plane n a b) = v 0 * a + v 1 * b := by
  simp [plane,colDot,Pi.single_apply,mul_add,Finset.sum_add_distrib,mul_ite]

theorem plane_sq (n : ℕ) (a b : ℝ) : colSq (plane n a b) = a^2+b^2 := by
  rw [show colSq (plane n a b) = colDot (plane n a b) (plane n a b) by simp [colSq,colDot,sq],
    plane_dot]
  simp [plane,sq]

def reduced (K : Columns (n+2) → ℝ) (t y d : ℝ) :=
  average K (plane n √y √d,Pi.single 0 t)

theorem reduce {K : Columns (n+2) → ℝ} (h : SymmetricKernel K) (S T : Fin (n+2) → ℝ)
    {t y d : ℝ} (hy : 0 ≤ y) (hd : 0 ≤ d) (hs : colSq S = y+d)
    (ht : colSq T = t^2) (hz : colDot T S ^ 2 = t^2*y) :
    average K (S,T) = reduced K t y d := by
  apply same_gram h
  · rw [hs,plane_sq,sq_sqrt hy,sq_sqrt hd]
  · rw [ht]; simp [colSq,Pi.single_apply,ite_pow]
  · rw [hz,plane_dot]
    simp [mul_pow,sq_sqrt hy]

end CLRT.Annulus
