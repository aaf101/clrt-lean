module

public import CLRT.PolarChangeFrame
public import CLRT.PolarChangeSigned
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
namespace CLRT.Favor
open Real Oracle FirstOrder
open Conditional (gaussian)
variable {n k : ℕ} {α a b q y d c C t A Y δ K : ℝ}

variable {H : Frame n} {N : Fin (n+2) → ℝ}

def tailIn (H : Frame n) (u : Fin (n+2) → ℝ) :=
  (splitColumn (n+1) (rotate H.symm u)).2

theorem choose_frame (N : Fin (n+2) → ℝ) (hN : colSq N = 1) :
    ∃ H : Frame n, rotate H (axis n) = N := by
  apply rotate_exists
  rw [hN]
  simp [colSq,axis,Pi.single_apply,ite_pow]

theorem field_orth (g : ℝ → ℝ) (N : Fin (n+2) → ℝ) (hN : colSq N = 1) :
    colDot N (field n g N) = 0 := by
  have hx : colDot N (axis n) = N 0 := by simp [axis,colDot,Pi.single_apply,mul_ite]
  have h : colDot N (field n g N) =
      g (N 0) * (colDot N (axis n) - N 0 * colSq N) := by
    simp only [field,colDot,colSq,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,
      Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h,hx,hN,mul_one,sub_self,mul_zero]

private theorem symm_dot (H : Frame n) (u v : Fin (n+2) → ℝ) :
    colDot (rotate H.symm u) v = colDot u (rotate H v) := by
  rw [← rotate_dot H]
  simp [rotate]

private theorem head_eq (hH : rotate H (axis n) = N) (u : Fin (n+2) → ℝ) :
    (splitColumn (n+1) (rotate H.symm u)).1 = colDot N u := by
  rw [← hH,← rotate_dot H.symm]
  simp only [rotate,WithLp.toLp_ofLp,LinearIsometryEquiv.symm_apply_apply]
  simp [splitColumn,colDot,Pi.single_apply,axis,ite_mul]

private theorem split_dot (u v : Fin (k+1) → ℝ) :
    colDot u v = (splitColumn k u).1 * (splitColumn k v).1 +
      colDot (splitColumn k u).2 (splitColumn k v).2 :=
  Fin.sum_univ_succAbove (fun i => u i * v i) 0

theorem tail_dot (hH : rotate H (axis n) = N) (u v : Fin (n+2) → ℝ) :
    colDot (tailIn H u) (tailIn H v) = colDot u v - colDot N u * colDot N v := by
  have he := split_dot (rotate H.symm u) (rotate H.symm v)
  rw [rotate_dot,head_eq hH,head_eq hH] at he
  exact (eq_sub_of_add_eq' he.symm)

theorem tail_sq (hH : rotate H (axis n) = N) (u : Fin (n+2) → ℝ) :
    colSq (tailIn H u) = colSq u - (colDot N u)^2 := by
  simpa only [colSq,colDot,sq] using tail_dot hH u u

theorem build_dot (hH : rotate H (axis n) = N)
    (u : Fin (n+2) → ℝ) (y : ℝ) (v : Fin (n+1) → ℝ) (d : ℝ) :
    colDot u (build H y v d) =
      sqrt y * colDot N u + sqrt d * colDot (tailIn H u) v := by
  rw [build,← symm_dot,split_dot,head_eq hH,MeasurableEquiv.apply_symm_apply]
  simp only [tailIn,colDot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,Finset.sum_mul]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => by ring)
    (Finset.sum_congr rfl fun _ _ => by ring)

theorem build_axial (hH : rotate H (axis n) = N)
    (y : ℝ) (v : Fin (n+1) → ℝ) (d : ℝ) :
    colDot N (build H y v d) = sqrt y := by
  rw [← hH,build,rotate_dot]
  have hh : ((splitColumn (n+1)).symm (sqrt y,sqrt d • v)) 0 = sqrt y :=
    congrArg Prod.fst ((splitColumn (n+1)).apply_symm_apply (sqrt y,sqrt d • v))
  simp [axis,colDot,Pi.single_apply,ite_mul,hh]

theorem build_perp (hH : rotate H (axis n) = N) (y : ℝ)
    (v : Fin (n+1) → ℝ) (hv : colSq v = 1) (hd : 0 ≤ d) :
    perp N (build H y v d) = d := by
  rw [perp,← tail_sq hH]
  have hh : tailIn H (build H y v d) = sqrt d • v := by
    unfold tailIn build
    simp [rotate]
  rw [hh,colSq_smul,hv,mul_one,sq_sqrt hd]

theorem field_proj (hH : rotate H (axis n) = N)
    {W : Fin (n+2) → ℝ} (hW : colDot N W = 0)
    (y : ℝ) (v : Fin (n+1) → ℝ) (hd : 0 < d) :
    colDot W (build H y v d) / sqrt d = colDot (tailIn H W) v := by
  rw [build_dot hH,hW,mul_zero,zero_add,mul_div_cancel_left₀ _ (sqrt_pos.mpr hd).ne']

end CLRT.Favor

