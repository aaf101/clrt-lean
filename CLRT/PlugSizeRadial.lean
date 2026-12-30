module

public import CLRT.PlugSizeCritical
public import CLRT.PolarGaussian
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The rejection region along a Gaussian ray in `sec:plugsize`. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace CLRT.PlugSize
open Real

open Conditional FirstOrder

variable {k n m : ℕ} {b c t x y α γ : ℝ}

variable {p r : Index} {u v S T : Fin (n+1) → ℝ} {σ d : ℝ}

/-- Signed determinant for comparing the statistic to its critical value. -/
def det (p : Index) (Y : Columns (n+1)) : ℝ :=
  let c := critical n p (colSq Y.2)
  colDot Y.1 Y.2 ^ 2 - c*(colSq Y.2+c-colSq Y.1)

theorem det_tendsto {ι : Type*} {l : Filter ι} {w : ι → Index}
    {Y : ι → Columns (n+1)} {X : Columns (n+1)}
    (hw : Tendsto w l (𝓝 p)) (hY : Tendsto Y l (𝓝 X)) :
    Tendsto (fun i => det (w i) (Y i)) l (𝓝 (det p X)) := by
  have h₁ : Continuous (fun Y : Columns (n+1) => colSq Y.2) := by unfold colSq;fun_prop
  have h₂ : Continuous (fun Y : Columns (n+1) => colSq Y.1) := by unfold colSq;fun_prop
  have h₃ : Continuous (fun Y : Columns (n+1) => colDot Y.1 Y.2) := by unfold colDot;fun_prop
  have ht := (h₁.tendsto X).comp hY
  have hc := critical_tendsto n hw ht
  exact (((h₃.tendsto X).comp hY).pow 2).sub
    (hc.mul ((ht.add hc).sub ((h₂.tendsto X).comp hY)))

theorem det_cont (n : ℕ) (p : Index) : Continuous (det (n:=n) p) :=
  continuous_iff_continuousAt.mpr fun _ => det_tendsto tendsto_const_nhds tendsto_id

theorem reject_det (p : Index) (Y : Columns (n+1)) :
    (asTest (levelRule p.2 n) (n+1)).reject Y =
      if 0 < det p Y then 1 else 0 := by
  obtain ⟨S,T⟩ := Y
  rw [level_reject]
  apply if_congr _ rfl rfl
  rw [← not_le,lr_le_iff_det _ _ _ _ (cutoff_positive n p.2 _),not_le]
  exact sub_pos.symm

def rayCut (p : Index) (σ : ℝ) (v T : Fin (n+1) → ℝ) :=
  let c := critical n p (colSq T)
  σ^2*c*(colSq T+c)/(colDot v T ^ 2 + c)

theorem rayCut_pos (p : Index) (hσ : 0 < σ) (v T : Fin (n+1) → ℝ) :
    0 < rayCut p σ v T := by
  have hq : 0 ≤ colSq T := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hc := critical_pos n p (colSq T)
  unfold rayCut
  positivity

theorem rayCut_strict (hσ : 0 < σ) (v T : Fin (n+1) → ℝ) :
    StrictAnti (fun p => rayCut p σ v T) := by
  intro p r hpr
  let c := critical n p (colSq T)
  let d := critical n r (colSq T)
  have hc : 0 < c := critical_pos _ _ _
  have hd : 0 < d := critical_pos _ _ _
  have hcd : d < c := critical_strict n (colSq T) hpr
  have hq : 0 ≤ colSq T := Finset.sum_nonneg fun _ _ => sq_nonneg _
  change σ^2*d*(colSq T+d)/(colDot v T^2+d) < σ^2*c*(colSq T+c)/(colDot v T^2+c)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have h : 0 < σ^2*(c-d)*(c*d+(colSq T+c+d)*colDot v T^2) := by
    have := sub_pos.mpr hcd
    positivity
  linarith only [h]

theorem det_ray (p : Index) (hσ : 0 < σ) (hv : colSq v = 1) (T : Fin (n+1) → ℝ)
    (hd : 0 ≤ d) :
    det p (σ⁻¹ • (√d • v),T) =
      (d-rayCut p σ v T)*(colDot v T^2+critical n p (colSq T))/σ^2 := by
  have he : colDot (σ⁻¹ • (√d • v)) T = σ⁻¹*√d*colDot v T := by
    simp only [colDot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hc := critical_pos n p (colSq T)
  simp only [det,rayCut,he,colSq_smul,hv,mul_pow,sq_sqrt hd]
  field_simp;ring

end CLRT.PlugSize
