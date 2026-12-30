module

public import CLRT.AndersonRatio
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Full conditional support in `sec:fixedR`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace CLRT.Anderson
open Real Conditional

variable {n k : ℕ} {x q z c s t R α : ℝ}

private theorem represent (T : Fin (n+2) → ℝ) (hq : 0 < colSq T)
    (hx : z^2 ≤ x*colSq T) : ∃ S, colSq S = x ∧ colDot S T = z := by
  let q := colSq T
  let v := aligned (0:Fin (n+1)) (x-z^2/q)
  let W : Fin (n+2) → ℝ := Fin.cons (z/√q) v
  have hv : colSq v = x-z^2/q := by
    have h : 0 ≤ x-z^2/q := sub_nonneg.mpr ((div_le_iff₀ hq).mpr hx)
    simpa [v,colSq,aligned,ite_pow] using sq_sqrt h
  have hw : colSq W = x := by
    unfold colSq
    rw [Fin.sum_univ_succ]
    change (z/√q)^2 + colSq v = _
    rw [hv,div_pow,sq_sqrt hq.le]
    ring
  obtain ⟨H,hH⟩ := rotate_exists (aligned 0 q) T (aligned_sq _ _)
  refine ⟨rotate H W,?_,?_⟩
  · have he : colSq (rotate H W) = colSq W := by
      simpa [colDot,colSq,sq] using rotate_dot H W W
    exact he.trans hw
  · rw [← hH,rotate_dot]
    simp [colDot,aligned,W,mul_ite,(sqrt_pos_of_pos hq).ne',q]


/-- Every neighborhood in the Gram cone at fixed nonzero T receives
positive probability conditionally under every Gaussian mean, `sec:fixedR`. -/
theorem conditional_support (m T : Fin (n+2) → ℝ) (hq : 0 < colSq T)
    (hx : z^2 ≤ x*colSq T) {V : Set (ℝ × ℝ)} (hV : V ∈ 𝓝 (x,z)) :
    0 < gaussian m {S | (colSq S,colDot S T) ∈ V} := by
  have : (gaussianReal 0 1).IsOpenPosMeasure := by
    constructor
    intro U ho hn
    exact ((gaussianReal_absolutelyContinuous' 0 one_ne_zero).pos_mono
      (ho.measure_pos volume hn)).ne'
  have : (gaussian (0 : Fin (n+2) → ℝ)).IsOpenPosMeasure := by
    change (Measure.pi fun _ : Fin (n+2) => gaussianReal 0 1).IsOpenPosMeasure
    infer_instance
  obtain ⟨S,hs,hz⟩ := represent T hq hx
  have hc : Continuous (fun S => (colSq S,colDot S T)) := by unfold colSq colDot; fun_prop
  apply (gaussian_ac 0 m).pos_mono
  apply Measure.measure_pos_of_mem_nhds _ (x := S)
  exact hc.continuousAt (by simpa only [hs,hz] using hV)



private theorem sides (m T : Fin (n+2) → ℝ) (hq : 0 < colSq T) (hc : 0 < c)
    (hx : z^2 < x*colSq T) (he : z^2 = c * (colSq T+c-x))
    {V : Set (ℝ × ℝ)} (hV : V ∈ 𝓝 (x,z)) :
    0 < gaussian m {S | (colSq S,colDot S T) ∈ V ∧
      (colDot S T)^2 < c * (colSq T+c-colSq S)} ∧
    0 < gaussian m {S | (colSq S,colDot S T) ∈ V ∧
      c * (colSq T+c-colSq S) < (colDot S T)^2} := by
  have hh : ∀ᶠ y in 𝓝 x, (y,z) ∈ interior V ∧ z^2 < y*colSq T := by
    have hm : interior V ∈ 𝓝 (x,z) := (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hV))
    have hv : ∀ᶠ y in 𝓝 x, (y,z) ∈ interior V := (continuous_id.prodMk continuous_const).continuousAt hm
    exact hv.and ((continuous_id.mul continuous_const).continuousAt.eventually (lt_mem_nhds hx))
  have hg : Continuous (fun p : ℝ × ℝ => p.2^2) := by fun_prop
  have hk : Continuous (fun p : ℝ × ℝ => c*(colSq T+c-p.1)) := by fun_prop
  constructor
  · obtain ⟨y,⟨hy,hxy⟩,hl⟩ := ((hh.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Iio x))).exists
    have hz : z^2 < c * (colSq T+c-y) := by
      rw [he]; exact mul_lt_mul_of_pos_left (sub_lt_sub_left hl _) hc
    apply conditional_support m T hq hxy.le (V := V ∩ {p | p.2^2 < c*(colSq T+c-p.1)})
      (inter_mem (mem_interior_iff_mem_nhds.mp hy)
      ((isOpen_lt hg hk).mem_nhds hz))
  · obtain ⟨y,⟨hy,hxy⟩,hl⟩ := ((hh.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi x))).exists
    have hz : c * (colSq T+c-y) < z^2 := by
      rw [he]; exact mul_lt_mul_of_pos_left (sub_lt_sub_left hl _) hc
    apply conditional_support m T hq hxy.le (V := V ∩ {p | c*(colSq T+c-p.1) < p.2^2})
      (inter_mem (mem_interior_iff_mem_nhds.mp hy)
      ((isOpen_lt hk hg).mem_nhds hz))


/-- Every open neighborhood of the indicated `sec:fixedR` boundary point
contains positive conditional mass strictly on each side of the cutoff. -/
theorem boundary_support (m T : Fin (n+2) → ℝ) (hc : 0 < c) (hs : s ∈ Ioo 0 (colSq T))
    {V : Set (ℝ × ℝ)} (hV : V ∈ 𝓝 (c+s,√(c*(colSq T-s)))) :
    0 < gaussian m {S | (colSq S,colDot S T) ∈ V ∧
      (colDot S T)^2 < c * (colSq T+c-colSq S)} ∧
    0 < gaussian m {S | (colSq S,colDot S T) ∈ V ∧
      c * (colSq T+c-colSq S) < (colDot S T)^2} := by
  refine sides m T (hs.1.trans hs.2) hc (boundary_interior hc hs) ?_ hV
  rw [sq_sqrt (mul_nonneg hc.le (sub_nonneg.mpr hs.2.le))]
  ring

end CLRT.Anderson

