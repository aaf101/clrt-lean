module

public import CLRT.VolterraSolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform bounds on a common neighborhood of the scales in `lem:flat`. -/

@[expose] public section
noncomputable section
open Set
namespace CLRT.Volterra

variable {U V : Set ℂ} {s F : ℂ → ℂ} {w : ℂ → ℕ → ℝ → ℂ} {c d L ν ε : ℝ}

/-- Shrinking the open scale set preserves the same solution and bounds. -/
theorem Solution.restrict (h : Solution V F s w c d ν ε) (hU : U ⊆ V) :
    Solution U F s w c d ν ε where
  cont z hz := h.cont z (hU hz)
  analytic n x hx := (h.analytic n x hx).mono hU
  real t ht := h.real t (hU ht)
  initial z hz := h.initial z (hU hz)
  growth := by
    obtain ⟨B,hB,hb⟩ := h.growth
    exact ⟨B,hB,fun z hz => hb z (hU hz)⟩
  equation z hz := h.equation z (hU hz)

private theorem uniform_strip (h : Branch V s c L) (hk : IsCompact U) (hU : U ⊆ V) :
    ∃ p ∈ Ioo (0:ℝ) (1/2), ∀ z ∈ U, -1+p ≤ (s z).re ∧ (s z).re ≤ -p := by
  by_cases hu : U.Nonempty
  · have hf : ContinuousOn (fun z => |(s z).re + 1/2|) U :=
      ((Complex.continuous_re.comp_continuousOn
        (h.analytic.continuousOn.mono hU)).add continuousOn_const).abs
    obtain ⟨y,hy,hm⟩ := hk.exists_isMaxOn hu hf
    have hs := h.strip _ (hU hy)
    have ht : |(s y).re + 1/2| < 1/2 := abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    refine ⟨(1/2-|(s y).re + 1/2|)/2, ⟨by linarith,by linarith [abs_nonneg ((s y).re+1/2)]⟩,?_⟩
    intro z hz
    have hz' : |(s z).re+1/2| ≤ |(s y).re+1/2| := hm hz
    constructor <;> linarith [(abs_le.mp hz').1,(abs_le.mp hz').2]
  · exact ⟨1/4,by norm_num,fun z hz => (hu ⟨z,hz⟩).elim⟩

/-- `lem:flat`. Choose a common open neighborhood on which all scales
remain bounded, the power weight stays integrable and the angular root
stays uniformly inside the strip. -/
theorem Branch.flat_domain (h : Branch V s c L) (hd : d ∈ Ioo (0:ℝ) 1) (hν : 0 < ν) :
    ∃ U : Set ℂ, ∃ a S p : ℝ, Branch U s c L ∧ U ⊆ V ∧ 0 < a ∧ 0 < S ∧
      p ∈ Ioo (0:ℝ) (1/2) ∧ ∀ z ∈ U, d+a ≤ z.re ∧ ‖z‖ ≤ S ∧ a ≤ (exponent ν z).re ∧
        -1+p ≤ (s z).re ∧ (s z).re ≤ -p := by
  let a := min ((1-d)/2) (d*ν/2)
  have ha : 0 < a := lt_min (half_pos (sub_pos.mpr hd.2)) (half_pos (mul_pos hd.1 hν))
  have hs : scales L ⊆ V ∩ {z : ℂ | d+a < z.re} := by
    refine subset_inter h.contains ?_
    rintro _ ⟨t,ht,rfl⟩
    change d+a < t
    have hu : a ≤ (1-d)/2 := min_le_left _ _
    linarith [ht.1,hd.2]
  obtain ⟨W,ho,hw,hk,hsub⟩ := shrink_scales
    (h.opened.inter (isOpen_lt continuous_const Complex.continuous_re)) hs
  have hV := hsub.trans inter_subset_left
  have hW := subset_closure.trans hV
  obtain ⟨p,hp,hb⟩ := uniform_strip h hk hV
  obtain ⟨S,hS⟩ := hk.exists_bound_of_continuousOn continuousOn_id
  refine ⟨W,a,max 1 S,p,h.restrict ho hw hW,hW,ha,zero_lt_one.trans_le (le_max_left _ _),hp,?_⟩
  intro z hz
  have hz' := subset_closure hz
  have hl : d+a < z.re := (hsub hz').2
  refine ⟨hl.le,(hS z hz').trans (le_max_right _ _),?_,hb z hz'⟩
  rw [exponent,Complex.div_ofNat_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero]
  exact (min_le_right _ _).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hν.le) (by norm_num))

end CLRT.Volterra
