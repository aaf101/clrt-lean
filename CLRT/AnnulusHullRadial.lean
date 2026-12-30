module

public import CLRT.AnnulusHullProfiles
public import CLRT.AnnulusWeights
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Positive radial weights in Appendix F, `sec:rapid`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace CLRT.Annulus
open Finset (range)
open MeasureTheory
variable {J : ℕ}

/-- Radial profiles in `sec:rapid`, F.2, after removing negative parts.
The argument x is already in units of the annulus scale B. -/
def clipped (J : ℕ) (f : ℕ → ℝ → ℝ) (B x : ℝ) := max (assembled J f B x) 0

variable {S : Finset ℝ} {f : ℝ → ℕ → ℝ → ℝ} {U : ℕ → ℝ → ℝ} {B : ℝ}

theorem Profiles.assembled_regular (h : Profiles J S f U) (a : ℝ) (ha : a ∈ S) (B : ℝ) :
    RegularBump (assembled J (f a) B) :=
  regular_sum (f:=fun i x => (1/B^2)^i * f a i x) _ (fun i hi =>
    (h.regular a ha i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).const_mul _)

theorem Profiles.clipped_continuous (h : Profiles J S f U)
    (a : ℝ) (ha : a ∈ S) (B : ℝ) : Continuous (clipped J (f a) B) :=
  (h.assembled_regular a ha B).smooth.continuous.max continuous_const

theorem Profiles.clipped_zero (h : Profiles J S f U)
    (a : ℝ) (ha : a ∈ S) (B : ℝ) {x : ℝ} (hx : x ∉ Ioo (1:ℝ) 2) :
    clipped J (f a) B x = 0 := by
  rw [clipped,(h.assembled_regular a ha B).outside hx,max_self]

private def poly (J : ℕ) (f : ℕ → ℝ → ℝ) (p : ℝ × ℝ) :=
  ∑ i ∈ range (J+1), p.1^i * f i p.2

private theorem poly_cont (h : Profiles J S f U) (a : ℝ) (ha : a ∈ S) :
    Continuous (poly J (f a)) := by
  apply continuous_finsetSum
  intro i hi
  exact (continuous_fst.pow i).mul ((h.regular a ha i
    (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).smooth.continuous.comp continuous_snd)


theorem Profiles.clipped_bound (h : Profiles J S f U) (a : ℝ) (ha : a ∈ S) :
    ∃ C : ℝ, 0 < C ∧ ∀ B ≥ (1:ℝ), ∀ x : ℝ, clipped J (f a) B x ≤ C := by
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a:=(0:ℝ)) (b:=1)).prod
    (isCompact_Icc (a:=(1:ℝ)) (b:=2))).exists_bound_of_continuousOn
    (poly_cont h a ha).continuousOn
  refine ⟨|C|+1,by positivity,fun B hB x => ?_⟩
  by_cases hx : x ∈ Ioo (1:ℝ) 2
  · have hb : 1/B^2 ∈ Icc (0:ℝ) 1 :=
      ⟨by positivity,div_le_one_of_le₀ (one_le_pow₀ hB) (sq_nonneg B)⟩
    have h' : |assembled J (f a) B x| ≤ C :=
      hC (1/B^2,x) ⟨hb,Ioo_subset_Icc_self hx⟩
    exact max_le ((le_abs_self _).trans (h'.trans ((le_abs_self C).trans (by simp))))
      (by positivity)
  rw [h.clipped_zero a ha B hx]
  positivity

theorem Profiles.radial (h : Profiles J S f U) (a : ℝ) (ha : a ∈ S) (hB : 1 ≤ B) :
    RadialWeight (fun r => clipped J (f a) B (r/B)) := by
  obtain ⟨C,_,hC⟩ := h.clipped_bound a ha
  refine ⟨((h.clipped_continuous a ha B).comp
    (continuous_id.div_const B)).measurable,fun _ _ => le_max_right _ _,
    ⟨C,fun r _ => hC B hB (r/B)⟩,2*B,fun r hr => ?_⟩
  exact h.clipped_zero a ha B (fun hx =>
    hr.not_ge ((div_lt_iff₀ (zero_lt_one.trans_le hB)).mp hx.2).le)


/-- `sec:rapid`, F.4. Positive mass persists on a fixed interior annulus,
including a buffer for bounded perturbations of the radius. -/
theorem Profiles.central (h : Profiles J S f U) (a : ℝ) (ha : a ∈ S) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ B : ℝ in atTop, ∀ x ∈ Icc (9/8:ℝ) (15/8),
      c ≤ clipped J (f a) B x := by
  let T := Icc (9/8:ℝ) (15/8)
  obtain ⟨p,hp,he⟩ := h.head a ha
  obtain ⟨y,hy,hmin⟩ := (isCompact_Icc (a:=(9/8:ℝ)) (b:=15/8)).exists_isMinOn
    (nonempty_Icc.mpr (by norm_num)) regular_bump.smooth.continuous.continuousOn
  let c := p * bump y / 2
  have hc := mul_pos hp (bump_pos (x:=y) ⟨by linarith [hy.1],by linarith [hy.2]⟩)
  have hs : ({0} : Set ℝ) ×ˢ T ⊆ {q | c < poly J (f a) q} := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    change t = 0 at ht
    subst t
    change c < ∑ i ∈ range (J+1), (0:ℝ)^i * f a i x
    rw [Finset.sum_eq_single 0,pow_zero,one_mul,he]
    · exact (half_lt_self hc).trans_le (mul_le_mul_of_nonneg_left (hmin hx) hp.le)
    · intro i _ hi
      rw [zero_pow hi,zero_mul]
    simp
  obtain ⟨V,W,hV,_,h₀,hT,hsub⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_Icc (isOpen_lt continuous_const (poly_cont h a ha)) hs
  have ht : Tendsto (fun B : ℝ => 1/B^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
  refine ⟨c,half_pos hc,?_⟩
  filter_upwards [ht.eventually (hV.mem_nhds (h₀ (mem_singleton 0)))] with B hB x hx
  have hh : c < assembled J (f a) B x :=
    hsub (show (1/B^2,x) ∈ V ×ˢ W from ⟨hB,hT hx⟩)
  exact hh.le.trans (le_max_left _ _)

end CLRT.Annulus
