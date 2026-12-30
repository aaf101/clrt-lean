module

public import CLRT.AnnulusExpandMixed
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric Real

open scoped ContDiff
namespace CLRT.Annulus
open Conditional (gaussian)


namespace Expansion
variable {n : ℕ} {a c : ℝ} {f : ℝ → ℝ}


variable {z r t d : ℝ} {b : ℕ → ℝ} {J : ℕ}

def poly (b : ℕ → ℝ) (J : ℕ) (t : ℝ) :=
  ∑ j ∈ Finset.range (J+1), b j * (t^2)^j

theorem poly_zero (b : ℕ → ℝ) (J : ℕ) : poly b J 0 = b 0 := by
  unfold poly
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    simp [zero_pow hi]
  · simp

def trialPoint (b : ℕ → ℝ) (J : ℕ) (p : Axis) : Point :=
  (p.1.1,p.2,p.1.2,poly b J (p.2/p.1.1))

def window (b : ℕ → ℝ) (J : ℕ) (c : ℝ) :=
  {p : Axis | 0 < p.1.1 ∧ trialPoint b J p ∈ strip c}

theorem trial_smooth (b : ℕ → ℝ) (J : ℕ) {p : Axis} (hp : 0 < p.1.1) :
    ContDiffAt ℝ ∞ (trialPoint b J) p := by
  unfold trialPoint poly
  fun_prop (disch := exact hp.ne')

theorem window_open (b : ℕ → ℝ) (J : ℕ) (c : ℝ) : IsOpen (window b J c) := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have h₁ := (show ContinuousAt (fun q : Axis => q.1.1) p by fun_prop).eventually
    (lt_mem_nhds hp.1)
  have h₂ := (trial_smooth b J hp.1).continuousAt ((strip_open c).mem_nhds hp.2)
  exact inter_mem h₁ h₂

theorem window_center (hc : 0 < c) (hb : b 0 = c) (J : ℕ) (p : Plane)
    (hp : p ∈ openBox) : (p,(0:ℝ)) ∈ window b J c := by
  refine ⟨(by norm_num : (0:ℝ)<1/3).trans hp.1.1, hp.1, by constructor <;> norm_num [trialPoint],
    hp.2,?_⟩
  change poly b J (0/p.1) ∈ Ioo (c/2) (2*c)
  rw [zero_div,poly_zero,hb]
  exact ⟨half_lt_self hc,by linarith⟩

theorem window_edge (hc : 0 < c) (hb : b 0 = c) (J : ℕ) :
    ∃ δ ∈ Ioc (0:ℝ) (1/2), unitBox ×ˢ Icc 0 δ ⊆ window b J c := by
  have h : Continuous (poly b J) := by unfold poly; fun_prop
  have hh : poly b J 0 ∈ Ioo (c/2) (2*c) := by
    rw [poly_zero,hb]
    exact ⟨half_lt_self hc,by linarith⟩
  obtain ⟨e,he,ht⟩ := Metric.mem_nhds_iff.mp (h.continuousAt (isOpen_Ioo.mem_nhds hh))
  refine ⟨min (1/2) (e/4),⟨by positivity,min_le_left _ _⟩,?_⟩
  intro p hp
  have hx : 1/2 ≤ p.1.1 := hp.1.1.1
  have hx' : 0 < p.1.1 := (by norm_num : (0:ℝ)<1/2).trans_le hx
  have hu := hp.2.1
  have hu' := hp.2.2
  have hw := box_sub_open hp.1
  refine ⟨hx',hw.1,⟨(by norm_num : (-1:ℝ)<0).trans_le hu,hu'.trans_lt
    ((min_le_left _ _).trans_lt (by norm_num))⟩,hw.2,ht ?_⟩
  rw [mem_ball,dist_zero_right,Real.norm_of_nonneg (div_nonneg hu hx'.le),div_lt_iff₀ hx']
  nlinarith only [mul_le_mul_of_nonneg_left hx he.le,he,hu'.trans (min_le_right _ _)]

def model (n : ℕ) (a : ℝ) (b : ℕ → ℝ) (J : ℕ) (f : ℝ → ℝ) :=
  mix n a f ∘ trialPoint b J

theorem model_smooth (n : ℕ) (a : ℝ) (b : ℕ → ℝ) (J : ℕ) (hc : 0 < c) (hf : Supported f) :
    ContDiffOn ℝ ∞ (model n a b J f) (window b J c) :=
  (mix_smooth n hc a hf).comp
    (fun _ hp => (trial_smooth b J hp.1).contDiffWithinAt) (fun _ hp => hp.2)

theorem model_even_h (n : ℕ) (a : ℝ) (b : ℕ → ℝ) (J : ℕ) (f : ℝ → ℝ) (r t u : ℝ) :
    model n a b J f ((r,-t),u) = model n a b J f ((r,t),u) :=
  mix_even_h _ _ _ _ _ _ _

theorem model_even_u (n : ℕ) (a : ℝ) (b : ℕ → ℝ) (J : ℕ) (hf : Supported f) (r t u : ℝ) :
    model n a b J f ((r,t),-u) = model n a b J f ((r,t),u) := by
  simp only [model,Function.comp_apply,trialPoint,poly,neg_div,neg_sq]
  exact mix_even_u _ _ _ _ _ _ hf


def annulus : Set ℝ := Icc (1/2:ℝ) 3
def angular : Set ℝ := Icc (0:ℝ) (1/16)

theorem annulus_pos (hr : r ∈ annulus) : 0 < r :=
  (by norm_num : (0:ℝ)<1/2).trans_le hr.1

theorem annulus_eventually {P : ℝ → Prop} (hp : ∀ᶠ q : ℝ in atTop, P q) :
    ∀ᶠ B : ℝ in atTop, ∀ r ∈ annulus, P ((B*r)^2) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hp
  filter_upwards [eventually_ge_atTop (0:ℝ),eventually_ge_atTop (2*√N)] with B hB hB' r hr
  have hh : N ≤ (√N)^2 := by
    rcases le_total N 0 with hh|hh
    · exact hh.trans (sq_nonneg _)
    · exact (sq_sqrt hh).ge
  exact hN _ (hh.trans
    (pow_le_pow_left₀ (sqrt_nonneg _) (by nlinarith only [hB',mul_le_mul_of_nonneg_left hr.1 hB]) 2))

theorem scale_estimate {α : ℝ} (n : ℕ) (b : ℕ → ℝ) (J : ℕ)
    (hb : ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℝ in atTop,
      |knownCritical n α q - ∑ j ∈ Finset.range (J+1), b j * (1/q)^j| ≤
        C * (1/q)^(J+1)) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ B : ℝ in atTop, ∀ r ∈ annulus,
      |knownCritical n α ((B*r)^2) - poly b J (1/B/r)| ≤ M * (1/B^2)^(J+1) := by
  obtain ⟨C,hC,he⟩ := hb
  refine ⟨C*4^(J+1),by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),annulus_eventually he] with B hB hh r hr
  have hr' := annulus_pos hr
  rw [poly,show 1/B/r = 1/(B*r) by ring,div_pow,one_pow]
  apply (hh r hr).trans
  rw [mul_assoc,← mul_pow]
  gcongr
  rw [mul_pow]
  field_simp
  nlinarith [hr.1]

end Expansion

end CLRT.Annulus

