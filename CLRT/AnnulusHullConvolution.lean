module

public import CLRT.AnnulusHullExpansionDefs
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Convolution error for finite Taylor polynomials in Appendix F, `sec:rapid`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace CLRT.Annulus
open Finset (range)
variable {J : ℕ}

private theorem diagonal (J : ℕ) (t : ℝ) (c : ℕ → ℕ → ℝ) :
    (∑ l ∈ range (J+1), t^l * ∑ i ∈ range (l+1), c i (l-i)) =
      ∑ i ∈ range (J+1), ∑ l ∈ range (J+1-i), t^(i+l)*c i l := by
  rw [← Finset.sum_range_diag_flip (J+1) (fun i l => t^(i+l)*c i l)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]

/-- `sec:rapid`, F.2. Only products of total degree greater than J
are discarded in the triangular system. -/
theorem convolution_error (J : ℕ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (c : ℕ → ℕ → ℝ) :
    |(∑ i ∈ range (J+1), t^i * ∑ l ∈ range (J+1), t^l * c i l) -
      (∑ l ∈ range (J+1), t^l * ∑ i ∈ range (l+1), c i (l-i))| ≤
    (∑ i ∈ range (J+1), ∑ l ∈ range (J+1), |c i l|)*t^(J+1) := by
  rw [diagonal,← Finset.sum_sub_distrib,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Finset.mul_sum,← mul_assoc,← pow_add]
  rw [Finset.sum_range_sub_sum_range (Nat.sub_le _ _),Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset (fun j => J+1-i ≤ j) (range (J+1))) (fun j _ _ => mul_nonneg (abs_nonneg (c i j))
      (pow_nonneg ht.1 _)))
  refine Finset.sum_le_sum fun l hl => ?_
  have hh := (Finset.mem_filter.mp hl).2
  rw [abs_mul,abs_of_nonneg (pow_nonneg ht.1 _),mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.1 ht.2 (by omega)) (abs_nonneg _)


/-- `sec:rapid`, F.2. Two functions agree up to the joint remainder,
uniformly over the annulus and the angular interval. -/
def Matches (J : ℕ) (F G : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℝ in atTop,
    ∀ x ∈ Icc (1/2:ℝ) 3, ∀ w ∈ Icc (0:ℝ) (1/16),
      |F B x w - G B x w| ≤ C*((1/B^2)^(J+1) + w^(J+1))

variable {F G H : ℝ → ℝ → ℝ → ℝ}

theorem Matches.trans (h : Matches J F G) (h' : Matches J G H) : Matches J F H := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨D,hD,h'⟩ := h'
  refine ⟨C+D,add_pos hC hD,?_⟩
  filter_upwards [h,h'] with B hb hb' x hx w hw
  rw [add_mul]
  exact (abs_sub_le _ (G B x w) _).trans (add_le_add (hb x hx w hw) (hb' x hx w hw))

theorem Matches.add (h : Matches J F G) {K : ℝ → ℝ → ℝ → ℝ} (h' : Matches J H K) :
    Matches J (fun B x w => F B x w + H B x w) (fun B x w => G B x w + K B x w) := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨D,hD,h'⟩ := h'
  refine ⟨C+D,add_pos hC hD,?_⟩
  filter_upwards [h,h'] with B hb hb' x hx w hw
  rw [add_sub_add_comm,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hb x hx w hw) (hb' x hx w hw))

theorem matches_sum {ι : Type*} {F G : ι → ℝ → ℝ → ℝ → ℝ} (S : Finset ι)
    (h : ∀ i ∈ S, Matches J (F i) (G i)) :
    Matches J (fun B x w => ∑ i ∈ S, F i B x w) (fun B x w => ∑ i ∈ S, G i B x w) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨1,one_pos,Eventually.of_forall ?_⟩
    intro B x _ w hw
    simp only [Finset.sum_empty,sub_zero,abs_zero]
    have := hw.1
    positivity
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))


private theorem inv_scale {B : ℝ} (hB : 1 ≤ B) : 1/B^2 ∈ Icc (0:ℝ) 1 :=
  ⟨by positivity,div_le_one_of_le₀ (one_le_pow₀ hB) (sq_nonneg B)⟩

private theorem matches_mul (h : Matches J F G) (m : ℝ → ℝ → ℝ)
    (hm : ∀ B ≥ (1:ℝ), ∀ w ∈ Icc (0:ℝ) (1/16), m B w ∈ Icc (0:ℝ) 1) :
    Matches J (fun B x w => m B w * F B x w) (fun B x w => m B w * G B x w) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with B hb hB x hx w hw
  obtain ⟨h₁,h₂⟩ := hm B hB w hw
  rw [← mul_sub,abs_mul,abs_of_nonneg h₁]
  exact (mul_le_of_le_one_left (abs_nonneg _) h₂).trans (hb x hx w hw)

theorem Matches.scale (h : Matches J F G) (i : ℕ) :
    Matches J (fun B x w => (1/B^2)^i * F B x w)
      (fun B x w => (1/B^2)^i * G B x w) := by
  apply matches_mul h (fun B _ => (1/B^2)^i)
  intro B hB _ _
  obtain ⟨h₁,h₂⟩ := inv_scale hB
  exact ⟨pow_nonneg h₁ i,pow_le_one₀ h₁ h₂⟩

theorem Matches.angular (h : Matches J F G) (i : ℕ) :
    Matches J (fun B x w => w^i * F B x w) (fun B x w => w^i * G B x w) := by
  apply matches_mul h (fun _ w => w^i)
  intro _ _ w hw
  exact ⟨pow_nonneg hw.1 i,pow_le_one₀ hw.1 (hw.2.trans (by norm_num))⟩

theorem matches_convolution (J : ℕ) (c : ℕ → ℕ → ℝ → ℝ)
    (hc : ∀ i ≤ J, ∀ l ≤ J, Continuous (c i l)) :
    Matches J (fun B x _ => ∑ i ∈ range (J+1), (1/B^2)^i *
      ∑ l ∈ range (J+1), (1/B^2)^l * c i l x)
      (fun B x _ => ∑ l ∈ range (J+1), (1/B^2)^l *
        ∑ i ∈ range (l+1), c i (l-i) x) := by
  let K := fun x => ∑ i ∈ range (J+1), ∑ l ∈ range (J+1), |c i l x|
  have hK : Continuous K := by
    apply continuous_finsetSum
    intro i hi
    apply continuous_finsetSum
    intro l hl
    exact (hc i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) l
      (Nat.le_of_lt_succ (Finset.mem_range.mp hl))).abs
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hK.continuousOn (s:=Icc (1/2:ℝ) 3))
  refine ⟨|C|+1,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with B hB x hx w hw
  apply (convolution_error J (inv_scale hB) (fun i l => c i l x)).trans
  have h : K x ≤ |C|+1 :=
    (le_abs_self _).trans ((show |K x| ≤ C from hC x hx).trans ((le_abs_self _).trans (by simp)))
  exact mul_le_mul h (le_add_of_nonneg_right (pow_nonneg hw.1 _)) (by positivity) (by positivity)

end CLRT.Annulus
