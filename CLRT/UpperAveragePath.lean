module

public import CLRT.UpperAverageScale
public import CLRT.UpperLargePower
public import CLRT.AnalyticAverage

/-!
# Local averaging along a complex scale parameter

In Appendix `sec:logproof`, parameterize the means by a second-column
mean and the ratio of the two shifts. This avoids choosing angular charts
on the unit sphere. A neighborhood of radius 1/R keeps the imaginary
part of each mean bounded independently of R.
-/

@[expose] public section
noncomputable section
open MeasureTheory Metric Set
namespace CLRT.Upper
open Rates

variable {k n : ℕ} {R M : ℝ}

def profileGain (ψ φ : Test (Columns k)) (p : E k) :=
  gain (columnsLaw (p.2 • p.1) p.1) ψ φ

theorem profile_measurable (ψ φ : Test (Columns k)) :
    Measurable (profileGain ψ φ) := by
  have h : Continuous (fun p : E k => (p.2 • p.1,p.1)) := by fun_prop
  exact (((continuous_power ψ).sub (continuous_power φ)).comp h).measurable

theorem profile_nonneg {C : Coordinates} {α : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}
    {ψ : Test (Columns (n+2))} (hw : Rates.feasible C n hα ψ) (p : E (n+2)) :
    0 ≤ profileGain ψ (FirstOrder.clrtLevel n hα).1 p := by
  have h := Oracle.all_shifts C (known_clrt_condSimilar n hα) hw p.1 p.2 1
  rw [one_smul] at h
  exact sub_nonneg.mpr h

def second (R : ℝ) (p x : E k) (z : ℂ) (i : Fin k) :=
  (p.1 i : ℂ) + z / R * x.1 i

def first (R : ℝ) (p x : E k) (z : ℂ) (i : Fin k) :=
  ((p.2 : ℂ) + z / R * x.2) * second R p x z i

private theorem unit_coords (x : E k) (hx : x ∈ closedBall (0 : E k) 1)
    (i : Fin k) : |x.1 i| ≤ 1 ∧ |x.2| ≤ 1 := by
  rw [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff] at hx
  exact ⟨(norm_le_pi_norm x.1 i).trans hx.1,hx.2⟩


private theorem coordinate_bounds (p x : E k) (hp : colSq p.1 ≤ R^2) (hr : |p.2| ≤ 1)
    (hR : 1 ≤ R) (hx : x ∈ closedBall (0 : E k) 1)
    {z : ℂ} (hz : ‖z‖ ≤ M) (i : Fin k) :
    |(first R p x z i).im| ≤ 2*M+M^2 ∧ |(second R p x z i).im| ≤ M := by
  obtain ⟨h₁,h₂⟩ := unit_coords x hx i
  have hM := (norm_nonneg _).trans hz
  have hpos : 0 < R := by linarith
  have he : |p.1 i| ≤ R := by
    apply (sq_le_sq₀ (abs_nonneg _) hpos.le).mp
    rw [sq_abs]
    exact (Finset.single_le_sum (f := fun i => p.1 i ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans hp
  have hl : ‖z / (R:ℂ)‖ ≤ M/R := by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hpos.le]
    exact div_le_div_of_nonneg_right hz hpos.le
  have hs : ‖z / (R:ℂ) * x.2‖ ≤ M/R := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (norm_nonneg _) h₂).trans hl
  have hh : ‖z / (R:ℂ) * x.1 i‖ ≤ M := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (norm_nonneg _) h₁).trans
      (hl.trans (div_le_self hM hR))
  have ha : ‖(p.2 : ℂ) * (z / R * x.1 i)‖ ≤ M := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr).trans hh
  have hb : ‖z / R * x.2 * (p.1 i:ℂ)‖ ≤ M := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul hs he (abs_nonneg _) (by positivity)).trans_eq (div_mul_cancel₀ _ hpos.ne')
  have hc : ‖z / R * x.2 * (z / R * x.1 i)‖ ≤ M^2 := by
    rw [norm_mul,sq]
    exact mul_le_mul (hs.trans (div_le_self hM hR)) hh (norm_nonneg _) hM
  constructor
  · have hb' := (Complex.abs_im_le_norm _).trans hb
    have ha' := (Complex.abs_im_le_norm _).trans ha
    have hc' := (Complex.abs_im_le_norm _).trans hc
    simp only [first,second,add_mul,mul_add,Complex.add_im,← Complex.ofReal_mul,
      Complex.ofReal_im,zero_add]
    rw [abs_le] at ha' hb' hc' ⊢
    constructor <;> linarith only [ha'.1,ha'.2,hb'.1,hb'.2,hc'.1,hc'.2]
  · simp only [second,Complex.add_im,Complex.ofReal_im,zero_add]
    exact (Complex.abs_im_le_norm _).trans hh


/-- `sec:logproof`. The imaginary parts of both columns on the
complexified neighborhood have a bound independent of the signal. -/
theorem imaginary_bounds (p x : E k) (hp : colSq p.1 ≤ R^2) (hr : |p.2| ≤ 1)
    (hR : 1 ≤ R) (hx : x ∈ closedBall (0 : E k) 1)
    {z : ℂ} (hz : ‖z‖ ≤ M) :
    (colSq (fun i => (first R p x z i).im) + colSq (fun i => (second R p x z i).im))/2 ≤
      k * ((2*M+M^2)^2+M^2) / 2 := by
  have hm := (norm_nonneg _).trans hz
  apply div_le_div_of_nonneg_right _ (by norm_num)
  unfold colSq
  rw [← Finset.sum_add_distrib]
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => by
    obtain ⟨ha,hb⟩ := coordinate_bounds p x hp hr hR hx hz i
    exact add_le_add (sq_le_sq.mpr (ha.trans (le_abs_self _)))
      (sq_le_sq.mpr (hb.trans (le_abs_self _)))
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using h

end CLRT.Upper
