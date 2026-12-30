module

public import CLRT.UpperAverageScale
public import CLRT.Geometry
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section
open MeasureTheory Set Metric Filter
namespace CLRT.Upper

/-- `sec:logproof`. Squared signal length in local coordinates. -/
def energy {k : ℕ} (p : E k) := (1+p.2^2)*colSq p.1

/-- `sec:logproof`. The strip of local coordinates. -/
def band (k : ℕ) (r : ℝ) := {x : E k | |x.2| ≤ r}

variable {k : ℕ} {s r c d R : ℝ}

private theorem square_drop {a b A δ : ℝ} (ha : |a| ≤ A) (hb : |b-a| ≤ δ) :
    a^2 - b^2 ≤ 2*(A*δ) := by
  have h := mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  rw [abs_sub_comm, ← abs_mul] at h
  linarith only [sq_nonneg (a-b), (le_abs_self _).trans h]

private theorem column_drop {p x : Fin k → ℝ} (hR : 0 < R)
    (hp : colSq p ≤ R^2) (hx : dist x p ≤ 1/R) :
    colSq p - colSq x ≤ (k:ℝ)*2 := by
  unfold colSq
  rw [← Finset.sum_sub_distrib]
  have h (i : Fin k) : p i ^ 2 - x i ^ 2 ≤ 2 := by
    have hi : p i ^ 2 ≤ colSq p :=
      Finset.single_le_sum (f := fun j => p j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have hj := (dist_le_pi_dist x p i).trans hx
    rw [Real.dist_eq] at hj
    simpa only [mul_one_div, div_self hR.ne', mul_one] using
      square_drop (abs_le_of_sq_le_sq (hi.trans hp) hR.le) hj
  simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => p i ^ 2 - x i ^ 2)
    2 (fun i _ => h i)

private theorem band_geometry {p x : E k} (hs : s < r) (hr : r ≤ 1)
    (hR : 1 ≤ R) (hδ : 1 / R ≤ r-s) (hp : |p.2| ≤ s) (he : energy p = R^2)
    (hx : x ∈ closedBall p (1/R)) :
    x ∈ band k r ∧ R^2 - energy x ≤ (2 + 4*k)*R := by
  have hpR := zero_lt_one.trans_le hR
  rw [mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq] at hx
  have hxr : |x.2| ≤ r := by linarith only [abs_sub_abs_le_abs_sub x.2 p.2, hp, hx.2, hδ]
  have hsq : 0 ≤ colSq p.1 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  unfold energy at he
  have hbound : colSq p.1 ≤ R^2 := by linarith only [he, mul_nonneg (sq_nonneg p.2) hsq]
  have hy := column_drop hpR hbound hx.1
  have ht := square_drop (hp.trans (hs.le.trans hr)) hx.2
  have ht' := (mul_le_mul_of_nonneg_right ht hsq).trans
    (mul_le_mul_of_nonneg_left hbound (by positivity))
  have hdiv : 2*(1*(1/R))*R^2 = 2*R := by field_simp
  rw [hdiv] at ht'
  have hy' := (mul_le_mul_of_nonneg_left hy (show 0 ≤ 1+x.2^2 by positivity)).trans
    (mul_le_mul_of_nonneg_right (show 1+x.2^2 ≤ 2 by
      nlinarith only [sq_abs x.2, hxr.trans hr, abs_nonneg x.2]) (by positivity))
  refine ⟨hxr, ?_⟩
  unfold energy
  linarith only [he, ht', hy', mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg (α := ℝ) k)]

/-- The polynomial volume factor can be absorbed uniformly on shrinking
balls, thanks to the strictly positive slack between the exponents. -/
private theorem local_weight (k : ℕ) (hs : s < r) (hr : r ≤ 1) (hd : 0 < d)
    (hc : d < c) :
    ∀ᶠ R : ℝ in atTop, ∀ p : E k, |p.2| ≤ s → energy p = R^2 →
      ∀ x ∈ closedBall p (1/R), x ∈ band k r ∧
        R^(k+1)*Real.exp (d*R^2) ≤ Real.exp (c*energy x) := by
  have h := tendsto_exp_mul_div_rpow_atTop (↑(k+1:ℕ)) 1 zero_lt_one
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop (1/(r-s)),
    eventually_ge_atTop ((1+c*(2+4*k))/(c-d)),
    h.eventually (eventually_ge_atTop 1)] with R hR hδ hdiff hpoly
  have hR' := zero_lt_one.trans_le hR
  rw [one_mul, Real.rpow_natCast, one_le_div (by positivity)] at hpoly
  rw [div_le_iff₀ (sub_pos.mpr hs), mul_comm] at hδ
  rw [div_le_iff₀ (sub_pos.mpr hc)] at hdiff
  intro p hp he x hx
  obtain ⟨hx', hdrop⟩ := band_geometry hs hr hR ((div_le_iff₀ hR').mpr hδ) hp he hx
  refine ⟨hx', (mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le).trans ?_⟩
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hdrop (hd.trans hc).le,
    mul_le_mul_of_nonneg_left hdiff hR'.le]

private theorem integral_bound {A B : Set (E k)} (hB : MeasurableSet B)
    (g : E k → ℝ) (hm : Measurable g) (hg : ∀ x, 0 ≤ g x)
    (hi : IntegrableOn (fun x => g x * Real.exp (c * energy x)) A)
    {w : ℝ} (hw : 0 ≤ w) (hs : ∀ x ∈ B, x ∈ A ∧ w ≤ Real.exp (c * energy x)) :
    w * (∫ x in B, g x) ≤ ∫ x in A, g x * Real.exp (c * energy x) := by
  have hBA : B ⊆ A := fun x hx => (hs x hx).1
  have hle (x : E k) (hx : x ∈ B) : w * g x ≤ g x * Real.exp (c * energy x) := by
    rw [mul_comm w]
    exact mul_le_mul_of_nonneg_left (hs x hx).2 (hg x)
  have hB' := hi.mono_set hBA
  have hw' : IntegrableOn (fun x => w * g x) B := by
    apply Integrable.mono' hB' (hm.const_mul w).aestronglyMeasurable
    filter_upwards [ae_restrict_mem hB] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw (hg x))]
    exact hle x hx
  rw [← integral_const_mul]
  refine (setIntegral_mono_on hw' hB' hB hle).trans (setIntegral_mono_set hi ?_ ?_)
  · exact ae_of_all _ fun x => mul_nonneg (hg x) (Real.exp_pos _).le
  · exact ae_of_all _ fun _ hx => hBA hx

/-- `sec:logproof`. The weighted integral on the outer band controls all
local averages in the inner band simultaneously. The onset depends only
on the dimensions, widths and exponents. -/
theorem local_exp {k : ℕ} {s r c d : ℝ} (hs : s ∈ Ioo (0:ℝ) r) (hr : r ≤ 1)
    (hd : 0 < d) (hc : d < c) :
    ∀ᶠ R : ℝ in atTop, ∀ p : E k, |p.2| ≤ s → energy p = R^2 →
      ∀ g : E k → ℝ, Measurable g → (∀ x, 0 ≤ g x) →
        IntegrableOn (fun x => g x * Real.exp (c * energy x)) (band k r) →
        ∀ t ∈ Ioc (0:ℝ) 1, t^(k+1) * |localAvg g p (t/R)| ≤
          (∫ x in band k r, g x * Real.exp (c * energy x)) * Real.exp (-d * R^2) := by
  filter_upwards [eventually_gt_atTop (0:ℝ), local_weight k hs.2 hr hd hc] with R hR hw
  intro p hp he g hm hg hi t ht
  have ht' := div_pos ht.1 hR
  have hsub : closedBall p (t/R) ⊆ closedBall p (1/R) :=
    closedBall_subset_closedBall (div_le_div_of_nonneg_right ht.2 hR.le)
  have h := integral_bound measurableSet_closedBall g hm hg hi
    (show 0 ≤ R^(k+1)*Real.exp (d*R^2) by positivity)
    (fun x hx => hw p hp he x (hsub hx))
  have hpos : 0 ≤ localAvg g p (t/R) := integral_nonneg (fun x => hg _)
  rw [abs_of_nonneg hpos, neg_mul, Real.exp_neg, ← div_eq_mul_inv,
    le_div_iff₀ (Real.exp_pos _)]
  refine le_trans (le_of_eq ?_) h
  rw [← local_scaled g p ht', div_pow]
  field_simp

end CLRT.Upper
