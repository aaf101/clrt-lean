module

public import CLRT.RateClasses

/-!
# Acceptance geometry for the large-angle region of Appendix `sec:logproof`

Bound the likelihood directly by the total length of the observations.
The dual bound on the projection is a scalar consequence of the
determinant inequality and does not require a measurable nearest point.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Real
namespace CLRT.Upper
variable {k : ℕ} {a b x q z c H R : ℝ}

private theorem diagonal (hx : 0 ≤ x) (hq : 0 ≤ q) (hc : 0 ≤ c)
    (he : a^2+b^2 = R^2) (hh : R^2 / 2 ≤ H) (hb : b^2 ≤ H) (h : x ≤ q+c) :
    a^2*x + b^2*q ≤ H*(x+q) + R^2*c := by
  rcases le_total (a^2) H with ha|ha
  · linarith only [mul_le_mul_of_nonneg_right ha hx,mul_le_mul_of_nonneg_right hb hq,
      mul_nonneg (sq_nonneg R) hc]
  have hl : a^2-H ≤ R^2 := by linarith only [he,hh,sq_nonneg b,sq_nonneg R]
  linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ha),
    mul_le_mul_of_nonneg_right hl hc, mul_le_mul_of_nonneg_right hh hq,
    congrArg (· * q) he]


private theorem cross_term (hx : 0 ≤ x) (hq : 0 ≤ q) (hc : 0 < c)
    (he : a^2+b^2 = R^2) (h : z^2 ≤ c * (q+c-x)) :
    2*a*b*z ≤ R^2 * (√c * √(x+q) + c) := by
  have hz : |z| ≤ √c * √(x+q) + c := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs,add_sq,mul_pow,sq_sqrt hc.le,sq_sqrt (by positivity)]
    linarith only [h,mul_nonneg hc.le hx, show 0 ≤ √c * √(x+q) * c by positivity]
  have hab : |2*a*b| ≤ R^2 := by
    rw [abs_le]
    constructor <;> linarith only [he,sq_nonneg (a-b),sq_nonneg (a+b)]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul hab hz (abs_nonneg _) (sq_nonneg R)


private theorem combined (hx : 0 ≤ x) (hq : 0 ≤ q) (hc : 0 < c)
    (hR : 0 ≤ R) (he : a^2+b^2 = R^2) (hh : R^2 / 2 ≤ H) (hb : b^2 ≤ H)
    (h : z^2 ≤ c * (q+c-x)) :
    a^2*x + 2*a*b*z + b^2*q ≤ (√H * √(x+q) + 2*R*√c)^2 := by
  have hp : 0 ≤ H := (sq_nonneg b).trans hb
  have h₁ : x ≤ q+c :=
    sub_nonneg.mp (nonneg_of_mul_nonneg_right ((sq_nonneg z).trans h) hc)
  have h₂ : R ≤ 4 * √H := by
    apply (sq_le_sq₀ hR (by positivity)).mp
    rw [mul_pow,sq_sqrt hp]
    linarith
  have h₃ := mul_le_mul_of_nonneg_right h₂
    (show 0 ≤ R * √c * √(x+q) by positivity)
  rw [add_sq,mul_pow,sq_sqrt hp,sq_sqrt (add_nonneg hx hq),mul_pow,sq_sqrt hc.le]
  linarith only [diagonal hx hq hc.le he hh hb h₁,cross_term hx hq hc he h,
    h₃,mul_nonneg (sq_nonneg R) hc.le]


private theorem linear_projection (S T u : Fin k → ℝ) (hu : colSq u = 1)
    (hc : 0 < c) (hR : 0 ≤ R) (he : a^2+b^2 = R^2) (hh : R^2 / 2 ≤ H) (hb : b^2 ≤ H)
    (h : lrStatistic (colSq S) (colSq T) (colDot S T) ≤ c) :
    colDot (a • u) S + colDot (b • u) T ≤ √H * √(colSq S+colSq T) + 2*R*√c := by
  have hx : 0 ≤ colSq S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hq : 0 ≤ colSq T := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h₁ : colDot (a • u) S + colDot (b • u) T = colDot u (fitColumn S T a b) := by
    simp only [colDot,fitColumn,Pi.smul_apply,smul_eq_mul,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h₂ : (colDot u (fitColumn S T a b))^2 ≤ colSq u * colSq (fitColumn S T a b) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u (fitColumn S T a b)
  rw [hu,one_mul,fitColumn_sq] at h₂
  rw [h₁]
  refine (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) (by positivity)).mp ?_)
  rw [sq_abs]
  exact h₂.trans (combined hx hq hc hR he hh hb ((lr_le_iff_det _ _ _ _ hc).mp h))


/-- `sec:logproof`, large values of a²/R². The bound holds on the entire
acceptance region, including zero T. The term in R accounts for the
bounded displacement of the acceptance region from its limiting cone. -/
theorem large_projection (S T u : Fin k → ℝ) (hu : colSq u = 1)
    (hc : 0 < c) (hR : 0 ≤ R) (he : a^2+b^2 = R^2)
    {v γ : ℝ} (hv : v ≤ 1/2) (ha : v*R^2 ≤ a^2) (hγ : 0 < γ)
    (h : lrStatistic (colSq S) (colSq T) (colDot S T) ≤ c) :
    colDot (a • u) S + colDot (b • u) T ≤
      (1-v)*R^2/(2*γ) + 2*R*√c + γ*(colSq S+colSq T)/2 := by
  let H := (1-v)*R^2
  have hb : b^2 ≤ H := by unfold H; linarith only [ha,he]
  have hh : R^2/2 ≤ H := by
    unfold H
    linarith only [mul_le_mul_of_nonneg_right hv (sq_nonneg R)]
  have hx : 0 ≤ colSq S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hq : 0 ≤ colSq T := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs := sq_nonneg (√H - γ * √(colSq S+colSq T))
  rw [sub_sq,sq_sqrt ((sq_nonneg b).trans hb),mul_pow,sq_sqrt (add_nonneg hx hq)] at hs
  have hl : √H * √(colSq S+colSq T) - γ*(colSq S+colSq T)/2 ≤ H/(2*γ) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith only [hs])
  apply (linear_projection S T u hu hc hR he hh hb h).trans
  change _ ≤ H / (2*γ) + _ + _
  linarith only [hl]

end CLRT.Upper

