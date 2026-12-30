module

public import CLRT.AcceptanceCone
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The collinear mean and the cone of perpendicular pairs in `sec:logproof`. -/

@[expose] public section
noncomputable section
open Set
namespace CLRT.AcceptanceCone
open Real FirstOrder

variable {k n : ℕ} {a b R c : ℝ} {S T u : Fin k → ℝ}


private theorem isq : (1 / √(2:ℝ))^2 = 1/2 := by
  rw [div_pow,one_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]


private theorem half (hR : 0 ≤ R) : √(R^2 / 2) = R / √2 := by
  rw [sqrt_div (sq_nonneg R),sqrt_sq hR]


private theorem msq (b : ℝ) (hR : 0 ≤ R) :
    (max |b| (R / √2))^2 = max (b^2) (R^2 / 2) := by
  have ht : 0 ≤ R / √2 := by positivity
  have he : (R / √2)^2 = R^2 / 2 := by
    rw [←half hR,sq_sqrt (by positivity)]
  rcases le_total |b| (R / √2) with h|h
  · have hs := (sq_le_sq₀ (abs_nonneg _) ht).mpr h
    rw [sq_abs,he] at hs
    rw [max_eq_right h,max_eq_right hs,he]
  · have hs := (sq_le_sq₀ ht (abs_nonneg _)).mpr h
    rw [he,sq_abs] at hs
    rw [max_eq_left h,max_eq_left hs,sq_abs]


private theorem diagonal {x q : ℝ} (hR : 0 ≤ R) (he : a^2+b^2 = R^2)
    (hx : 0 ≤ x) (hq : x ≤ q) :
    a^2*x + b^2*q ≤ (max |b| (R/√2))^2 * (x+q) := by
  rw [msq b hR]
  let H := max (b^2) (R^2/2)
  have h₁ : R^2 / 2 ≤ H := le_max_right _ _
  have h₂ : b^2 ≤ H := le_max_left _ _
  change _ ≤ H * _
  linarith only [mul_le_mul_of_nonneg_right h₁ hx,
    mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr hq),congrArg (· * x) he]


private theorem radius {r : ℝ} (hr : r ∈ Icc (0:ℝ) (1 / √2)) : r^2 ≤ 1-r^2 := by
  have h := (sq_le_sq₀ hr.1 (by positivity)).mpr hr.2
  rw [isq] at h
  linarith only [h]



/-- The exact scalar maximum on 0 ≤ r ≤ 1/√2 in `sec:logproof`.
An endpoint always attains the bound. -/
theorem scalar_max (hR : 0 ≤ R) (he : a^2+b^2 = R^2) :
    IsGreatest ((fun r : ℝ => √(a^2*r^2 + b^2*(1-r^2))) '' Icc (0:ℝ) (1 / √2))
      (max |b| (R / √2)) := by
  constructor
  · rcases le_total |b| (R / √2) with h|h
    · refine ⟨1 / √2,⟨by positivity,le_rfl⟩,?_⟩
      dsimp only
      rw [max_eq_right h,isq,show a^2*(1/2) + b^2*(1-1/2) = R^2 / 2 by linarith only [he],
        half hR]
    · exact ⟨0,⟨le_rfl,by positivity⟩,by simp [max_eq_left h,sqrt_sq_eq_abs]⟩
  · rintro _ ⟨r,hr,rfl⟩
    refine sqrt_le_iff.mpr ⟨(abs_nonneg b).trans (le_max_left _ _),?_⟩
    simpa only [mul_one,show r^2+(1-r^2) = 1 by ring] using diagonal hR he (sq_nonneg r) (radius hr)



private theorem dot_bound (a b : ℝ) (hu : colSq u = 1) (hp : (S,T) ∈ cone k) :
    (colDot (a • u) S + colDot (b • u) T)^2 ≤ a^2*colSq S + b^2*colSq T := by
  have h : colDot (a • u) S + colDot (b • u) T = colDot u (fitColumn S T a b) := by
    simp only [colDot,fitColumn,Pi.smul_apply,smul_eq_mul,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h₁ : (colDot u (fitColumn S T a b))^2 ≤ colSq u * colSq (fitColumn S T a b) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u (fitColumn S T a b)
  have hz : colDot S T = 0 := hp.1
  rw [hu,one_mul,fitColumn_sq,hz,mul_zero,add_zero] at h₁
  rw [h]
  exact h₁


private theorem nonneg (S : Fin k → ℝ) : 0 ≤ colSq S :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _



/-- `sec:logproof`. For a unit pair in the cone, take r to be the length
of its first column. Orthogonality bounds the projection by the scalar
objective, hence by its exact maximum. -/
theorem unit_projection (hu : colSq u = 1) (hR : 0 ≤ R) (he : a^2+b^2 = R^2)
    (hp : (S,T) ∈ cone k) (hs : colSq S + colSq T = 1) :
    let r := √(colSq S)
    r ∈ Icc (0:ℝ) (1 / √2) ∧
    |colDot (a • u) S + colDot (b • u) T| ≤ √(a^2*r^2 + b^2*(1-r^2)) ∧
    √(a^2*r^2 + b^2*(1-r^2)) ≤ max |b| (R / √2) := by
  intro r
  have hst : colSq S ≤ colSq T := hp.2
  have hr : r ∈ Icc (0:ℝ) (1 / √2) := by
    refine ⟨sqrt_nonneg _,sqrt_le_iff.mpr ⟨by positivity,?_⟩⟩
    rw [isq]
    linarith only [hs,hst]
  refine ⟨hr,le_sqrt_of_sq_le ?_,(scalar_max hR he).2 ⟨r,hr,rfl⟩⟩
  rw [sq_abs,show r^2 = colSq S from sq_sqrt (nonneg S),show 1-colSq S = colSq T by
    linarith only [hs]]
  exact dot_bound a b hu hp



private theorem sub_length (x y : Fin k → ℝ) :
    colSq (x-y) = colSq x + colSq y - 2*colDot x y := by
  simp only [colSq,colDot,Pi.sub_apply,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring


private theorem min_max (he : a^2+b^2 = R^2) :
    min (a^2) (R^2/2) = R^2 - max (b^2) (R^2/2) := by
  rcases le_total (b^2) (R^2/2) with h|h
  · rw [max_eq_right h,min_eq_right (by linarith only [he,h])]
    ring
  · rw [max_eq_left h,min_eq_left (by linarith only [he,h])]
    linarith only [he]


private theorem block (hu : colSq u = 1) (he : a^2+b^2 = R^2)
    (hp : (S,T) ∈ cone k) :
    2*(colDot (a • u) S + colDot (b • u) T) ≤ max (b^2) (R^2/2) + colSq S + colSq T := by
  let H := max (b^2) (R^2/2)
  have hH : 0 ≤ H := (sq_nonneg b).trans (le_max_left _ _)
  have hST : 0 ≤ colSq S + colSq T := add_nonneg (nonneg _) (nonneg _)
  have h₁ := diagonal (abs_nonneg R) (he.trans (sq_abs R).symm) (nonneg S)
    (show colSq S ≤ colSq T from hp.2)
  rw [msq b (abs_nonneg R),sq_abs] at h₁
  have h₂ : colDot (a • u) S + colDot (b • u) T ≤ √H * √(colSq S + colSq T) := by
    rw [← sqrt_mul hH]
    exact le_sqrt_of_sq_le ((dot_bound a b hu hp).trans h₁)
  have h₃ := sq_nonneg (√H - √(colSq S + colSq T))
  rw [sub_sq,sq_sqrt hH,sq_sqrt hST] at h₃
  change _ ≤ H + _ + _
  linarith only [h₂,h₃]



/-- `sec:logproof`. The squared distance bound holds pointwise for
every element of the cone, even if the signal is zero. -/
theorem distance_lower (hu : colSq u = 1) (he : a^2+b^2 = R^2)
    (hp : (S,T) ∈ cone k) :
    min (a^2) (R^2/2) ≤ colSq (a • u - S) + colSq (b • u - T) := by
  rw [sub_length,sub_length,colSq_smul,colSq_smul,hu,mul_one,mul_one,min_max he]
  linarith only [block hu he hp,he]


/-- Euclidean distance in the 2k original coordinates to the cone
used in `sec:logproof`. -/
def distance (S T : Fin k → ℝ) :=
  sInf ((fun p : Columns k => √(colSq (S - p.1) + colSq (T - p.2))) '' cone k)

/-- Squared distance from the rank-one mean to the cone in `sec:logproof`. -/
theorem distance_sq (hu : colSq u = 1) (he : a^2+b^2 = R^2) :
    min (a^2) (R^2/2) ≤ distance (a • u) (b • u) ^ 2 := by
  have hzero : ((0,0) : Columns k) ∈ cone k := by simp [cone,colDot]
  have hlo : √(min (a^2) (R^2/2)) ≤ distance (a • u) (b • u) := by
    refine le_csInf ⟨_,⟨(0,0),hzero,rfl⟩⟩ ?_
    rintro _ ⟨⟨S,T⟩,h,rfl⟩
    exact sqrt_le_sqrt (distance_lower hu he h)
  exact (sqrt_le_iff.mp hlo).2

end CLRT.AcceptanceCone

