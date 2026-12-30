module

public import CLRT.DirectionUpperCap
public import CLRT.DirectionUpperStrip
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Great-circle coordinates for the low-dimensional bounds of `sec:fisher`. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace CLRT.DirectionUpper

variable {k : ℕ} {v u w : Fin k → ℝ}

def path (v w : Fin k → ℝ) (t : ℝ) := fitColumn v w (Real.cos t) (Real.sin t)

theorem path_zero (v w : Fin k → ℝ) : path v w 0 = v := by
  ext i
  simp [path,fitColumn]

theorem path_unit (hv : colSq v = 1) (hw : colSq w = 1) (ho : colDot v w = 0) (t : ℝ) :
    colSq (path v w t) = 1 := by
  simp [path,fitColumn_sq,hv,hw,ho,Real.cos_sq_add_sin_sq]

theorem chord_sq (hv : colSq v = 1) (hu : colSq u = 1) : colSq (u-v) = 2*gap v u := by
  rw [show u-v = fitColumn u v 1 (-1) by ext i; simp [fitColumn,sub_eq_add_neg],
    fitColumn_sq,hv,hu,gap]
  ring

theorem path_hits (hv : colSq v = 1) (hu : colSq u = 1) (hn : u ≠ v)
    (hp : 0 ≤ colDot u v) :
    ∃ w : Fin k → ℝ, colSq w = 1 ∧ colDot v w = 0 ∧
      path v w (Real.arccos (colDot u v)) = u := by
  let c := colDot u v
  let r := Real.sqrt (1-c^2)
  have hc : c < 1 := by
    have hh : colSq (u-v) ≠ 0 := mt (colSq_eq_zero _).mp (sub_ne_zero.mpr hn)
    rw [chord_sq hv hu,gap] at hh
    exact lt_of_le_of_ne ((le_abs_self _).trans (dot_bound hv hu)) fun he =>
      hh (by change 2*(1-c) = 0; rw [he,sub_self,mul_zero])
  have hq : 0 < 1-c^2 := by change 0 ≤ c at hp; nlinarith
  have hr : 0 < r := Real.sqrt_pos.mpr hq
  have hr' : r^2 = 1-c^2 := Real.sq_sqrt hq.le
  let w := fitColumn u v (1/r) (-c/r)
  refine ⟨w,?_,?_,?_⟩
  · unfold w
    rw [fitColumn_sq,hu,hv]
    change (1/r)^2 * 1 + 2*(1/r)*(-c/r)*c + (-c/r)^2 * 1 = 1
    field_simp
    nlinarith
  · have he : colDot v w = 1/r*colDot u v + (-c/r)*colSq v := by
      simp only [w,fitColumn,colDot,colSq,Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [he,hv]
    change 1/r*c + (-c/r)*1 = 0
    ring
  · rw [path,Real.cos_arccos (by linarith) hc.le,Real.sin_arccos]
    ext i
    change c * v i + r * (1/r * u i + (-c/r) * v i) = u i
    field_simp
    ring

def aperture := 1/(8*factor^2)

theorem aperture_range : aperture ∈ Ioc (0:ℝ) 1 := by
  unfold aperture
  have h := factor_one
  exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
    (show 1 ≤ 8*factor^2 by nlinarith) |>.trans_eq (div_one _)⟩

theorem angle_bound {D : ℝ} (hd : 1 ≤ D) (hx : u ∈ cap v (aperture/D^2)) :
    0 ≤ colDot u v ∧ |Real.arccos (colDot u v)| ≤ 1/(factor*D) := by
  let c := colDot u v
  have hx' : 1-c ≤ aperture/D^2 := hx
  have hD := zero_lt_one.trans_le hd
  have hk := zero_lt_one.trans factor_one
  have hp : 0 ≤ c := by
    have ha := div_le_self aperture_range.1.le (show 1 ≤ D^2 by nlinarith)
    linarith only [hx',ha,aperture_range.2]
  have ht := Real.mul_le_sin (Real.arccos_nonneg c) (Real.arccos_le_pi_div_two.mpr hp)
  have ha : Real.arccos c ≤ 2 * Real.sqrt (1-c^2) := by
    rw [Real.sin_arccos,div_mul_eq_mul_div,div_le_iff₀ Real.pi_pos] at ht
    linarith only [ht,mul_le_mul_of_nonneg_left Real.pi_le_four (Real.sqrt_nonneg (1-c^2))]
  refine ⟨hp,?_⟩
  rw [abs_of_nonneg (Real.arccos_nonneg _)]
  apply ha.trans
  rw [← le_div_iff₀' (by norm_num : (0:ℝ)<2),Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  have he : 2*(aperture/D^2) = (1/(factor*D)/2)^2 := by
    unfold aperture
    field_simp
    norm_num
  rw [← he]
  nlinarith [sq_nonneg (1-c)]

/-- A common bound for a complex neighborhood of every great circle. -/
def CircleControl (g : (Fin k → ℝ) → ℝ) (H M : ℝ) :=
  ∀ v w, colSq v = 1 → colSq w = 1 → colDot v w = 0 →
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      (∀ t : ℝ, f t = (g (path v w t):ℂ)) ∧
      ∀ z : ℂ, |z.im| ≤ H → ‖f z‖ ≤ M

/-- If the height at the central direction reaches three quarters of
the real bound, the gain remains above half that bound on the cap. -/
theorem cap_high {g : (Fin k → ℝ) → ℝ} {H M D : ℝ} (hH : 0 < H) (hd : 1 ≤ D)
    (hs : 1 ≤ D*H) (hm : 0 ≤ M) (hg : ∀ x, colSq x = 1 → g x ∈ Icc (0:ℝ) M)
    (hb : CircleControl g H (M*Real.exp (D*H))) (hv : colSq v = 1) (hc : 3*M/4 ≤ g v)
    (hu : colSq u = 1) (hx : u ∈ cap v (aperture/D^2)) : M/2 ≤ g u := by
  by_cases hn : u = v
  · subst u; linarith
  obtain ⟨hp,ht⟩ := angle_bound hd hx
  obtain ⟨w,hw,ho,he⟩ := path_hits hv hu hn hp
  obtain ⟨f,hf,hr,hb'⟩ := hb v w hv hw ho
  have hreal (t : ℝ) : ‖f t‖ ≤ M := by
    have h := hg _ (path_unit hv hw ho t)
    rw [hr,Complex.norm_real,Real.norm_of_nonneg h.1]
    exact h.2
  have h₀ : f 0 = (g v:ℂ) := by simpa [path_zero] using hr 0
  have h := close_on_circle hf hH (zero_lt_one.trans_le hd) hs hm hreal hb' ht
  rw [hr,he,h₀,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at h
  linarith only [hc,(abs_le.mp h).1]

end CLRT.DirectionUpper
