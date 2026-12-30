module

public import CLRT.ReserveComparison
public import CLRT.SphereEquivalent
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Radial lower bounds for the invariant comparison in `sec:invariant`. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace CLRT.Reserve

variable {n k : ℕ} {a r y d b t H η z : ℝ}

private theorem large_shift (j : Fin k) (i : Fin (k+2)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ r : ℝ in atTop,
      c * Real.exp r * sphereF j (r^2) ≤ r * sphereF i ((2*r)^2) := by
  let p := ((k:ℝ)-1)/2
  let C := fun n : ℕ => ((2:ℝ)^(((n:ℝ)-3)/2)*Real.Gamma (n/2)/Real.sqrt Real.pi)
  have hC (n : ℕ) (hn : 0 < n) : 0 < C n := by
    have hg : 0 < Real.Gamma (n/2) := Real.Gamma_pos_of_pos (by positivity)
    unfold C
    positivity
  have hj : 0 < C k := hC k (Fin.pos j)
  have hi : 0 < C (k+2) := hC _ (by positivity)
  let B := 2 * C k
  let A := C (k+2) / 2
  have hB : 0 < B := by unfold B;positivity
  have hA : 0 < A := by unfold A;positivity
  have hm := (SphereEquivalent.normalized_limit j).eventually
    (gt_mem_nhds (show C k < B by unfold B;linarith))
  have hn := ((SphereEquivalent.normalized_limit i).comp
    (tendsto_id.const_mul_atTop (show (0:ℝ)<2 by norm_num))).eventually
      (lt_mem_nhds (show A < C (k+2) by unfold A;linarith))
  refine ⟨A/(B*2^(p+1)),by positivity,?_⟩
  filter_upwards [hm,hn,eventually_gt_atTop (0:ℝ)] with r hr hr' hr₀
  change Real.exp (-r) * r^p * sphereF j (r^2) < B at hr
  change A < Real.exp (-(2*r)) * (2*r)^((((k+2:ℕ):ℝ)-1)/2) * sphereF i ((2*r)^2) at hr'
  rw [show (((k+2:ℕ):ℝ)-1)/2 = p+1 by unfold p;push_cast;ring,
    Real.mul_rpow (by norm_num) hr₀.le,Real.rpow_add_one hr₀.ne'] at hr'
  have h := (mul_le_mul_of_nonneg_left hr.le hA.le).trans
    ((mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left hr'.le hB.le))
  apply le_of_mul_le_mul_left _ (show 0 < B*2^(p+1)*(Real.exp (-(2*r))*r^p) by positivity)
  have hh : Real.exp (-(2*r)) * Real.exp r = Real.exp (-r) := by
    rw [← Real.exp_add];congr 1;ring
  calc
    _ = A * (Real.exp (-r)*r^p*sphereF j (r^2)) := by rw [← hh];field_simp
    _ ≤ _ := h.trans_eq (by ring)

/-- Uniform in 0 ≤ w ≤ r, including small r. Compare first to radius 2r:
the exponential growth cancels exactly against the change of center. -/
theorem radial_shift (j : Fin k) (i : Fin (k+2)) :
    ∃ c : ℝ, 0 < c ∧ ∀ r w : ℝ, 0 ≤ w → w ≤ r →
      c * Real.exp w * sphereF j (r^2) ≤ (1+r) * sphereF i ((r+w)^2) := by
  obtain ⟨c,hc,hl⟩ := large_shift j i
  obtain ⟨R,hR⟩ := eventually_atTop.1 hl
  have hj := sphereF_pos j (sq_nonneg R)
  have hi := sphereF_pos i (le_refl (0:ℝ))
  refine ⟨min c (sphereF i 0 / (Real.exp R * sphereF j (R^2))),by positivity,?_⟩
  intro r w hw hwr
  have hr := hw.trans hwr
  have hp := sphereF_pos j (sq_nonneg r)
  have hn := sphereF_pos i (sq_nonneg (r+w))
  rcases le_total r R with h|h
  · rw [mul_assoc]
    have hle := mul_le_mul (Real.exp_le_exp.mpr (hwr.trans h))
      (sphereF_monotone j (show r^2 ≤ R^2 by gcongr)) hp.le (Real.exp_pos _).le
    refine (mul_le_mul (min_le_right _ _) hle (by positivity) (by positivity)).trans ?_
    rw [div_mul_cancel₀ _ (by positivity)]
    exact (sphereF_monotone i (sq_nonneg (r+w))).trans
      (le_mul_of_one_le_left hn.le (by linarith))
  · refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (Real.exp_pos _).le) hp.le).trans ?_
    have hh : Real.sqrt ((2*r)^2) ≤ Real.sqrt ((r+w)^2)+(r-w) := by
      rw [Real.sqrt_sq (by positivity),Real.sqrt_sq (by positivity)];linarith
    have hs := sphereF_shift i (sq_nonneg (r+w)) (sq_nonneg (2*r))
      (show (r+w)^2 ≤ (2*r)^2 by gcongr;linarith) hh
    apply le_of_mul_le_mul_right _ (Real.exp_pos (r-w))
    calc
      _ = c * Real.exp r * sphereF j (r^2) := by
        have : Real.exp w * Real.exp (r-w) = Real.exp r := by
          rw [← Real.exp_add];congr 1;ring
        nth_rw 1 [← this]
        ring
      _ ≤ _ := (hR _ h).trans ((mul_le_mul (by linarith : r ≤ 1+r) hs
        (sphereF_pos _ (sq_nonneg _)).le (by positivity)).trans_eq (by ring))


/-- A lower bound on the derivative throughout the useful radial range.
Only a one-sided approximation to the limiting cutoff is used. -/
theorem kd_shell (n : ℕ) (hz : 0 < z) {E : ℝ} (hE : 0 ≤ E) :
    ∃ c : ℝ, 0 < c ∧ ∀ a b t y d : ℝ, 0 < a → 0 ≤ b → a ≤ 3*b → b ≤ t →
      3*z ≤ t → z ≤ Real.sqrt y + E/t → 0 ≤ d →
      c * a^2 * Real.cosh (a*z) * sphereF (0:Fin (n+2)) ((b*t)^2) / (1+b*t) ≤
        kd n a (b*t) y d := by
  let i : Fin (n+2+2) := 0
  let j : Fin (n+2) := 0
  obtain ⟨c,hc,hb'⟩ := radial_shift j i
  let B := 4*((n:ℝ)+2)
  have hB : 0 < B := by unfold B; positivity
  refine ⟨c / (Real.exp (3*E) * B),by positivity,?_⟩
  intro a b t y d ha hb hab hbt ht hy hd
  let w := a * min z (Real.sqrt y)
  have hw : 0 ≤ w := mul_nonneg ha.le (le_min hz.le (Real.sqrt_nonneg _))
  have hwr : w ≤ b*t := by
    have h := mul_le_mul_of_nonneg_left (min_le_left z (Real.sqrt y)) ha.le
    unfold w
    nlinarith only [h,mul_le_mul_of_nonneg_right hab hz.le,mul_le_mul_of_nonneg_left ht hb]
  have ht' : 0 < t := by linarith
  have hw' : a*z ≤ w+3*E := by
    have h₁ : a*(E/t) ≤ 3*E := by
      rw [← mul_div_assoc, div_le_iff₀ ht']
      nlinarith only [mul_le_mul_of_nonneg_right (show a ≤ 3*t by linarith) hE]
    have h₂ : z ≤ min z (Real.sqrt y)+E/t := by
      rw [← min_add_add_right]
      exact le_min (le_add_of_nonneg_right (by positivity)) hy
    unfold w
    nlinarith only [h₁,mul_le_mul_of_nonneg_left h₂ ha.le]
  have hcosh : Real.cosh (a*z) ≤ Real.exp (3*E)*Real.exp w := by
    rw [Real.cosh_eq,← Real.exp_add]
    linarith only [Real.exp_le_exp.mpr (show -(a*z) ≤ 3*E+w by
      linarith [mul_pos ha hz]),Real.exp_le_exp.mpr (show a*z ≤ 3*E+w by linarith)]
  have hp := sphereF_pos j (sq_nonneg (b*t))
  have hrad := hb' (b*t) w hw hwr
  have hle : sphereF i ((b*t+w)^2) ≤ sphereF i ((b*t+a*Real.sqrt y)^2+a^2*d) := by
    apply sphereF_monotone
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    have hh : w ≤ a*Real.sqrt y := mul_le_mul_of_nonneg_left (min_le_right _ _) ha.le
    gcongr
  have hh := hrad.trans (mul_le_mul_of_nonneg_left
    (hle.trans (le_add_of_nonneg_right
      (sphereF_pos i (show 0 ≤ (b*t-a*Real.sqrt y)^2+a^2*d by positivity)).le))
    (by positivity))
  unfold kd
  calc
    _ ≤ c / (Real.exp (3*E) * B) * a^2 * (Real.exp (3*E)*Real.exp w) *
        sphereF j ((b*t)^2) / (1+b*t) := by gcongr
    _ ≤ _ := by
      unfold B
      unfold i j at *
      field_simp
      rwa [← mul_pow b t 2]

end CLRT.Reserve
