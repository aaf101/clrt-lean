module

public import CLRT.ReserveSegment
public import CLRT.DirectionUpperCap
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Radial likelihood for the moving invariant improvement in `sec:angular`. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace CLRT.MovingReserve
open Reserve DirectionUpper

variable {n k : ℕ} {a r y d b t H η z D Q v : ℝ}

private theorem exp_coord (j : Fin k) (hr : 0 ≤ r) :
    (∫ u, Real.exp (r*u j) ∂directions k) = sphereF j (r^2) ∧
      Integrable (fun u => Real.exp (r*u j)) (directions k) := by
  have he : (∫ u, Real.exp (r*u j) ∂directions k) = sphereF j (r^2) := by
    rw [sphereF,Real.sqrt_sq hr]
  refine ⟨he,?_⟩
  by_contra h
  rw [integral_undef h] at he
  exact (sphereF_pos j (sq_nonneg _)).ne' he.symm

private theorem cap_profile (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 0 ≤ r →
      c * Real.exp ((9/10)*r) ≤ sphereF (0:Fin (n+1)) (r^2) := by
  obtain ⟨c,hc,h⟩ := cap_lower n (show 0 < (1/10:ℝ) by norm_num)
  obtain ⟨R,hR,hh⟩ := ((eventually_ge_atTop (1:ℝ)).and h).exists
  let e : Fin (n+1) → ℝ := Pi.single 0 1
  have he : colSq e = 1 := by simp [e,colSq,Pi.single_apply,ite_pow]
  let A := cap e ((1/10)/R^2)
  have ha : 0 < (directions (n+1)).real A := by
    have hr := hc.trans_le (hh e he)
    exact pos_of_mul_pos_right hr (pow_nonneg (zero_le_one.trans hR) _)
  have hme := cap_meas e ((1/10)/R^2)
  refine ⟨_,ha,?_⟩
  intro r hr
  obtain ⟨he',hi⟩ := exp_coord (0:Fin (n+1)) hr
  rw [← he',← smul_eq_mul,← setIntegral_const,← integral_indicator hme]
  refine integral_mono ((integrable_const _).indicator hme) hi ?_
  intro u
  by_cases hu : u ∈ A
  · rw [indicator_of_mem hu,Real.exp_le_exp,mul_comm _ r]
    refine mul_le_mul_of_nonneg_left ?_ hr
    change 1-colDot u e ≤ (1/10)/R^2 at hu
    have hd : colDot u e = u 0 := by simp [e,colDot,Pi.single_apply]
    rw [hd] at hu
    linarith [div_le_self (by norm_num : (0:ℝ) ≤ 1/10) (show 1 ≤ R^2 by nlinarith)]
  · rw [indicator_of_notMem hu];positivity


private theorem growth (n : ℕ) :
    ∃ c : ℝ, 0<c ∧ ∀ r v : ℝ, 0 ≤ r → 0 ≤ v →
      c * Real.exp ((9/10)*v) * sphereF (0:Fin (n+1)) (r^2) ≤
        sphereF (0:Fin (n+1)) ((r+v)^2) := by
  obtain ⟨c,hc,h⟩ := cap_profile n
  refine ⟨c/(1+c),by positivity,?_⟩
  intro r v hr hv
  let j := (0:Fin (n+1))
  obtain ⟨h₁,hi⟩ := exp_coord j hr
  obtain ⟨h₂,hj⟩ := exp_coord j (add_nonneg hr hv)
  have h₃ : Real.exp (9/10*v)*sphereF j (r^2) ≤
      sphereF j ((r+v)^2)+Real.exp (9/10*(r+v)) := by
    rw [← h₁,← h₂,← integral_const_mul]
    have ht := hj.add (integrable_const (Real.exp (9/10*(r+v))))
    have he := integral_add hj (integrable_const (Real.exp (9/10*(r+v))))
    rw [integral_const,probReal_univ,one_smul] at he
    rw [← he]
    refine integral_mono (hi.const_mul _) ht fun u => ?_
    dsimp only [Pi.add_apply]
    rw [← Real.exp_add]
    rcases le_total (9/10) (u j) with h'|h'
    · exact le_add_of_le_of_nonneg (Real.exp_le_exp.mpr (by
        linarith only [mul_le_mul_of_nonneg_left h' hv])) (Real.exp_pos _).le
    · exact le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.mpr (by
        linarith only [mul_le_mul_of_nonneg_left h' hr]))
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have h₄ := h (r+v) (add_nonneg hr hv)
  linarith only [h₄,mul_le_mul_of_nonneg_left h₃ hc.le]

theorem kd_large (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ D t a b y d : ℝ, 0<D → 3*D≤t → 0<a → 0≤b → 3*b≤a →
      D*t ≤ d →
      c*a^2*Real.exp (9/10*D*a)*sphereF (0:Fin (n+2)) ((b*t)^2) / (1+b*t) ≤
        kd n a (b*t) y d := by
  let j : Fin (n+2) := 0
  let i : Fin (n+2+2) := 0
  obtain ⟨c₁,h₁,h⟩ := growth (n+3)
  obtain ⟨c₂,h₂,h'⟩ := radial_shift j i
  refine ⟨c₁*c₂/(4*((n:ℝ)+2)),by positivity,?_⟩
  intro D t a b y d hD ht ha hb hab hd
  have ht' : 0 < t := by linarith
  have hp : 0 ≤ d := (mul_nonneg hD.le ht'.le).trans hd
  have hr : 0 ≤ b*t := by positivity
  have hu : (b*t+D*a)^2 ≤ (b*t+a*Real.sqrt y)^2+a^2*d := by
    have h₀ : 2*b*t+D*a ≤ a*t := by
      linarith only [mul_le_mul_of_nonneg_right hab ht'.le,
        mul_le_mul_of_nonneg_left ht ha.le]
    have h₁ : (b*t)^2 ≤ (b*t+a*Real.sqrt y)^2 := by
      exact pow_le_pow_left₀ hr (le_add_of_nonneg_right (by positivity)) 2
    linarith only [h₁,mul_le_mul_of_nonneg_left h₀ (mul_nonneg hD.le ha.le),
      mul_le_mul_of_nonneg_left hd (sq_nonneg a)]
  specialize h (b*t) (D*a) hr (by positivity)
  specialize h' (b*t) 0 le_rfl hr
  rw [Real.exp_zero,mul_one,add_zero] at h'
  have hl : c₁ * Real.exp (9/10*(D*a)) * (c₂*sphereF j ((b*t)^2)) ≤
      (1+b*t)*(sphereF i ((b*t+a*Real.sqrt y)^2+a^2*d) +
        sphereF i ((b*t-a*Real.sqrt y)^2+a^2*d)) := by
    refine (mul_le_mul_of_nonneg_left h' (by positivity)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((h.trans (sphereF_monotone i hu)).trans
      (le_add_of_nonneg_right (sphereF_pos i (by positivity)).le)) (by positivity)
  unfold kd
  change _ ≤ a^2 * (sphereF i _ + sphereF i _) / _
  rw [mul_assoc (9/10:ℝ)]
  field_simp
  rw [← mul_pow b t 2]
  unfold j at hl
  simpa only [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using hl

end CLRT.MovingReserve
