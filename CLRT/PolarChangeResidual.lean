module

public import CLRT.PolarChangeLinear
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
namespace CLRT.Favor
open Real Oracle FirstOrder
open Conditional (gaussian)
variable {n k : ℕ} {α a b q y d c C t A Y δ K : ℝ}

variable {M B η x ε L : ℝ}

def linear (n : ℕ) (α t a x : ℝ) (d : ℝ) :=
  slope n a d (sqrt (threshold n α t d)) x

theorem linear_cont (n : ℕ) (α t a x : ℝ) : Continuous (linear n α t a x) := by
  have hm : Continuous (fun d => (d,sqrt (threshold n α t d),x)) := by
    unfold threshold Rates.boundary
    fun_prop
  exact (slope_cont n a).comp hm

private theorem int_abs_const {g : ℝ → ℝ} (hi : Integrable g (chiSqLaw (n+1)))
    {c : ℝ} (h : ∀ᵐ v ∂chiSqLaw (n+1), |g v| ≤ c) :
    |∫ v, g v ∂chiSqLaw (n+1)| ≤ c := by
  have hh := abs_integral_le_integral_abs.trans
    (integral_mono_ae hi.abs (integrable_const c) h)
  simpa only [integral_const,probReal_univ,one_smul] using hh

theorem integrate_local {hα : α ∈ Ioo (0:ℝ) 1} (h : ChangeWindow n hα B M η)
    (ht : 2 ≤ t) (hε : ε ∈ Icc (0:ℝ) η) (ha : 0 ≤ a)
    {w m : Fin (n+1) → ℝ} (hw : colSq w ≤ B) (hm : colSq m = 1 - x^2)
    (hi : Integrable (localChange n α ε t a x w m)
      ((directions (n+1)).prod (chiSqLaw (n+1)))) :
    let J := ∫ d, ∫ v, localChange n α ε t a x w m (v,d) ∂directions (n+1) ∂chiSqLaw (n+1)
    |J - ε/t * colDot w m * (∫ d in Icc (1:ℝ) 2, linear n α t a x d ∂chiSqLaw (n+1))| ≤
      errorCost (zStar hα) M a (sqrt (1-x^2)) t * (ε^2 / t^2 * colSq w) ∧
    |J| ≤ ε*M * crudeCost (zStar hα) M a := by
  intro J
  have hM : 0 < M := by linarith only [h.min]
  have he := hε.1
  let g := linear n α t a x
  let G : ℝ → ℝ := (Icc (1:ℝ) 2).indicator g
  have hG : Integrable G (chiSqLaw (n+1)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      ((linear_cont n α t a x).continuousOn.integrableOn_compact isCompact_Icc)
  constructor
  · rw [← integral_indicator measurableSet_Icc,← integral_const_mul]
    unfold J
    rw [← integral_sub hi.integral_prod_right (hG.const_mul _)]
    apply int_abs_const (hi.integral_prod_right.sub (hG.const_mul _))
    filter_upwards [hi.prod_left_ae] with d hd
    by_cases hd' : d ∈ Icc (1:ℝ) 2
    · rw [Pi.sub_apply]
      change |(∫ v, localChange n α ε t a x w m (v,d) ∂directions (n+1)) -
        ε/t * colDot w m * G d| ≤ _
      rw [show G d = g d from indicator_of_mem hd' _]
      exact (local_bounds h ht hε ha hw hm hd' hd).1
    · simp only [Pi.sub_apply,localChange,hd',ite_false,integral_zero,G,
        indicator_of_notMem hd',mul_zero,sub_zero,abs_zero]
      exact mul_nonneg (errorCost_nonneg (zStar_spec hα).1 h.min ha _ _)
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  · apply int_abs_const hi.integral_prod_right
    filter_upwards [hi.prod_left_ae] with d hd
    by_cases hd' : d ∈ Icc (1:ℝ) 2
    · exact (local_bounds h ht hε ha hw hm hd' hd).2
    · simp only [localChange,hd',ite_false,integral_zero,abs_zero]
      unfold crudeCost
      positivity

theorem conditional_error {hα : α ∈ Ioo (0:ℝ) 1} (h : ChangeWindow n hα B M η)
    {f : ℝ → ℝ → ℝ} (hf : Measurable (Function.uncurry f)) (hL : 2 ≤ L)
    (ht : L ≤ t) (hε : ε ∈ Icc (0:ℝ) η) (ha : 0 ≤ a)
    {N u : Fin (n+2) → ℝ} (hN : colSq N = 1) (hu : colSq u = 1)
    (hw : colSq (field n (f t) N) ≤ B) :
    let J := exp (a^2/2) * cGain n α f ε L a u (t • N)
    |J - mainTerm n α f ε t a N u| ≤
      errorCost (zStar hα) M a (sqrt (1-colDot N u ^ 2)) t *
        (ε^2 / t^2 * colSq (field n (f t) N)) ∧
    |J| ≤ ε*M * crudeCost (zStar hα) M a := by
  intro J
  obtain ⟨H,hH⟩ := choose_frame _ hN
  obtain ⟨hi,he⟩ := cGain_formula hα hf ε hL ht a hN hu hH
  have hm : colSq (tailIn H u) = 1 - colDot N u ^ 2 := by rw [tail_sq hH,hu]
  have hs : colSq (tailIn H (field n (f t) N)) = colSq (field n (f t) N) := by
    rw [tail_sq hH,field_orth _ _ hN]
    ring
  have hr := integrate_local h (hL.trans ht) hε ha (hs.trans_le hw) hm hi
  simp only [tail_dot hH,field_orth _ _ hN,zero_mul,sub_zero,hs,← he] at hr
  exact hr

/-- Conditional size holds exactly. At zero shift the error and the
first-order term vanish for every observed direction. -/
theorem dirRule_similar {hα : α ∈ Ioo (0:ℝ) 1} (h : ChangeWindow n hα B M η)
    {f : ℝ → ℝ → ℝ} (hf : Measurable (Function.uncurry f)) (hL : 2 ≤ L)
    (hε : ε ∈ Icc (0:ℝ) η)
    (hw : ∀ t ≥ L, ∀ N : Fin (n+2) → ℝ, colSq N = 1 → colSq (field n (f t) N) ≤ B) :
    CondSimilar α (dirRule n hα f hf ε L) := by
  intro m
  filter_upwards [known_clrt_condSimilar n hα m] with T hT
  change conditionalRejection (clrtLevel n hα).1 T = α at hT
  refine Eq.trans ?_ hT
  rw [← sub_eq_zero]
  have hi (ψ : Test (Columns (n+2))) :
      Integrable (fun S => ψ.reject (S,T)) (gaussian 0) :=
    (show Test (Fin (n+2) → ℝ) from ⟨fun S => ψ.reject (S,T),
      ψ.measurable.comp (measurable_id.prodMk measurable_const),fun _ => ψ.bounds _⟩).integrable _
  rw [conditionalRejection,conditionalRejection,← integral_sub (hi _) (hi _)]
  simp only [change_eq]
  rcases lt_or_ge (sqrt (colSq T)) L with ht|ht
  · simp [change,ht.not_ge]
  have hp : 0 < sqrt (colSq T) := by linarith
  have hu := lineUnit_unit T (sqrt_pos.mp hp)
  have he := (conditional_error h hf hL ht hε le_rfl hu hu (hw _ ht _ hu)).2
  have hh : sqrt (colSq T) • lineUnit T = T := by
    rw [lineUnit,smul_inv_smul₀ hp.ne']
  simpa only [hh,cGain,zero_smul,crudeCost,zero_pow (by decide : 2 ≠ 0),
    zero_div,exp_zero,one_mul,mul_zero,zero_mul,abs_nonpos_iff] using he

end CLRT.Favor

