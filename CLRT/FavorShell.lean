module

public import CLRT.PolarChangeDefs
public import CLRT.FavorPrimitive
public import CLRT.FavorField
public import CLRT.OracleCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! Calibration and integration over residuals in `sec:angular`. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace CLRT.Favor
open Real FirstOrder Oracle
variable {n : ℕ} {u : Fin (n+2) → ℝ} {a b B d r t ε α z C c γ L : ℝ}

theorem radius_close (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ t b : ℝ, 2 ≤ t → 0 < b → b/2 ≤ t →
    ∀ d ∈ Icc (1:ℝ) 2, |√(threshold n α t d) - zStar hα| ≤ D/(b*t) := by
  obtain ⟨K,hK,hk⟩ := cut_rate n hα
  let M := √(knownCritical n α 0)
  refine ⟨2*(2*M+K),by unfold M; positivity,?_⟩
  intro t b ht hb hbt d hd
  have ht' : 0 < t := by linarith
  let q := t^2
  let c := knownCritical n α q
  have hq : 0 < q := by unfold q; positivity
  have hc : 0 < c := critical_positive n hα _
  have hd' : 0 ≤ d := zero_le_one.trans hd.1
  let w := d/(q+c)
  have hw : 0 ≤ w := by unfold w; positivity
  have hw' : w ≤ 1 := (div_le_one (by positivity : 0 < q+c)).mpr
    (by unfold q; nlinarith [hd.2])
  have hr : 1-w ≤ √(1-w) :=
    le_sqrt_of_sq_le (by nlinarith)
  have hu : √(1-w) ≤ 1 := sqrt_le_one.mpr (by linarith)
  have hj : q*w ≤ 2 := by
    unfold w
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith [hd.2]
  have hm : √c ≤ M := cut_upper n hα q
  have h₁ : q * |√(threshold n α t d) - √c| ≤ 2*M := by
    change q * |√(c*(1-w)) - √c| ≤ _
    rw [sqrt_mul hc.le, abs_of_nonpos (sub_nonpos.mpr
      (mul_le_of_le_one_right (sqrt_nonneg _) hu))]
    calc
      _ ≤ q*w*√c := by
        linarith only [mul_le_mul_of_nonneg_left hr (mul_nonneg hq.le (sqrt_nonneg c))]
      _ ≤ _ := mul_le_mul hj hm (sqrt_nonneg _) (by norm_num)
  have hf : q * |√(threshold n α t d) - zStar hα| ≤ 2*M+K := (mul_le_mul_of_nonneg_left (abs_sub_le (√(threshold n α t d)) (√c)
      (zStar hα)) hq.le).trans (by rw [mul_add]; exact add_le_add h₁ (hk _ hq))
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact (mul_le_mul_of_nonneg_right (show b*t ≤ 2*q by unfold q; nlinarith)
    (abs_nonneg _)).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hf (by norm_num))

def core (n : ℕ) (α t a B : ℝ) (u : Fin (n+2) → ℝ) (v : Fin (n+2) → ℝ) (d : ℝ) :=
  colDot (field n (g n t) v) u * (exp (B*colDot v u) *
    slope n a d (√(threshold n α t d)) (colDot v u))

def angularCore (n : ℕ) (α t a B : ℝ) (u : Fin (n+2) → ℝ) (d : ℝ) :=
  ∫ v, negDiv n (g n t) (v 0) * primitive n a B d (√(threshold n α t d))
    (colDot v u) ∂directions (n+2)

theorem core_int (ht : 2 ≤ t) (u : Fin (n+2) → ℝ) (α a B : ℝ) :
    Integrable (Function.uncurry (core n α t a B u))
      ((directions (n+2)).prod ((chiSqLaw (n+1)).restrict (Icc 1 2))) := by
  have hg : ContinuousOn (g n t) (Icc (-1:ℝ) 1) :=
    fun x hx => (g_diff n ht hx).continuousAt.continuousWithinAt
  have hx := transform_cont (0 : Fin (n+3))
  have hf : ContinuousOn (fun p : (Fin (n+2) → ℝ) × ℝ => g n t (p.1 0))
      (unitSet (n+2) ×ˢ Icc 1 2) :=
    (coord_comp hg 0).comp continuous_fst.continuousOn (fun _ hp => hp.1)
  have hc : ContinuousOn (Function.uncurry (core n α t a B u)) (unitSet (n+2) ×ˢ Icc 1 2) := by
    change ContinuousOn (fun p : (Fin (n+2) → ℝ) × ℝ => core n α t a B u p.1 p.2) _
    simp only [core,field_dot]
    unfold slope threshold Rates.boundary colDot
    fun_prop
  have hi := hc.integrableOn_compact (μ := (directions (n+2)).prod (chiSqLaw (n+1)))
    ((unit_compact _).prod isCompact_Icc)
  have he : ∀ᵐ v ∂directions (n+2), v ∈ unitSet (n+2) := directions_unit 0
  rwa [IntegrableOn,← Measure.prod_restrict,Measure.restrict_eq_self_of_ae_mem he] at hi

theorem core_angular (ht : 2 ≤ t) (hu : colSq u = 1) (α a B d : ℝ) :
    (∫ v, core n α t a B u v d ∂directions (n+2)) = angularCore n α t a B u d :=
  transfer (fun _ hx => g_diff n ht hx) (g_contDeriv n ht) hu a B d _

theorem core_residual (n : ℕ) (α t ε a B : ℝ) (u v : Fin (n+2) → ℝ) :
    mainTerm n α (g n) ε t a v u * exp (B*colDot v u) =
    ε/t * ∫ d in Icc (1:ℝ) 2, core n α t a B u v d ∂chiSqLaw (n+1) := by
  simp only [mainTerm,core,integral_const_mul]
  ring

theorem main_average (ht : 2 ≤ t) (hu : colSq u = 1) (α ε a B : ℝ) :
    let m := fun v => mainTerm n α (g n) ε t a v u * exp (B*colDot v u)
    let μ := (chiSqLaw (n+1)).restrict (Icc 1 2)
    Integrable m (directions (n+2)) ∧ Integrable (angularCore n α t a B u) μ ∧
      (∫ v, m v ∂directions (n+2)) = ε/t * ∫ d, angularCore n α t a B u d ∂μ := by
  intro m μ
  have hi := core_int ht u α a B
  refine ⟨(hi.integral_prod_left.const_mul (ε/t)).congr
    (ae_of_all _ fun v => (core_residual n α t ε a B u v).symm),
    hi.integral_prod_right.congr (ae_of_all _ (core_angular ht hu α a B)),?_⟩
  unfold m
  simp_rw [core_residual]
  rw [integral_const_mul,integral_integral_swap hi]
  exact congrArg (ε/t * ·) (integral_congr_ae (ae_of_all _ (core_angular ht hu α a B)))

end CLRT.Favor
