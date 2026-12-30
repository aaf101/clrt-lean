module

public import CLRT.CriticalZeroDefs
public import CLRT.CriticalBoundaryDefs
public import CLRT.ABCDiffStats
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace CLRT.ABC
open AngularMixture FirstOrder

variable {n k : ℕ} {C : Coordinates} {α x : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}
  {ψ : Test (Columns (n+2))}

theorem edgeBoundary_eq (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (ψ : Test (Columns (n+2))) (t : ℝ) (p : Columns (n+2)) :
    (edgeBoundary n hα ψ t p : ℂ) =
      (↑(ψ.reject p-(clrtLevel n hα).1.reject p):ℂ) *
        boundarySlope t (colSq p.2) (yRef n α p) (dStat p) 0 := by
  rw [edgeBoundary, boundarySlope_zero,yBound,yRef]
  push_cast
  ring_nf

def edgeJ (t q y d : ℝ) :=
  Real.exp (t*q/2) * (t/2) * ((1+t*q)*y+d-q)

def realJ (t q y d v : ℝ) :=
  Real.exp (t*(((1-v)*q+v*(y+d))/2)) * Real.cosh (t*Real.sqrt (v*(1-v)*q*y))

theorem realJ_ofReal (t q y d v : ℝ) : (realJ t q y d v : ℂ) = J t q y d v := by
  simp only [realJ,J,Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_cosh]

private theorem cosh_factor_limit (t : ℝ) {q y : ℝ} (hq : 0 ≤ q) (hy : 0 ≤ y) :
    Tendsto (fun x => (Real.cosh (t*Real.sqrt (x*(1-x)*q*y))-1)/x) (𝓝[>] 0)
      (𝓝 (t^2*q*y/2)) := by
  apply cosh_zero_quot
  · have h : Continuous (fun x => t*Real.sqrt (x*(1-x)*q*y)) := by fun_prop
    simpa using h.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  · have h : Continuous (fun x => t^2*(1-x)*q*y) := by fun_prop
    have ht := h.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
    simp only [sub_zero,mul_one] at ht
    apply ht.congr'
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with x hx
    have h0 := hx.1
    have h1 := sub_nonneg.mpr hx.2
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    field_simp

private theorem exp_factor (t q y d : ℝ) :
    HasDerivAt (fun x => Real.exp (t*(((1-x)*q+x*(y+d))/2)))
      (Real.exp (t*q/2) * (t*((y+d-q)/2))) 0 := by
  have h := ((((hasDerivAt_id' (0:ℝ)).const_sub 1).mul_const q).add
    ((hasDerivAt_id' (0:ℝ)).mul_const (y+d))).div_const 2
  convert (h.const_mul t).exp using 1
  simp only [Pi.add_apply]
  ring_nf

/-- Right derivative of the Gaussian kernel in `eq:ABC` at zero angle. -/
theorem realJ_limit (t : ℝ) {q y : ℝ} (hq : 0 ≤ q) (hy : 0 ≤ y) (d : ℝ) :
    Tendsto (fun x => (realJ t q y d x - Real.exp (t*q/2))/x)
      (𝓝[>] 0) (𝓝 (edgeJ t q y d)) := by
  have he := exp_factor t q y d
  have hh := (he.continuousAt.continuousWithinAt (s := Ioi 0) |>.tendsto).mul
    (cosh_factor_limit t hq hy)
  have hu := hh.add he.tendsto_slope_zero_right
  simp only [zero_add,sub_zero,zero_mul,one_mul,add_zero, mul_div_assoc',smul_eq_mul] at hu
  convert hu using 2
  · unfold realJ
    ring_nf
  · unfold edgeJ
    ring_nf

variable {B t : ℝ} {y d : Columns k → ℝ}

private def major (B t : ℝ) (p : Columns k) :=
  ((1+|B|)^2 * Real.exp (t*B/2)) * ((1+colSq p.1+colSq p.2)^2 *
    Real.exp (t*(colSq p.1+colSq p.2)/2))

private theorem major_integrable (B : ℝ) (ht : t < 1) :
    Integrable (major (k := k) B t) (columnsLaw 0 0) :=
  (poly_exp_cols_integrable ht 2).const_mul _

private theorem Stats.major (h : Stats B y d) (ht : t ∈ Ioo (0:ℝ) 1)
    (hx : x ∈ Ioc (0:ℝ) 1) (p : Columns k) :
    ‖(realJ t (colSq p.2) (y p) (d p) x - Real.exp (t*colSq p.2/2)) / x‖ ≤
      ABC.major B t p := by
  have hu := h.J_bound ht.2 (left_mem_Icc.mpr ht.1.le) ⟨hx.1.le,hx.2⟩ p
  rw [norm_div, Real.norm_of_nonneg hx.1.le,div_le_iff₀' hx.1,← Complex.norm_real,
    Complex.ofReal_sub,realJ_ofReal,mul_div_assoc,Complex.ofReal_exp,Complex.ofReal_mul]
  simpa only [Complex.ofReal_zero,sub_zero,ABC.major] using hu

theorem Stats.edgeJ_integrable (h : Stats B y d) (ht : t ∈ Ioo (0:ℝ) 1)
    (ψ φ : Test (Columns k)) :
    Integrable (fun p => (ψ.reject p-φ.reject p) * edgeJ t (colSq p.2) (y p) (d p))
      (columnsLaw 0 0) := by
  have hm := ψ.measurable
  have hm' := φ.measurable
  have hy := h.ym
  have hd := h.dm
  refine (major_integrable B ht.2).mono' (by unfold edgeJ colSq; fun_prop) (ae_of_all _ fun p => ?_)
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans ?_
  · simpa only [Complex.norm_real] using reject_norm ψ φ p
  · have hq : 0 ≤ colSq p.2 := by unfold colSq; positivity
    refine le_of_tendsto (realJ_limit t hq (h.yn p) (d p)).norm ?_
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with x hx
    exact h.major ht hx p

theorem Stats.quotient_limit (h : Stats B y d) (ht : t ∈ Ioo (0:ℝ) 1)
    (ψ φ : Test (Columns k)) :
    Tendsto (fun x => ∫ p, (ψ.reject p-φ.reject p) *
        ((realJ t (colSq p.2) (y p) (d p) x - Real.exp (t*colSq p.2/2))/x) ∂columnsLaw 0 0)
      (𝓝[>] 0) (𝓝 (∫ p, (ψ.reject p-φ.reject p) *
        edgeJ t (colSq p.2) (y p) (d p) ∂columnsLaw 0 0)) := by
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ (major_integrable B ht.2)
    (ae_of_all _ fun p => ?_)
  · refine Eventually.of_forall fun x => ?_
    have hm := ψ.measurable
    have hm' := φ.measurable
    have hy := h.ym
    have hd := h.dm
    unfold realJ colSq
    fun_prop
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with x hx
    refine ae_of_all _ fun p => ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (by simpa only [Complex.norm_real] using reject_norm ψ φ p)).trans (h.major ht hx p)
  · have hq : 0 ≤ colSq p.2 := by unfold colSq; positivity
    exact (realJ_limit t hq (h.yn p) (d p)).const_mul _


theorem Stats.quotient_integrable (h : Stats B y d) (ht : t ∈ Ioo (0:ℝ) 1)
    (ψ φ : Test (Columns k)) (hx : x ∈ Ioc (0:ℝ) 1) :
    Integrable (fun p => (ψ.reject p-φ.reject p) *
        ((realJ t (colSq p.2) (y p) (d p) x - Real.exp (t*colSq p.2/2))/x))
      (columnsLaw 0 0) := by
  have hm := ψ.measurable
  have hm' := φ.measurable
  have hy := h.ym
  have hd := h.dm
  refine (major_integrable B ht.2).mono' (by unfold realJ colSq; fun_prop)
    (ae_of_all _ fun p => ?_)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (by simpa only [Complex.norm_real] using reject_norm ψ φ p)).trans (h.major ht hx p)

end CLRT.ABC
