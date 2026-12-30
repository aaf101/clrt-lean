module

public import CLRT.ChartSpread
public import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The complex quadric and the imaginary great circles in `eq:complex`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Metric
namespace CLRT.Chart
open DirectionUpper Rates Upper FirstOrder
variable {k n : ℕ}

private theorem orthogonal (v : Fin (n+2) → ℝ) (hv : colSq v = 1) :
    ∃ w, colSq w = 1 ∧ colDot v w = 0 := by
  let e : Fin (n+2) → Fin (n+2) → ℝ := fun i : Fin (n+2) => Pi.single i (1:ℝ)
  have he (i : Fin (n+2)) : colSq (e i) = 1 := by simp [e,colSq,Pi.single_apply]
  obtain ⟨H,hH⟩ := rotate_exists (e 0) v ((he _).trans hv.symm)
  refine ⟨rotate H (e 1),by rw [rot_sq,he],?_⟩
  rw [← hH, rotate_dot]
  simp [colDot,e,Pi.single_apply]

private theorem perpendicular (v W : Fin (n+2) → ℝ) (hv : colSq v = 1) (ho : colDot v W = 0) :
    ∃ w, colSq w = 1 ∧ colDot v w = 0 ∧ ∀ i, Real.sqrt (colSq W) * w i = W i := by
  by_cases hw : colSq W = 0
  · obtain ⟨w,hw',ho'⟩ := orthogonal v hv
    refine ⟨w,hw',ho',?_⟩
    rw [hw,(colSq_eq_zero _).mp hw]
    simp
  have ht : 0 < colSq W := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hw)
  have he : 0 < Real.sqrt (colSq W) := Real.sqrt_pos.mpr ht
  refine ⟨(Real.sqrt (colSq W))⁻¹ • W,?_,?_,fun i => ?_⟩
  · rw [colSq_smul,inv_pow,Real.sq_sqrt ht.le,inv_mul_cancel₀ hw]
  · simpa only [colDot,Pi.smul_apply,smul_eq_mul,mul_left_comm (v _),← Finset.mul_sum,mul_zero]
      using congrArg (fun x => (Real.sqrt (colSq W))⁻¹ * x) ho
  · simp [he.ne']


/-- `eq:complex`. Every point of the complex quadric in the chart is a purely
imaginary displacement along a real great circle. -/
theorem decompose {u : Fin (n+2) → ℂ}
    (hr : colSq (reCol u) = 1 + colSq (imCol u)) (ho : colDot (reCol u) (imCol u) = 0) :
    ∃ (y : ℝ) (v w : Fin (n+2) → ℝ), 0 ≤ y ∧ y^2 ≤ colSq (imCol u) ∧
      colSq v = 1 ∧ colSq w = 1 ∧ colDot v w = 0 ∧
      ∀ a : ℝ, line v w a (y*Complex.I) = fun i => (a:ℂ) * u i := by
  let d := Real.sqrt (colSq (imCol u))
  let l := Real.sqrt (1 + d^2)
  let v := l⁻¹ • reCol u
  have h₀ : 0 ≤ colSq (imCol u) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hd : d^2 = colSq (imCol u) := Real.sq_sqrt h₀
  have hl : 0 < l := by unfold l; positivity
  have hv : colSq v = 1 := by
    rw [colSq_smul,hr,← hd,inv_pow,show l^2 = 1+d^2 from Real.sq_sqrt (by positivity),
      inv_mul_cancel₀ (by positivity)]
  have ho' : colDot v (imCol u) = 0 := by
    simpa only [colDot,v,Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum,mul_zero]
      using congrArg (fun x => l⁻¹ * x) ho
  obtain ⟨w,hw,hw',he⟩ := perpendicular v (imCol u) hv ho'
  have hy : 0 ≤ Real.arsinh d := Real.arsinh_nonneg_iff.mpr (Real.sqrt_nonneg _)
  refine ⟨Real.arsinh d,v,w,hy,?_,hv,hw,hw',fun a => ?_⟩
  · have hs := Real.self_le_sinh_iff.mpr hy
    rw [Real.sinh_arsinh] at hs
    exact (pow_le_pow_left₀ hy hs _).trans_eq hd
  · funext i
    have h₁ : l * v i = (u i).re := by simp [v,hl.ne',reCol]
    have h₂ : d * w i = (u i).im := he i
    rw [line,Complex.cos_mul_I,Complex.sin_mul_I,← Complex.ofReal_cosh,← Complex.ofReal_sinh,
      Real.cosh_arsinh,Real.sinh_arsinh]
    apply congrArg ((a:ℂ)*·)
    change (l:ℂ)*_ + _ = _
    rw [← Complex.ofReal_mul,h₁,mul_right_comm,← Complex.ofReal_mul,h₂,Complex.re_add_im]


def extension (ψ φ : Test (Columns k)) (a b : ℝ) (u : Fin k → ℂ) :=
  (complexGain ψ φ (fun i => (a:ℂ)*u i) (fun i => (b:ℂ)*u i) +
   complexGain ψ φ (fun i => ((-a:ℝ):ℂ)*u i) (fun i => (b:ℂ)*u i)) / 2

theorem extension_entire (ψ φ : Test (Columns k)) (a b : ℝ) {u : ℂ → Fin k → ℂ}
    (hu : Differentiable ℂ u) : Differentiable ℂ (fun z => extension ψ φ a b (u z)) := by
  have hs (x : ℝ) : Differentiable ℂ (fun z => fun i => (x:ℂ) * u z i) :=
    differentiable_pi.mpr fun i => (differentiable_pi.mp hu i).const_mul _
  exact ((complexGain_entire ψ φ (hs a) (hs b)).add
    (complexGain_entire ψ φ (hs (-a)) (hs b))).div_const _

theorem extension_meas (ψ φ : Test (Columns k)) (a b : ℝ) :
    Measurable (extension ψ φ a b) := by
  let d := fun (x : ℝ) (u : Fin k → ℂ) (i : Fin k) => (x:ℂ)*u i
  have hd (x : ℝ) : Measurable (d x) := by unfold d; fun_prop
  have hs (x : ℝ) := (complexGain_measurable ψ φ).comp ((hd x).prodMk (hd b))
  exact ((hs a).add (hs (-a))).div_const (2:ℂ)

theorem extension_real (ψ φ : Test (Columns k)) (a b : ℝ) (u : Fin k → ℝ) :
    extension ψ φ a b (fun i => (u i : ℂ)) = (pairGain ψ φ a b u : ℂ) := by
  have he (c : ℝ) : (fun i => (c:ℂ) * (u i:ℂ)) = fun i => ((c • u) i:ℂ) := by
    ext i
    simp
  rw [extension,he,he,he,complexGain_real,complexGain_real,pairGain]
  push_cast
  rfl

theorem real_frequent {f g : ℂ → ℂ} (h : ∀ t : ℝ, f t = g t) :
    ∃ᶠ z : ℂ in 𝓝[≠] (0:ℂ), f z = g z := by
  have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
  intro hn
  obtain ⟨x,hx⟩ := (ht.eventually hn).exists
  exact hx (h x)

/-- The paired strip estimate continues to every point on the quadric
with sufficiently short imaginary part. -/
theorem circle_transport {ψ φ : Test (Columns (n+2))} {a b H M : ℝ}
    (hg : CircleControl (pairGain ψ φ a b) H M) {u : Fin (n+2) → ℂ}
    (hr : colSq (reCol u) = 1 + colSq (imCol u)) (ho : colDot (reCol u) (imCol u) = 0)
    (hH : 0 ≤ H) (hu : colSq (imCol u) ≤ H^2) :
    ‖extension ψ φ a b u‖ ≤ M := by
  obtain ⟨y,v,w,hy,hy',hv,hw,hvw,he⟩ := decompose hr ho
  obtain ⟨f,hf,hfr,hb⟩ := hg v w hv hw hvw
  let g := fun z => (analyticGain ψ φ a b v w z + analyticGain ψ φ (-a) b v w z)/2
  have hh : Differentiable ℂ g := ((analyticGain_entire ψ φ v w a b).add
    (analyticGain_entire ψ φ v w (-a) b)).div_const _
  have hfg : f = g := by
    refine AnalyticOnNhd.eq_of_frequently_eq (fun z _ => hf.analyticAt z)
      (fun z _ => hh.analyticAt z) (real_frequent fun x => ?_)
    rw [hfr,pairGain]
    unfold g
    rw [analyticGain_real,analyticGain_real]
    push_cast
    rfl
  have h₁ : |((y:ℂ)*Complex.I).im| ≤ H := by
    rw [Complex.mul_I_im, Complex.ofReal_re, abs_of_nonneg hy]
    exact le_of_sq_le_sq (hy'.trans hu) hH
  specialize hb _ h₁
  rw [hfg] at hb
  unfold g analyticGain at hb
  rw [he,he,he] at hb
  exact hb

end CLRT.Chart
