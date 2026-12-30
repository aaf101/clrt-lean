module

public import CLRT.KummerSeriesJoint
public import CLRT.ImplicitGraph
import Mathlib.Tactic.Linarith

/-!
# Local holomorphic branches for the Kummer zero

Use the joint analytic implicit function theorem in the parameter
coordinate. Uniqueness in the implicit chart and conjugation symmetry
keep the parameter real for real arguments.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric
open scoped ComplexConjugate
namespace CLRT.Kummer

private theorem conj_pochhammer (s : ℂ) (j : ℕ) :
    conj ((ascPochhammer ℂ j).eval s) = (ascPochhammer ℂ j).eval (conj s) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [ascPochhammer_succ_eval,ascPochhammer_succ_eval,map_mul,map_add,map_natCast,ih]

/-- `lem:angular`. The zero set in the parameter is invariant under
conjugation when the argument is real. -/
theorem conj_M (s : ℂ) (x : ℝ) : conj (M s x) = M (conj s) x := by
  rw [M,M,Complex.conj_tsum]
  apply tsum_congr
  intro j
  simp only [coeff,map_mul,map_div₀,map_pow,Complex.conj_ofReal,conj_pochhammer,
    map_natCast,map_one,map_ofNat]

/-- `lem:angular`. Common properties of the local and glued branches,
with the argument of M as the independent variable. -/
structure RootChart (U : Set ℂ) (f : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ f U
  domain : ∀ z ∈ U, 1/2 < z.re
  strip : ∀ z ∈ U, (f z).re ∈ Ioo (-1:ℝ) 0
  zero : ∀ z ∈ U, M (f z) z = 0
  bound : ∀ z ∈ U, ‖f z + 1/2‖ < 1
  real : ∀ t : ℝ, (t:ℂ) ∈ U → (f t).im = 0

private theorem local_graph {s x : ℝ} (he : M s x = 0)
    (hd : deriv (fun r : ℂ => M r x) s ≠ 0) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f (x:ℂ) ∧ f x = s ∧
      (∀ᶠ z in 𝓝 (x:ℂ), M (f z) z = 0) ∧
      (∀ᶠ p : ℂ × ℂ in 𝓝 ((x:ℂ),(s:ℂ)), M p.2 p.1 = 0 → f p.1 = p.2) := by
  let H := fun p : ℂ × ℂ => M p.2 p.1
  have ha : AnalyticAt ℂ H ((x:ℂ),(s:ℂ)) :=
    (joint_analytic ((s:ℂ),(x:ℂ) )).comp_of_eq (analyticAt_snd.prod analyticAt_fst) rfl
  obtain ⟨f,hf,hx,hz,hu⟩ := implicit_graph ha hd
  refine ⟨f,hf,hx,?_,?_⟩
  · filter_upwards [hz] with z h
    exact h.trans he
  · filter_upwards [hu] with p h hp
    exact h (hp.trans he.symm)

private theorem centered_bound {s : ℝ} (hs : s ∈ Ioo (-1:ℝ) 0) :
    ‖(s:ℂ) + 1/2‖ < 1 := by
  have h : |s + 1/2| < 1 := abs_lt.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩
  simpa using (show ‖((s+1/2:ℝ):ℂ)‖ < 1 by rwa [Complex.norm_real,Real.norm_eq_abs])

/-- `lem:angular`. A simple zero in the real parameter interval gives a
local analytic branch on a disk centered at the real argument. -/
theorem local_chart {s x : ℝ} (hx : 1/2 < x) (hs : s ∈ Ioo (-1:ℝ) 0) (he : M s x = 0)
    (hd : deriv (fun r : ℂ => M r x) s ≠ 0) :
    ∃ (r : ℝ) (f : ℂ → ℂ), 0 < r ∧ RootChart (ball (x:ℂ) r) f := by
  obtain ⟨f,hf,hfx,hz,hu⟩ := local_graph he hd
  have ht : Tendsto f (𝓝 (x:ℂ)) (𝓝 (s:ℂ)) := hfx ▸ hf.continuousAt.tendsto
  have ht' : Tendsto (fun z => conj (f z)) (𝓝 (x:ℂ)) (𝓝 (s:ℂ)) := by
    simpa only [Complex.conj_ofReal,Function.comp_def] using (Complex.continuous_conj.tendsto (s:ℂ)).comp ht
  have hv : ∀ᶠ z : ℂ in 𝓝 (x:ℂ), M (conj (f z)) z = 0 → f z = conj (f z) :=
    (tendsto_id.prodMk_nhds ht').eventually hu
  have hr : ∀ᶠ z : ℂ in 𝓝 (x:ℂ), 1/2 < z.re :=
    (Complex.continuous_re.tendsto (x:ℂ)).eventually (lt_mem_nhds hx)
  have hs' : ∀ᶠ z : ℂ in 𝓝 (x:ℂ), (f z).re ∈ Ioo (-1:ℝ) 0 :=
    ((Complex.continuous_re.tendsto (s:ℂ)).comp ht).eventually (isOpen_Ioo.mem_nhds hs)
  have hb := ((ht.add_const (1/2:ℂ)).norm).eventually (gt_mem_nhds (centered_bound hs))
  obtain ⟨r,hr',h⟩ := Metric.mem_nhds_iff.mp
    (hf.eventually_analyticAt.and (hr.and (hs'.and (hz.and (hb.and hv)))))
  refine ⟨r,f,hr',fun _ hi => (h hi).1,fun _ hi => (h hi).2.1,
    fun _ hi => (h hi).2.2.1,fun _ hi => (h hi).2.2.2.1,fun _ hi => (h hi).2.2.2.2.1,?_⟩
  intro t hi
  apply Complex.conj_eq_iff_im.mp
  exact ((h hi).2.2.2.2.2 (by rw [← conj_M,(h hi).2.2.2.1,map_zero])).symm

end CLRT.Kummer
