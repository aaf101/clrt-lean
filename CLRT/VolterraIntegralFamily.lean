module

public import CLRT.VolterraIntegralFamilyStep
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-!
# The first Volterra row with holomorphic parameter dependence

Choose the exponential weight once for all parameters. The same
geometric bound then controls convergence across the full open set.
The limit preserves holomorphy and is real for real input data.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
namespace CLRT.Volterra

variable {U : Set ℂ} {ω : ℂ → ℂ} {H : ℂ → ℝ → ℝ → ℂ} {d a B W q L N κ : ℝ}

private structure FixedFamily (U : Set ℂ) (ω : ℂ → ℂ) (H : ℂ → ℝ → ℝ → ℂ)
    (d L N : ℝ) (g : ℂ → ℝ → ℂ) : Prop where
  cont : ∀ z ∈ U, Continuous (g z)
  eq : ∀ z ∈ U, ∀ x ∈ Icc 0 d, step (ω z) (H z) L (g z) x = g z x
  bound : ∀ z ∈ U, ∀ x ∈ Icc 0 d, ‖g z x‖ ≤ N

private theorem construct_family (h : ScalarControl U ω H d a B W q)
    (hL : 0 < L) (hk : q + B*(2/L) ≤ κ) (hk' : κ < 1) :
    ∃ g, FixedFamily U ω H d L ((B/a)/(1-κ)) g := by
  have hex (z : ℂ) : ∃ g : ℝ → ℂ, z ∈ U → Continuous g ∧
      (∀ x ∈ Icc 0 d, step (ω z) (H z) L g x = g x) ∧
      ∀ x ∈ Icc 0 d, ‖g x‖ ≤ (B/a)/(1-κ) := by
    by_cases hz : z ∈ U
    · have hp := h.ha.trans_le (h.lower z hz)
      obtain ⟨g,hg,he,hn⟩ := fixed_point h.hd hp hL (h.cont z hz) h.hB (h.bound z hz)
        ((add_le_add (h.ratio z hz) le_rfl).trans hk) hk'
      refine ⟨g,fun _ => ⟨hg,he,fun x hx => (hn x hx).trans ?_⟩⟩
      exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_left h.hB h.ha (h.lower z hz))
        (sub_nonneg.mpr hk'.le)
    · exact ⟨0,fun hz' => (hz hz').elim⟩
  choose g hg using hex
  exact ⟨g,fun z hz => (hg z hz).1,fun z hz => (hg z hz).2.1,
    fun z hz => (hg z hz).2.2⟩

private def approx (ω : ℂ → ℂ) (H : ℂ → ℝ → ℝ → ℂ)
    (L : ℝ) (j : ℕ) (z : ℂ) : ℝ → ℂ := (step (ω z) (H z) L)^[j] 0

private theorem approx_succ (j : ℕ) (z : ℂ) :
    approx ω H L (j+1) z = step (ω z) (H z) L (approx ω H L j z) :=
  Function.iterate_succ_apply' _ _ _

private theorem approx_real {z : ℂ} (hs : (ω z).im = 0)
    (hH : ∀ x ∈ Icc 0 d, ∀ t ∈ Ioc (0:ℝ) 1, (H z x t).im = 0)
    (j : ℕ) (x : ℝ) (hx : x ∈ Icc 0 d) :
    (approx ω H L j z x).im = 0 := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    rw [approx_succ]
    exact step_real L hs hH ih x hx

variable {g : ℂ → ℝ → ℂ}

private theorem approx_control (h : ScalarControl U ω H d a B W q)
    (hL : 0 < L) (hk : q + B*(2/L) ≤ κ) (hN : 0 ≤ N) (hg : FixedFamily U ω H d L N g)
    (j : ℕ) (z : ℂ) (hz : z ∈ U) :
    ContinuousOn (approx ω H L j z) (Icc 0 d) ∧
    ∀ x ∈ Icc 0 d, ‖approx ω H L j z x - g z x‖ ≤ κ^j*N :=
  iterate_bound (h.ha.trans_le (h.lower z hz)) hL (h.cont z hz) h.hB (h.bound z hz)
    ((add_le_add (h.ratio z hz) le_rfl).trans hk) hN
    (hg.cont z hz).continuousOn (hg.eq z hz) (hg.bound z hz) j

private theorem approx_analytic (h : ScalarControl U ω H d a B W q)
    (hL : 0 < L) (hk : q + B*(2/L) ≤ κ) (hk' : κ ∈ Ico (0:ℝ) 1)
    (hN : 0 ≤ N) (hg : FixedFamily U ω H d L N g)
    (j : ℕ) (x : ℝ) (hx : x ∈ Icc 0 d) :
    AnalyticOnNhd ℂ (fun z => approx ω H L j z x) U := by
  induction j generalizing x with
  | zero => exact fun _ _ => analyticAt_const
  | succ j ih =>
    have hc := approx_control h hL hk hN hg j
    simp only [approx_succ]
    refine step_analytic h hL (N := N + N) (fun z hz => (hc z hz).1) ih ?_ x hx
    intro z hz y hy
    refine (norm_le_norm_sub_add _ _).trans (add_le_add ?_ (hg.bound z hz y hy))
    exact ((hc z hz).2 y hy).trans (mul_le_of_le_one_left hN (pow_le_one₀ hk'.1 hk'.2.le))

private theorem approx_uniform (h : ScalarControl U ω H d a B W q)
    (hL : 0 < L) (hk : q + B*(2/L) ≤ κ) (hk' : κ ∈ Ico (0:ℝ) 1)
    (hN : 0 ≤ N) (hg : FixedFamily U ω H d L N g)
    (x : ℝ) (hx : x ∈ Icc 0 d) :
    TendstoUniformlyOn (fun j z => approx ω H L j z x) (fun z => g z x) atTop U := by
  have ht : Tendsto (fun j : ℕ => κ^j*N) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hk'.1 hk'.2).mul_const N
  refine Metric.tendstoUniformlyOn_iff.mpr (fun ε hε => ?_)
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with j hj
  intro z hz
  rw [dist_comm,dist_eq_norm]
  exact ((approx_control h hL hk hN hg j z hz).2 x hx).trans_lt hj

private theorem family_analytic (h : ScalarControl U ω H d a B W q)
    (hL : 0 < L) (hk : q + B*(2/L) ≤ κ) (hk' : κ ∈ Ico (0:ℝ) 1)
    (hN : 0 ≤ N) (hg : FixedFamily U ω H d L N g)
    (x : ℝ) (hx : x ∈ Icc 0 d) :
    AnalyticOnNhd ℂ (fun z => recover L (g z) x) U := by
  have hu := (approx_uniform h hL hk hk' hN hg x hx).tendstoLocallyUniformlyOn
  have ha := fun j => (approx_analytic h hL hk hk' hN hg j x hx).differentiableOn
  have hd := (hu.differentiableOn (Eventually.of_forall ha) h.isOpen).analyticOnNhd h.isOpen
  exact fun z hz => analyticAt_const.add (analyticAt_const.mul (hd z hz))

private theorem family_real (h : ScalarControl U ω H d a B W q)
    (hL : 0 < L) (hk : q + B*(2/L) ≤ κ) (hk' : κ ∈ Ico (0:ℝ) 1)
    (hN : 0 ≤ N) (hg : FixedFamily U ω H d L N g)
    (z : ℂ) (hz : z ∈ U) (hs : (ω z).im = 0)
    (hH : ∀ x ∈ Icc 0 d, ∀ t ∈ Ioc (0:ℝ) 1, (H z x t).im = 0)
    (x : ℝ) (hx : x ∈ Icc 0 d) :
    (recover L (g z) x).im = 0 := by
  have hu := (approx_uniform h hL hk hk' hN hg x hx).tendsto_at hz
  have him : (g z x).im = 0 := by
    apply tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp hu)
    simp only [Function.comp_def,approx_real hs hH _ x hx]
    exact tendsto_const_nhds
  simp only [recover,Complex.add_im,Complex.one_im,Complex.mul_im,Complex.ofReal_im,
    him,mul_zero,zero_mul,zero_add]

/-- `lem:flat`, first row of `eq:volterra`. A single bounded family
of normalized solutions on the full interval is holomorphic in the
parameter and real whenever both the exponent and kernel are real. -/
theorem scalar_family (h : ScalarControl U ω H d a B W q) :
    ∃ (w : ℂ → ℝ → ℂ) (C : ℝ), 0 < C ∧
      (∀ z ∈ U, Continuous (w z)) ∧ (∀ z ∈ U, w z 0 = 1) ∧
      (∀ z ∈ U, ∀ x ∈ Icc 0 d, ‖w z x‖ ≤ C) ∧
      (∀ x ∈ Icc 0 d, AnalyticOnNhd ℂ (fun z => w z x) U) ∧
      (∀ z ∈ U, (ω z).im = 0 →
        (∀ x ∈ Icc 0 d, ∀ t ∈ Ioc (0:ℝ) 1, (H z x t).im = 0) →
        ∀ x ∈ Icc 0 d, (w z x).im = 0) ∧
      (∀ z ∈ U, ∀ x ∈ Icc 0 d, w z x = ∫ t in (0:ℝ)..1,
        (t:ℂ)^(ω z-1) * normalized (ω z) (H z) x t * w z (t*x)) := by
  obtain ⟨L,hL,hk⟩ := choose_weight h.hq.2 B
  let κ := q + B*(2/L)
  have hk' : κ ∈ Ico (0:ℝ) 1 := ⟨add_nonneg h.hq.1 (mul_nonneg h.hB (by positivity)),hk⟩
  let N := (B/a)/(1-κ)
  have hN : 0 ≤ N := div_nonneg (div_nonneg h.hB h.ha.le) (sub_nonneg.mpr hk'.2.le)
  obtain ⟨g,hg⟩ := construct_family h hL le_rfl hk
  have hd := h.hd
  refine ⟨fun z => recover L (g z),1 + d * Real.exp (L*d) * N,by positivity,?_,
    fun _ _ => by simp [recover],fun z hz => recover_bound hL (hg.bound z hz),
    family_analytic h hL le_rfl hk' hN hg,family_real h hL le_rfl hk' hN hg,?_⟩
  · intro z hz
    have hc := hg.cont z hz
    unfold recover
    fun_prop
  · exact fun z hz => recover_equation (h.ha.trans_le (h.lower z hz))
      (h.cont z hz) (hg.cont z hz).continuousOn (hg.eq z hz)

end CLRT.Volterra
