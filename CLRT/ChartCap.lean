module

public import CLRT.ChartMetric
public import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integrating over the real rotation chart for `eq:complex`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Metric
namespace CLRT.Chart
open DirectionUpper Rates Upper FirstOrder
variable {k n : ℕ}

open WithLp
variable {H : Vec (n+1) ≃ₗᵢ[ℝ] Vec (n+1)} {B D : ℝ}

private def vec (u : Fin k → ℝ) := (toLp 2 u : Vec k)

private theorem vec_unit {u : Fin k → ℝ} (hu : colSq u = 1) :
    vec u ∈ closedBall (0:Vec k) 1 := by
  have he : ‖vec u‖^2 = 1 := (norm_sq_col u).trans hu
  rw [mem_closedBall,dist_zero_right]
  exact le_of_sq_le_sq (by linarith) zero_le_one

private theorem cap_distance {u v : Fin k → ℝ} (hu : colSq u = 1) (hv : colSq v = 1)
    (hd : 0 < D) (hm : u ∈ cap v (1/D^2)) : dist (vec u) (vec v) ≤ 2/D := by
  have he : gap v u ≤ 1/D^2 := hm
  apply le_of_sq_le_sq _ (by positivity)
  rw [dist_eq_norm_sub,vec,vec,← toLp_sub, norm_sq_col,chord_sq hv hu,div_pow]
  rw [show (2:ℝ)^2 / D^2 = 4 * (1 / D^2) by ring]
  linarith [show 0 ≤ 1/D^2 by positivity]

private theorem cap_shrink {f : (Fin k → ℝ) → ℝ} (hf : Continuous f)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ D : ℝ in atTop, ∀ u v, colSq u = 1 → colSq v = 1 →
      u ∈ cap v (1/D^2) → f v - ε ≤ f u := by
  have hg := hf.comp (PiLp.continuous_ofLp 2 _)
  have hc := (isCompact_closedBall (0:Vec k) 1).uniformContinuousOn_of_continuous hg.continuousOn
  obtain ⟨δ,hδ,hh⟩ := Metric.uniformContinuousOn_iff_le.mp hc ε hε
  filter_upwards [eventually_ge_atTop (2/δ),eventually_gt_atTop (0:ℝ)]
    with D hD hD' u v hu hv hm
  have hd : 2/D ≤ δ := (div_le_iff₀ hD').mpr
    (by linarith [(div_le_iff₀ hδ).mp hD])
  have he : dist (f u) (f v) ≤ ε :=
    hh _ (vec_unit hu) _ (vec_unit hv) ((cap_distance hu hv hD' hm).trans hd)
  rw [Real.dist_eq] at he
  linarith [(abs_le.mp he).1]


private theorem preimage_diameter (hB : 0 < B) (hd : 0 < D)
    {x y : Vec n} (hx : x ∈ closedBall 0 (B/2)) (hy : y ∈ closedBall 0 (B/2))
    {u : Fin (n+1) → ℝ} (hu : colSq u = 1)
    (hx' : u ∈ cap (mapped H B x) (1/D^2)) (hy' : u ∈ cap (mapped H B y) (1/D^2)) :
    dist x y < 5 * 2^n * B / D := by
  let a := mapped H B x
  let b := mapped H B y
  have hd₁ := cap_distance hu (mapped_unit H B x) hd hx'
  have hd₂ := cap_distance hu (mapped_unit H B y) hd hy'
  have hs : dist (vec a) (vec b) ≤ 4/D := by
    rw [dist_comm] at hd₁
    refine (dist_triangle _ (vec u) _).trans ?_
    exact (add_le_add hd₁ hd₂).trans_eq (by ring)
  have he := pow_le_pow_left₀ dist_nonneg hs 2
  rw [dist_eq_norm_sub, vec,vec,← toLp_sub,norm_sq_col] at he
  have hg : dist x y ≤ 4 * 2^n * B / D := by
    apply le_of_sq_le_sq _ (by positivity)
    refine (mapped_bounds H hB hx hy).1.trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left he (sq_nonneg B)) (by positivity : 0 ≤ (4:ℝ)^n)).trans_eq ?_)
    rw [show (4:ℝ)^n = (2^n)^2 by rw [← pow_mul,mul_comm n,pow_mul]; norm_num]
    ring
  exact hg.trans_lt (by gcongr; norm_num)

private def capFn (H : Vec (n+1) ≃ₗᵢ[ℝ] Vec (n+1)) (B D : ℝ) (f : (Fin (n+1) → ℝ) → ℝ)
    (x : Vec n) (u : Fin (n+1) → ℝ) :=
  (cap (mapped H B x) (1/D^2)).indicator f u


private theorem capFn_int (H : Vec (n+1) ≃ₗᵢ[ℝ] Vec (n+1)) (B D : ℝ)
    {f : (Fin (n+1) → ℝ) → ℝ} (hi : Integrable f (directions (n+1))) :
    Integrable (Function.uncurry (capFn H B D f))
      ((volume.restrict (closedBall (0:Vec n) (B/2))).prod (directions (n+1))) := by
  let T := {p : Vec n × (Fin (n+1) → ℝ) | gap (mapped H B p.1) p.2 ≤ 1/D^2}
  have hm : MeasurableSet T := by
    apply measurableSet_le _ measurable_const
    have hc := (mapped_cont H B).measurable
    unfold gap colDot
    fun_prop
  let : IsFiniteMeasure (volume.restrict (closedBall (0:Vec n) (B/2))) :=
    isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  have h := hi.comp_snd (volume.restrict (closedBall (0:Vec n) (B/2)))
  exact (h.indicator hm).congr (ae_of_all _ fun p => by
    by_cases hp : p ∈ T
    · rw [indicator_of_mem hp]
      exact (indicator_of_mem (show p.2 ∈ cap (mapped H B p.1) (1/D^2) from hp) f).symm
    · rw [indicator_of_notMem hp]
      exact (indicator_of_notMem (show p.2 ∉ cap (mapped H B p.1) (1/D^2) from hp) f).symm)

private theorem capFn_lower {f : (Fin (n+1) → ℝ) → ℝ}
    (hi : Integrable f (directions (n+1))) (hf : ∀ u, colSq u = 1 → 0 ≤ f u)
    {ε c : ℝ} (hd : 0 < D) (hc : 0 < c)
    (ht : ∀ v : Fin (n+1) → ℝ, colSq v = 1 →
      c ≤ D^n * (directions (n+1)).real (cap v (1/D^2)))
    (he : ∀ u v, colSq u = 1 → colSq v = 1 → u ∈ cap v (1/D^2) → f v - ε ≤ f u)
    (H : Vec (n+1) ≃ₗᵢ[ℝ] Vec (n+1)) (B : ℝ) (x : Vec n) :
    c * (f (mapped H B x) - ε) ≤ D^n * ∫ u, capFn H B D f x u ∂directions (n+1) := by
  let v := mapped H B x
  have hv := mapped_unit H B x
  unfold capFn
  rw [integral_indicator (cap_meas _ _)]
  rcases le_total 0 (f v-ε) with hm|hm
  · refine (mul_le_mul_of_nonneg_right (ht v hv) hm).trans ?_
    rw [mul_assoc,← smul_eq_mul ((directions (n+1)).real _),← setIntegral_const]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply integral_mono_ae (integrableOn_const (measure_lt_top _ _).ne) hi.integrableOn
    filter_upwards [ae_restrict_of_ae (directions_unit (0 : Fin (n+1))),
      ae_restrict_mem (cap_meas v _)] with u hu hu'
    exact he _ _ hu hv hu'
  · exact (mul_nonpos_of_nonneg_of_nonpos hc.le hm).trans
      (mul_nonneg (by positivity) (integral_nonneg_of_ae (ae_restrict_of_ae
        ((directions_unit (0 : Fin (n+1))).mono fun u hu => hf u hu))))


private def area (n : ℕ) := (5*2^n:ℝ)^n * volume.real (ball (0:Vec n) 1)

private theorem area_formula (hn : 0 < n) (hB : 0 < B) (hd : 0 < D) (x : Vec n) :
    volume.real (ball x (5 * 2^n * B / D)) = area n * B^n / D^n := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hr : 0 ≤ (5:ℝ) * 2^n * B / D := by positivity
  unfold area
  rw [measureReal_def,Measure.addHaar_ball volume x hr,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr _),measureReal_def]
  simp only [Vec,finrank_euclideanSpace, Fintype.card_fin,div_pow,mul_pow _ B]
  ring

private theorem capFn_upper (hn : 0 < n) (hB : 0 < B) (hd : 0 < D)
    (H : Vec (n+1) ≃ₗᵢ[ℝ] Vec (n+1)) (f : (Fin (n+1) → ℝ) → ℝ)
    (u : Fin (n+1) → ℝ) (hu : colSq u = 1) (hf : 0 ≤ f u) :
    (∫ x in closedBall 0 (B/2), capFn H B D f x u) ≤ (area n * B^n / D^n) * f u := by
  let T := {x ∈ closedBall 0 (B/2) | u ∈ cap (mapped H B x) (1/D^2)}
  have hm : MeasurableSet T := by
    refine measurableSet_closedBall.inter (measurableSet_le ?_ measurable_const)
    have hc := (mapped_cont H B).measurable
    unfold gap colDot
    fun_prop
  have he : (closedBall (0:Vec n) (B/2)).indicator (fun x => capFn H B D f x u) =
      T.indicator (fun _ => f u) := by
    ext x
    by_cases hx : x ∈ closedBall (0:Vec n) (B/2)
    · rw [indicator_of_mem hx]
      by_cases ht : x ∈ T
      · rw [indicator_of_mem ht,capFn,indicator_of_mem ht.2]
      · have hx' : u ∉ cap (mapped H B x) (1/D^2) := fun hh => ht ⟨hx,hh⟩
        rw [indicator_of_notMem ht,capFn,indicator_of_notMem hx']
    · rw [indicator_of_notMem hx, indicator_of_notMem (show x ∉ T from fun h => hx h.1)]
  rw [← integral_indicator measurableSet_closedBall,he,integral_indicator hm,setIntegral_const,
    smul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hf
  rcases T.eq_empty_or_nonempty with ht|⟨x,hx⟩
  · rw [ht,measureReal_empty]
    unfold area
    positivity
  · rw [← area_formula hn hB hd x]
    exact measureReal_mono (fun y hy => preimage_diameter hB hd hy.1 hx.1 hu hy.2 hx.2)
      measure_ball_lt_top.ne

private theorem capFn_compare (hn : 0 < n) (hB : 0 < B)
    (H : Vec (n+1) ≃ₗᵢ[ℝ] Vec (n+1)) {f : (Fin (n+1) → ℝ) → ℝ}
    (hg : Continuous f) (hi : Integrable f (directions (n+1)))
    (hf : ∀ u, colSq u = 1 → 0 ≤ f u) {ε c : ℝ} (hd : 0 < D) (hc : 0 < c)
    (ht : ∀ v : Fin (n+1) → ℝ, colSq v = 1 →
      c ≤ D^n * (directions (n+1)).real (cap v (1/D^2)))
    (he : ∀ u v, colSq u = 1 → colSq v = 1 → u ∈ cap v (1/D^2) → f v - ε ≤ f u) :
    c * (∫ x in closedBall 0 (B/2), f (mapped H B x) - ε) ≤
      area n * B^n * ∫ u, f u ∂directions (n+1) := by
  have hp := capFn_int H B D hi
  have ht' := ((hg.comp (mapped_cont H B)).sub continuous_const).continuousOn.integrableOn_compact
    (μ:=volume) (isCompact_closedBall 0 (B/2)) (f:=fun x => f (mapped H B x)-ε)
  rw [← integral_const_mul]
  refine (integral_mono (ht'.const_mul c) (hp.integral_prod_left.const_mul (D^n))
    (capFn_lower hi hf hd hc ht he H B)).trans ?_
  simp only [integral_const_mul,Function.uncurry]
  rw [integral_integral_swap hp]
  refine (mul_le_mul_of_nonneg_left (integral_mono_ae hp.integral_prod_right
    (hi.const_mul (area n*B^n/D^n)) ((directions_unit (0:Fin (n+1))).mono fun u hu =>
      capFn_upper hn hB hd H _ _ hu (hf u hu))) (by positivity : 0 ≤ D^n)).trans_eq ?_
  rw [integral_const_mul,← mul_assoc,mul_div_cancel₀ _ (pow_ne_zero _ hd.ne')]

/-- `sec:fisher`. The pushforward of chart volume on a physical ball of radius B/2
is bounded by a constant times B to the power n times the spherical probability.
Compare shrinking caps on both sides and use their preimage diameters. -/
theorem chart_integral (n : ℕ) (hn : 0 < n) :
    ∃ K : ℝ, 0 < K ∧ ∀ B : ℝ, 0 < B → ∀ H : Vec (n+1) ≃ₗᵢ[ℝ] Vec (n+1),
      ∀ f : (Fin (n+1) → ℝ) → ℝ, Continuous f → Integrable f (directions (n+1)) →
      (∀ u, colSq u = 1 → 0 ≤ f u) →
      (∫ x in closedBall 0 (B/2), f (mapped H B x)) ≤
        K * B^n * ∫ u, f u ∂directions (n+1) := by
  obtain ⟨c,hc,ht⟩ := cap_lower n zero_lt_one
  have ha : 0 ≤ area n := by unfold area; positivity
  refine ⟨area n/c+1,by positivity,?_⟩
  intro B hB H f hg hi hf
  have hi' : IntegrableOn (fun x => f (mapped H B x)) (closedBall 0 (B/2)) :=
    (hg.comp (mapped_cont H B)).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hb := integral_nonneg_of_ae (f:=f) (μ:=directions (n+1))
    ((directions_unit (0:Fin (n+1))).mono fun u hu => hf u hu)
  have h₀ : c * (∫ x in closedBall 0 (B/2), f (mapped H B x)) ≤
      area n*B^n*∫ u, f u ∂directions (n+1) := by
    have hs : Tendsto (fun ε => c * ((∫ x in closedBall 0 (B/2), f (mapped H B x)) -
        volume.real (closedBall (0:Vec n) (B/2))*ε)) (𝓝[>] (0:ℝ))
        (𝓝 (c * ∫ x in closedBall 0 (B/2), f (mapped H B x))) := by
      simpa using (tendsto_const_nhds (x:=c)).mul
        ((tendsto_const_nhds (x:=∫ x in closedBall 0 (B/2), f (mapped H B x))).sub
          (tendsto_id.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)) (a:=(0:ℝ))) |>.const_mul
            (volume.real (closedBall (0:Vec n) (B/2)))))
    apply le_of_tendsto hs
    filter_upwards [self_mem_nhdsWithin] with ε hε
    obtain ⟨D,hd,hD,he⟩ := ((eventually_gt_atTop (0:ℝ)).and (ht.and (cap_shrink hg hε))).exists
    have h := capFn_compare hn hB H hg hi hf hd hc hD he
    rw [integral_sub hi' (integrableOn_const measure_closedBall_lt_top.ne),setIntegral_const,
      smul_eq_mul] at h
    exact h
  refine le_trans (b:=area n/c * B^n * ∫ u, f u ∂directions (n+1)) ?_
    (by gcongr; linarith)
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀' hc]
  exact h₀

end CLRT.Chart
