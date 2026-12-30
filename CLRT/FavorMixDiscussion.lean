module

public import CLRT.FavorMixRates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Interpretation of the unrestricted gains in `thm:rates` (ii). -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
namespace CLRT.Favor
open Real FirstOrder Rates

variable {n : ℕ} {α K : ℝ} {hα : α ∈ Ioo (0:ℝ) 1} {ρ : Test (Columns (n+2))}

private theorem upper_decay {n : ℕ} (hn : n ≤ 1) :
    Tendsto (fun R => R^2 * upperRate n R) atTop (𝓝 0) := by
  have hl : Tendsto (fun R => log R / R) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  rcases n with _|_|n
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
      have hp := zero_lt_one.trans_le hR
      rw [upperRate]
      positivity
    filter_upwards [eventually_ge_atTop (1:ℝ),
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))] with R hR hr
    have hp := zero_lt_one.trans_le hR
    rw [upperRate]
    field_simp
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one.trans hr,by nlinarith⟩
  · refine (hl.comp Real.tendsto_log_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
    have hp := zero_lt_one.trans_le hR
    simp only [Function.comp_apply,upperRate]
    field_simp
  · omega


/-- Discussion of `thm:rates`. Even the best unrestricted gain is
little-o of the oracle order in dimensions two and three. -/
theorem low_decay (C : Coordinates) (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (hn : n ≤ 1) :
    Tendsto (fun R => R^2 * G C n hα R) atTop (𝓝 0) := by
  obtain ⟨M,_,hM⟩ := upper_rate n hα
  have h := (upper_decay hn).const_mul M
  rw [mul_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · refine Eventually.of_forall fun R => mul_nonneg (sq_nonneg _) ?_
    have hp := le_G (feasible_self C n hα)
      (by simp : (0:ℝ)^2+R^2=R^2) (Outer.axis_unit n)
    simpa only [gain,sub_self] using hp
  filter_upwards [hM] with R hr
  rw [mul_left_comm M]
  exact mul_le_mul_of_nonneg_left (hr C) (sq_nonneg _)


theorem DirectionalWitness.decay_iff (h : DirectionalWitness n hα ρ) (C : Coordinates) :
    Tendsto (fun R => R^2 * G C n hα R) atTop (𝓝 0) ↔ n ≤ 1 := by
  refine ⟨fun ht => ?_,low_decay C n hα⟩
  obtain ⟨_,_,he⟩ := h.bounds
  obtain ⟨c,hc,hr⟩ := he 1 one_ne_zero
  by_contra hn
  obtain ⟨R,hR,hg,hs⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (hr.and (ht.eventually (gt_mem_nhds hc)))).exists
  have hl := (hg C).1.trans (hg C).2.1
  have he' : lowerRate n R = 1/R^2 := by
    rcases n with _|_|n
    · omega
    · omega
    · rfl
  rw [he',← mul_div_assoc,mul_one,div_le_iff₀' (by positivity)] at hl
  exact (not_lt_of_ge hl) hs


/-- Reduced-form signal length along the local coefficient path in the
discussion of `thm:rates`. -/
def localRadius (C : Coordinates) (h r : ℝ) :=
  √((C.r₁*h)^2 + (C.r₂*r+C.r₃*h)^2)

theorem radius_limit (C : Coordinates) (h : ℝ) :
    Tendsto (localRadius C h) atTop atTop := by
  have hl := tendsto_atTop_add_const_right atTop (-|C.r₃*h|)
    (tendsto_id.const_mul_atTop (abs_pos.mpr C.hr₂))
  refine tendsto_atTop_mono' atTop ?_ hl
  filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
  have he := abs_sub_abs_le_abs_sub (C.r₂*r) (-(C.r₃*h))
  rw [abs_mul,abs_of_nonneg hr,abs_neg,sub_neg_eq_add,sub_eq_add_neg] at he
  refine he.trans ?_
  unfold localRadius
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))


/-- The preferred-direction lower bound holds in structural parameters
for every fixed nonzero local shift in the discussion of `thm:rates`. -/
theorem DirectionalWitness.local_path (h : DirectionalWitness n hα ρ) (C : Coordinates)
    {s : ℝ} (hs : s ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ r : ℝ in atTop,
      let μ := structuralLaw C (n+2) (C.β₀+s/r,r • axis n)
      let g := gain μ ρ (clrtLevel n hα).1
      let R := localRadius C s r
      c * axisRate n R / R^2 ≤ g ∧ g ≤ G C n hα R := by
  obtain ⟨c,hc,hg⟩ := h.shell (mul_ne_zero C.hr₁ hs)
  refine ⟨c,hc,?_⟩
  filter_upwards [(radius_limit C s).eventually hg,eventually_gt_atTop (0:ℝ)] with r hr hp
  have he : (C.r₁*s)^2+(C.r₂*r+C.r₃*s)^2 = (localRadius C s r)^2 := by
    unfold localRadius
    exact (Real.sq_sqrt (by positivity)).symm
  have hμ : structuralLaw C (n+2) (C.β₀+s/r,r • axis n) =
      columnsLaw ((C.r₁*s) • axis n) ((C.r₂*r+C.r₃*s) • axis n) := by
    simp only [structuralLaw,add_sub_cancel_left,smul_smul]
    rw [show C.r₁*(s/r)*r = C.r₁*s by field_simp,
      show (C.r₂+C.r₃*(s/r))*r = C.r₂*r+C.r₃*s by field_simp]
  rw [hμ]
  exact hr _ he C

end CLRT.Favor
