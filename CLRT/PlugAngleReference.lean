module

public import CLRT.PlugRawPurifySphere
public import CLRT.SphericalSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Centered angular responses in `sec:plugangle`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace CLRT.Plug
open Real Conditional Oracle Estimated

variable {n N : ℕ} {a b d r : ℝ} {F : ℝ → ℝ → ℝ}

theorem refLaw_mean {N : ℕ} (hN : 2 ≤ N) : (∫ s, s ∂refLaw N) = 1/(N:ℝ) := by
  obtain ⟨n,rfl⟩ : ∃ n, N = n+1 := ⟨N-1,by omega⟩
  have hm : Measurable (fun v : Fin (n+1) → ℝ => (v 0)^2) := by fun_prop
  rw [refLaw,integral_map_of_stronglyMeasurable hm (show Measurable (fun s : ℝ => s) from measurable_id).stronglyMeasurable]
  change sphereMoment (0 : Fin (n+1)) 1 = _
  rw [sphere_even_moment]
  simp only [rising,Finset.prod_range_one,Nat.cast_zero,add_zero]
  ring


def centered (N : ℕ) (r : ℝ) (F : ℝ → ℝ → ℝ) (d s : ℝ) :=
  (∫ t, angularAverage (F d) r t ∂refLaw N) - angularAverage (F d) r s

theorem centered_measurable (N : ℕ) (r : ℝ) (hm : Measurable (Function.uncurry F)) :
    Measurable (Function.uncurry (centered N r F)) := by
  have h (g : ℝ → ℝ) (hg : Measurable g) :
      Measurable (fun p : ℝ × ℝ => F p.1 (g p.2)) :=
    hm.comp (measurable_fst.prodMk (hg.comp measurable_snd))
  have ha : Measurable (fun p : ℝ × ℝ => angularAverage (F p.1) r p.2) :=
    ((h (hPlus r) (by unfold hPlus; fun_prop)).add
      (h (hMinus r) (by unfold hMinus; fun_prop))).div_const 2
  exact (ha.stronglyMeasurable.integral_prod_right'.measurable.comp measurable_fst).sub ha


private theorem arg_mem {s : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) :
    hPlus r s ∈ Icc (0:ℝ) 1 ∧ hMinus r s ∈ Icc (0:ℝ) 1 := by
  have h : hPlus r s ≤ 1 := by
    let u := √((1-r)*s) - √(r*(1-s))
    have he : hPlus r s + u^2 = (r + (1-r))*(s + (1-s)) := by
      unfold hPlus u
      rw [sqrt_mul hr.1,sqrt_mul (sub_nonneg.mpr hr.2),sqrt_mul (sub_nonneg.mpr hr.2),
        sqrt_mul hr.1]
      calc
        _ = ((√r)^2+(√(1-r))^2)*((√s)^2+(√(1-s))^2) := by ring
        _ = _ := by rw [sq_sqrt hr.1,sq_sqrt (sub_nonneg.mpr hr.2),
          sq_sqrt hs.1,sq_sqrt (sub_nonneg.mpr hs.2)]
    linarith only [he,sq_nonneg u]
  refine ⟨⟨sq_nonneg _,h⟩,sq_nonneg _,le_trans ?_ h⟩
  unfold hPlus hMinus
  linarith only [mul_nonneg (sqrt_nonneg (r*s)) (sqrt_nonneg ((1-r)*(1-s)))]

theorem centered_zero (N : ℕ) (hr : r ∈ Icc (0:ℝ) 1)
    (hz : ∀ x ∈ Icc (0:ℝ) 1, F 0 x = F 0 0) : centered N r F 0 0 = 0 := by
  have h {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : angularAverage (F 0) r s = F 0 0 := by
    rw [angularAverage,hz _ (arg_mem hr hs).1,hz _ (arg_mem hr hs).2]
    ring
  have he : (∫ t, angularAverage (F 0) r t ∂refLaw N) = ∫ _t, F 0 0 ∂refLaw N :=
    integral_congr_ae ((refLaw_support N).mono fun _ ht => h ht)
  rw [centered, he,integral_const,probReal_univ,one_smul,h (left_mem_Icc.mpr zero_le_one),
    sub_self]



theorem angle_strict {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} (hi : Integrable f μ) (hp : ∀ᵐ x ∂μ, 0 < f x) : 0 < ∫ x, f x ∂μ := by
  have hn : 0 ≤ᵐ[μ] f := hp.mono fun _ hx => hx.le
  refine lt_of_le_of_ne (integral_nonneg_of_ae hn) fun h => ?_
  obtain ⟨x,hx,he⟩ := (hp.and ((integral_eq_zero_iff_of_nonneg_ae hn hi).mp h.symm)).exists
  exact hx.ne' he

theorem angle_integrate {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} (hi : Integrable f μ)
    (hp : ∀ᵐ x ∂μ, (a = 0 → f x = 0) ∧ (a ≠ 0 → 0 < f x)) :
    (a = 0 → (∫ x, f x ∂μ) = 0) ∧ (a ≠ 0 → 0 < ∫ x, f x ∂μ) := by
  exact ⟨fun h => integral_eq_zero_of_ae (hp.mono fun _ hx => hx.1 h),
    fun h => angle_strict hi (hp.mono fun _ hx => hx.2 h)⟩

theorem angle_small (hN : 2 ≤ N) (hr' : 16*r < 1/(N:ℝ)) : 16*r < 1 := by
  apply hr'.trans_le
  exact div_le_self zero_le_one (by exact_mod_cast show 1 ≤ N by omega)


private theorem centered_int (N : ℕ) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    Integrable f (refLaw N) := by
  have hi : IntegrableOn f (Icc 0 1) (refLaw N) :=
    hf.integrableOn_compact isCompact_Icc
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem (refLaw_support N)] at hi

theorem centered_gain (hN : 2 ≤ N) (hr : 0 < r) (hr' : 16*r < 1/(N:ℝ))
    {c : ℝ} (hc : 0 ≤ c)
    (hf : StrictMonoOn (F d) (Icc 0 1) ∧ ConvexOn ℝ (Icc 0 1) (F d) ∧
      ContinuousOn (F d) (Icc 0 1)) :
    (c = 0 → (∫ s, centered N r F d s * tilt c s ∂refLaw N) = 0) ∧
    (c ≠ 0 → 0 < ∫ s, centered N r F d s * tilt c s ∂refLaw N) := by
  let := refLaw_atomless hN
  have ht : ContinuousOn (tilt c) (Icc 0 1) :=
    (continuous_cosh.comp (continuous_const.mul continuous_sqrt)).continuousOn
  have hi : r ∈ Icc (0:ℝ) 1 := ⟨hr.le,by linarith only [hr,angle_small hN hr']⟩
  have hH : ContinuousOn (angularAverage (F d) r) (Icc 0 1) := by
    have hm : Continuous (hMinus r) := by unfold hMinus; fun_prop
    have hp : Continuous (hPlus r) := by unfold hPlus; fun_prop
    exact ((hf.2.2.comp hp.continuousOn (fun _ h => (arg_mem hi h).1)).add
      (hf.2.2.comp hm.continuousOn (fun _ h => (arg_mem hi h).2))).div_const _
  have hm : 16*r < ∫ s, s ∂refLaw N := by rwa [refLaw_mean hN]
  unfold centered
  simp_rw [sub_mul]
  rw [integral_sub ((centered_int N ht).const_mul _) (centered_int N (f := fun s => angularAverage (F d) r s * tilt c s) (hH.mul ht)),
    integral_const_mul]
  constructor
  · intro h
    simp [h,tilt]
  · intro h
    have hp : 0 < c := hc.lt_of_ne h.symm
    have hs := angular_cosh_gain hf.1 hf.2.1 hf.2.2 (refLaw_support N) hr.le hm
      h one_ne_zero zero_lt_one zero_lt_one
    rw [abs_of_pos hp,mul_one,mul_one,one_pow,div_one] at hs
    exact sub_pos.mpr ((div_lt_iff₀ (angle_strict (centered_int N ht)
      (ae_of_all _ fun _ => cosh_pos _))).mp hs)

end CLRT.Plug

