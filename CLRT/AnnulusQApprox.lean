module

public import CLRT.AnnulusQSeries
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Smooth approximants to scalar series in Appendix F, `sec:rapid`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace CLRT.Annulus
open Finset (range)
open scoped ContDiff
variable {J : ℕ}

open Asymptotics

variable {f g : ℝ → ℝ} {a b : ℝ}

private def inverseScale (q : ℝ) := 1/q

private theorem inverseScale_limit : Tendsto inverseScale atTop (𝓝 0) :=
  tendsto_id.const_div_atTop 1

private def residual (J : ℕ) (q : ℝ) := inverseScale q ^ (J+1)

private theorem residual_limit (J : ℕ) : Tendsto (residual J) atTop (𝓝 0) := by
  unfold residual
  simpa using inverseScale_limit.pow (J+1)

private def Approx (J : ℕ) (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ P : ℝ → ℝ, AnalyticAt ℝ P 0 ∧ P 0 = a ∧
    (fun q => f q - P (inverseScale q)) =O[atTop] residual J

private theorem Approx.limit (h : Approx J f a) : Tendsto f atTop (𝓝 a) := by
  obtain ⟨P,hP,rfl,he⟩ := h
  have ht := (he.trans_tendsto (residual_limit J)).add
    (hP.continuousAt.tendsto.comp inverseScale_limit)
  simpa [Function.comp_def] using ht

private theorem Approx.add (h : Approx J f a) (k : Approx J g b) :
    Approx J (fun q => f q + g q) (a+b) := by
  obtain ⟨P,hP,rfl,he⟩ := h
  obtain ⟨Q,hQ,rfl,hf⟩ := k
  refine ⟨_,hP.fun_add hQ,rfl,(he.add hf).congr' ?_ .rfl⟩
  exact Eventually.of_forall fun q => by ring

private theorem Approx.mul (h : Approx J f a) (k : Approx J g b) :
    Approx J (fun q => f q * g q) (a*b) := by
  have ht := k.limit
  obtain ⟨P,hP,rfl,he⟩ := h
  obtain ⟨Q,hQ,rfl,hf⟩ := k
  have hp := hP.continuousAt.tendsto.comp inverseScale_limit
  have h₁ := he.mul (ht.isBigO_one ℝ)
  have h₂ := (hp.isBigO_one ℝ).mul hf
  simp only [mul_one,one_mul,Function.comp_def] at h₁ h₂
  refine ⟨_,hP.fun_mul hQ,rfl,(h₁.add h₂).congr' ?_ .rfl⟩
  exact Eventually.of_forall fun q => by ring


private theorem Approx.inv (h : Approx J f a) (ha : a ≠ 0) :
    Approx J (fun q => (f q)⁻¹) a⁻¹ := by
  have ht := h.limit
  obtain ⟨P,hP,rfl,he⟩ := h
  have hp := hP.continuousAt.tendsto.comp inverseScale_limit
  have h₁ := he.mul (((ht.inv₀ ha).neg.mul (hp.inv₀ ha)).isBigO_one ℝ)
  simp only [mul_one,Function.comp_def] at h₁
  refine ⟨_,hP.fun_inv ha,rfl,h₁.congr' ?_ .rfl⟩
  filter_upwards [ht.eventually_ne ha,hp.eventually_ne ha] with q hq hq'
  simp only [Function.comp_apply] at hq'
  field_simp
  ring

private theorem Approx.of_series (h : ScalarSeries J f a) : Approx J f a := by
  obtain ⟨b,hb,C,_,hc⟩ := h
  let P (x : ℝ) := ∑ i ∈ range (J+1), x^i*b i
  have hP (n : ℕ) : AnalyticAt ℝ (fun x : ℝ => ∑ i ∈ range n, x^i*b i) 0 := by
    induction n with
    | zero => simp; exact analyticAt_const
    | succ n ih =>
      simp only [Finset.sum_range_succ]
      exact ih.fun_add ((analyticAt_id.fun_pow n).fun_mul analyticAt_const)
  refine ⟨P,hP _,?_,IsBigO.of_bound C ?_⟩
  · simp [P,Finset.sum_range_succ',hb]
  filter_upwards [hc,eventually_gt_atTop (0:ℝ)] with q hq hq'
  rw [Real.norm_eq_abs,Real.norm_eq_abs,residual,inverseScale,abs_of_nonneg (show 0 ≤ (1/q)^(J+1) by positivity)]
  exact hq


private theorem analytic_series (P : ℝ → ℝ) (hP : AnalyticAt ℝ P 0) (J : ℕ) :
    ScalarSeries J (fun q => P (inverseScale q)) (P 0) := by
  have hd (i : ℕ) : AnalyticAt ℝ (iteratedDeriv i P) 0 := by
    induction i with
    | zero => simpa using hP
    | succ i ih => rw [iteratedDeriv_succ]; exact ih.deriv
  let M := |iteratedDeriv (J+1) P 0|+1
  have hm : 0 < M := by unfold M; positivity
  have hb : ∀ᶠ x : ℝ in 𝓝 0, |iteratedDeriv (J+1) P x| < M :=
    (hd _).continuousAt.abs.eventually (gt_mem_nhds (by unfold M; linarith))
  obtain ⟨d,h₁,h₂⟩ := Metric.eventually_nhds_iff.mp (hP.eventually_analyticAt.and hb)
  refine ⟨fun i => iteratedDeriv i P 0 / (i.factorial:ℝ),by simp,
    M/(J+1).factorial,by positivity,?_⟩
  filter_upwards [inverseScale_limit.eventually (gt_mem_nhds h₁),
    eventually_gt_atTop (0:ℝ)] with q hq hq'
  have hx {x : ℝ} (h : x ∈ Icc 0 (inverseScale q)) :
      AnalyticAt ℝ P x ∧ |iteratedDeriv (J+1) P x| < M :=
    h₂ (by rw [Real.dist_eq,sub_zero,abs_of_nonneg h.1]; exact h.2.trans_lt hq)
  exact Expansion.taylor_bound J (show 0 ≤ inverseScale q by unfold inverseScale; positivity)
    (fun _ ht => (hx ht).1.contDiffAt) (fun _ ht => (hx ht).2.le)

private theorem Approx.series (h : Approx J f a) : ScalarSeries J f a := by
  obtain ⟨P,hP,rfl,he⟩ := h
  obtain ⟨b,hb,C,hC,hc⟩ := analytic_series P hP J
  obtain ⟨K,hK,hk⟩ := he.exists_pos
  refine ⟨b,hb,K+C,by positivity,?_⟩
  filter_upwards [hc,hk.bound,eventually_gt_atTop (0:ℝ)] with q hq hq' hp
  rw [Real.norm_eq_abs,Real.norm_eq_abs,residual,inverseScale,
    abs_of_nonneg (show 0 ≤ (1/q)^(J+1) by positivity)] at hq'
  rw [add_mul]
  exact (abs_sub_le _ (P (inverseScale q)) _).trans (add_le_add hq' hq)


theorem ScalarSeries.const (J : ℕ) (a : ℝ) : ScalarSeries J (fun _ => a) a :=
  analytic_series (fun _ => a) analyticAt_const J

theorem ScalarSeries.inverse_scale (J : ℕ) : ScalarSeries J (fun q => 1/q) 0 :=
  analytic_series id analyticAt_id J

theorem ScalarSeries.add (h : ScalarSeries J f a) (k : ScalarSeries J g b) :
    ScalarSeries J (fun q => f q + g q) (a+b) :=
  ((Approx.of_series h).add (Approx.of_series k)).series

theorem ScalarSeries.mul (h : ScalarSeries J f a) (k : ScalarSeries J g b) :
    ScalarSeries J (fun q => f q * g q) (a*b) :=
  ((Approx.of_series h).mul (Approx.of_series k)).series

theorem ScalarSeries.inv (h : ScalarSeries J f a) (ha : a ≠ 0) :
    ScalarSeries J (fun q => (f q)⁻¹) a⁻¹ :=
  ((Approx.of_series h).inv ha).series

theorem ScalarSeries.congr (h : ScalarSeries J f a) (he : f =ᶠ[atTop] g) :
    ScalarSeries J g a := by
  obtain ⟨b,hb,C,hC,hc⟩ := h
  refine ⟨b,hb,C,hC,?_⟩
  filter_upwards [he,hc] with q hq hq' using hq ▸ hq'

end CLRT.Annulus
