module

public import CLRT.CriticalTermDefs
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Common cutoffs for the endpoint and interior terms in `sec:rapid`

For the interior the angular power is s and the lag amplitude is
multiplied by the divided difference of s. At the endpoint the two
angular powers are zero and s+1, with identical amplitudes.
-/

@[expose] public section
noncomputable section
open Set Metric Filter Topology CLRT.Singularity CLRT.ABC CLRT.Volterra
namespace CLRT.Critical

variable {U : Set ℂ} {s f F : ℂ → ℂ} {w : ℂ → ℕ → ℝ → ℂ}
  {K : ℂ → ℝ → ℝ → ℂ} {ν r ε D v b M δ P₀ P x d Z β : ℝ}

theorem slope_real (h : CriticalBranch U s) (t : ℝ) (ht : (t:ℂ) ∈ U) :
    (dslope s 1 t).im = 0 := by
  by_cases he : (t:ℂ) = 1
  · rw [he,dslope_same]
    have hi : ((1:ℝ):ℂ) ∈ U := by simpa using h.contains
    have hd := coeff_real (x := 1) (h.analytic _ hi)
      (((Complex.continuous_ofReal.tendsto 1).eventually (h.opened.mem_nhds hi)).mono
        fun y hy => h.real y hy) 1
    simpa [coeff] using hd
  rw [dslope_of_ne _ he,slope_def_field,Complex.div_im]
  simp [h.real _ ht,h.base]

private structure Factors (a m : ℂ → ℂ) (r Z β : ℝ) : Prop where
  analytic : AnalyticOnNhd ℂ a (closedBall 1 r)
  multiplier : AnalyticOnNhd ℂ m (closedBall 1 r)
  angle : ∀ z ∈ closedBall (1:ℂ) r, ‖a z‖ ≤ Z
  bound : ∀ z ∈ closedBall (1:ℂ) r, ‖m z‖ ≤ Z
  lower : β ≤ (m 1).re
  real : ∀ t : ℝ, (t:ℂ) ∈ closedBall (1:ℂ) r → (a t).im = 0 ∧ (m t).im = 0

private theorem regular_one {a m : ℂ → ℂ} (hf : f = id ∨ f = fun z => 1-1/z)
    (hr : 0 < r) (hi : closedBall (1:ℂ) r ⊆ U) (hb : 0 < b) (hβ : 0 < β)
    (hz : 0 < Z) (hω : ∀ z ∈ closedBall (1:ℂ) r, ‖exponent ν z‖ ≤ Z)
    (hc : Factors a m r Z β) (hp : P₀ ≤ P) (hd : d ∈ Ioc (0:ℝ) 1)
    (he : Real.exp (-δ*P) ≤ d)
    (hl : LagRegular U (strip f (fun z => K z P x) ν P) b M) :
    (term f ν K P x d a m).Regular 1 r (β*b) (max Z (Z*M)) δ P₀ := by
  have hi' : closedBall ((1:ℝ):ℂ) r ⊆ closedBall (1:ℂ) r := by simp
  have h₁ : ((1:ℝ):ℂ) ∈ U := hi (hi' (mem_closedBall_self hr.le))
  refine ⟨hp,hd,?_,hf,hc.analytic.mono hi',?_,
    (hc.multiplier.mul (hl.analytic.mono hi)).mono hi',
    fun z hz => (hc.angle z (hi' hz)).trans (le_max_left _ _),
    fun z hz => (hω z (hi' hz)).trans (le_max_left _ _),?_,?_,?_⟩
  · change |Real.log d| ≤ δ*P
    rw [abs_of_nonpos (Real.log_nonpos hd.1.le hd.2)]
    have hg := Real.log_le_log (Real.exp_pos _) he
    rw [Real.log_exp] at hg
    linarith
  · intro z _
    change AnalyticAt ℂ (fun a : ℂ => a * (ν:ℂ) / 2) z
    exact (analyticAt_id.fun_mul analyticAt_const).div_const
  · intro z hz'
    simp only [term,norm_mul]
    exact (mul_le_mul (hc.bound z (hi' hz')) (hl.bound z (hi (hi' hz')))
      (norm_nonneg _) hz.le).trans (le_max_right _ _)
  · have hm : β ≤ (m ((1:ℝ):ℂ)).re := by simpa using hc.lower
    simp only [term,Complex.mul_re,hl.real _ h₁,mul_zero,sub_zero]
    exact mul_le_mul hm (hl.lower 1 h₁) hb.le (hβ.le.trans hm)
  · intro t ht
    obtain ⟨ha,hm⟩ := hc.real t (hi' ht)
    refine ⟨ha,exponent_real _ _,?_⟩
    simp only [term,Complex.mul_im,hm,hl.real t (hi (hi' ht)),mul_zero,zero_mul,add_zero]

private theorem factors_disk (h : CriticalBranch U s) (ν : ℝ) :
    ∃ r Z β : ℝ, r ∈ Ioo (0:ℝ) (1/2) ∧ 0 < Z ∧ 0 < β ∧
      closedBall (1:ℂ) r ⊆ U ∧
      (∀ z ∈ closedBall (1:ℂ) r, ‖exponent ν z‖ ≤ Z) ∧
      Factors (fun _ => 0) (fun _ => 1) r Z β ∧
      Factors (fun z => s z + 1) (fun _ => 1) r Z β ∧
      Factors s (dslope s 1) r Z β := by
  obtain ⟨u,hu,hi⟩ := nhds_basis_closedBall.mem_iff.mp (h.opened.mem_nhds h.contains)
  obtain ⟨r,hr,hu'⟩ := exists_between (lt_min hu (by norm_num : (0:ℝ)<1/2))
  have hs : closedBall (1:ℂ) r ⊆ U :=
    (closedBall_subset_closedBall (hu'.le.trans (min_le_left _ _))).trans hi
  have ha := h.analytic.mono hs
  have hd := ha.dslope 1
  have hc : ContinuousOn (exponent ν) (closedBall 1 r) := by unfold exponent; fun_prop
  obtain ⟨B,hB⟩ := (isCompact_closedBall (1:ℂ) r).exists_bound_of_continuousOn
    ((ha.continuousOn.norm.add hd.continuousOn.norm).add hc.norm)
  let Z := max 1 (B+1)
  have hz : 1 ≤ Z := le_max_left _ _
  have hz' : 0 < Z := zero_lt_one.trans_le hz
  have hb (z) (hz₀ : z ∈ closedBall (1:ℂ) r) :
      ‖s z‖ + ‖dslope s 1 z‖ + ‖exponent ν z‖ + 1 ≤ Z := by
    have hh := hB z hz₀
    simp only [Pi.add_apply,Real.norm_eq_abs,abs_of_nonneg (by positivity :
      0 ≤ ‖s z‖ + ‖dslope s 1 z‖ + ‖exponent ν z‖)] at hh
    exact (add_le_add_left hh 1).trans (le_max_right _ _)
  let β := min 1 (dslope s 1 1).re
  have hβ : 0 < β := lt_min zero_lt_one (h.quotient 1 h.contains)
  have hm (z : ℂ) (_ : z ∈ closedBall (1:ℂ) r) : ‖(1:ℂ)‖ ≤ Z := by simpa using hz
  have hl : β ≤ (1:ℂ).re := by simp [β]
  refine ⟨r,Z,β,⟨hr,hu'.trans_le (min_le_right _ _)⟩,hz',hβ,hs,?_,
    ⟨fun _ _ => analyticAt_const,fun _ _ => analyticAt_const,fun _ _ => by simpa using hz'.le,
      hm,hl,fun _ _ => ⟨rfl,rfl⟩⟩,
    ⟨fun z hz => (ha z hz).add analyticAt_const,fun _ _ => analyticAt_const,?_,hm,hl,
      fun t ht => ⟨by simp [h.real t (hs ht)],rfl⟩⟩,
    ⟨ha,hd,?_,?_,min_le_right _ _,fun t ht => ⟨h.real t (hs ht),slope_real h t (hs ht)⟩⟩⟩
  · intro z hz₀
    linarith only [hb z hz₀,norm_nonneg (s z),norm_nonneg (dslope s 1 z)]
  · intro z hz₀
    apply (norm_add_le _ _).trans
    rw [norm_one]
    linarith only [hb z hz₀,norm_nonneg (dslope s 1 z),norm_nonneg (exponent ν z)]
  · intro z hz₀
    linarith only [hb z hz₀,norm_nonneg (dslope s 1 z),norm_nonneg (exponent ν z)]
  · intro z hz₀
    linarith only [hb z hz₀,norm_nonneg (s z),norm_nonneg (exponent ν z)]

/-- `sec:rapid`. The plain and adjusted endpoints and the interior
all satisfy `lem:singularity` on one disk, for both phases and the same
lower cutoff on the angular variable. -/
theorem common_terms (k : ℕ) (h : CriticalBranch U s) (hw : Solution U F s w 1 D ν ε)
    (hd : D ∈ Ioo (0:ℝ) 1) (hν : 0 < ν) (hv : 0 < v) (he : v*(1+Real.exp ε) < 1) :
    ∃ r b M δ P₀ N : ℝ, Cutoffs 1 r b M δ P₀ ∧ 0 < N ∧
      Regular s (fun z => 1-1/z) ν v r b M δ P₀ N (fun z => H s w ν D z k) ∧
      ∀ i ∈ Icc (1:ℕ) 2, Regular s id ν v r b M δ P₀ N (fun z => Ji s w ν D z i) := by
  obtain ⟨V,ho,hi,hu,b,M,N,hb,_,hN,hK⟩ :=
    lag_regular_lag k (Or.inr ⟨rfl,rfl,h⟩ : LagBranch U s 1 1) hw hd hν hv he
  have hv' := Kummer.amplitude_radius hv he
  have h₁ : (1:ℂ) ∈ V := hi ⟨1,⟨le_rfl,le_rfl⟩,Complex.ofReal_one⟩
  obtain ⟨r,Z,β,hr,hz,hβ,hs,hω,ho',he',hi'⟩ := factors_disk (h.restrict ho h₁ hu) ν
  obtain ⟨δ,P₀,hc⟩ := cutoffs hr (mul_pos hβ hb)
    (hz.trans_le (le_max_left Z (Z*M))) (show (1:ℝ) ∈ Icc (1:ℝ) 2 by norm_num)
  have aux (f : ℂ → ℂ) (K : ℂ → ℝ → ℝ → ℂ) (hf : f = id ∨ f = fun z => 1-1/z)
      (hl : ∀ P ≥ N, ∀ x ∈ Icc (0:ℝ) v,
        LagRegular V (strip f (fun z => K z P x) ν P) b M) :
      Regular s f ν v r (β*b) (max Z (Z*M)) δ P₀ (max N P₀) K := by
    have hzero : (0:ℝ) ∈ Icc (0:ℝ) v := ⟨le_rfl,hv.le⟩
    constructor
    · intro P hP d hd' hd''
      exact regular_one hf hr.1 hs hb hβ hz hω ho' ((le_max_right _ _).trans hP) hd' hd''
        (hl P ((le_max_left _ _).trans hP) 0 hzero)
    · intro P hP d hd' hd''
      exact regular_one hf hr.1 hs hb hβ hz hω he' ((le_max_right _ _).trans hP) hd' hd''
        (hl P ((le_max_left _ _).trans hP) 0 hzero)
    · intro P hP x hx hx'
      exact regular_one hf hr.1 hs hb hβ hz hω hi' ((le_max_right _ _).trans hP)
        ⟨hx.1,hx.2.trans hv'.le⟩ hx' (hl P ((le_max_left _ _).trans hP) x (Ioc_subset_Icc_self hx))
  exact ⟨r,β*b,max Z (Z*M),δ,P₀,max N P₀,hc,hN.trans_le (le_max_left _ _),
    aux _ _ (Or.inr rfl) (fun P hP x hx => (hK P hP x hx).1),
    fun i hI => aux _ _ (Or.inl rfl) (fun P hP x hx => (hK P hP x hx).2 i hI)⟩

end CLRT.Critical
