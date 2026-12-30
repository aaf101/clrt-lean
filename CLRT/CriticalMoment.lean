module

public import CLRT.CriticalRetained
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Passing from the angle identities to a loss bound at the threshold. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Metric CLRT.ABC CLRT.Volterra CLRT.FirstOrder
namespace CLRT.Critical

variable {n : ℕ} {C : Coordinates} {α : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}
  {ψ : Test (Columns (n+2))} {v η R δ N D ε r b M P₀ : ℝ}
  {U : Set ℂ} {s : ℂ → ℂ} {w : ℂ → ℕ → ℝ → ℂ}

private theorem choose_slope (h : CriticalBranch U s) (hd : 0 < δ) :
    ∃ η ∈ Ioc (0:ℝ) 1, 2*η ≤ δ ∧ ∀ᶠ t : ℝ in 𝓝[>] 1,
      η*((s t).re+1) < (t-1)/2 := by
  let B := (dslope s 1 1).re
  have hb : 0 < B := h.quotient 1 h.contains
  obtain ⟨η,hη,hh⟩ := exists_between (show (0:ℝ) < min 1 (min (δ/2) (1/2/B)) by positivity)
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hh
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp h₂
  have hi : ContinuousAt (fun t : ℝ => η * (dslope s 1 t).re) 1 := by
    have hc : ContinuousAt (dslope s 1) ((1:ℝ):ℂ) := by
      rw [Complex.ofReal_one]
      exact ((h.analytic _ h.contains).dslope 1).continuousAt
    exact continuousAt_const.mul (Complex.continuous_re.continuousAt.comp
      (hc.comp Complex.continuous_ofReal.continuousAt))
  have hj : η * (dslope s 1 ((1:ℝ):ℂ)).re < 1/2 := by
    rw [Complex.ofReal_one]
    exact (lt_div_iff₀ hb).mp h₄
  refine ⟨η,⟨hη,h₁.le⟩,by linarith,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (hi.eventually (gt_mem_nhds hj))] with t ht hq
  have he := congrArg Complex.re (sub_smul_dslope s 1 t)
  simp only [smul_eq_mul,Complex.mul_re,Complex.sub_re,Complex.one_re,Complex.ofReal_re,
    Complex.sub_im,Complex.one_im,Complex.ofReal_im,sub_zero,zero_mul,h.base,Complex.neg_re] at he
  have hm := mul_lt_mul_of_pos_right (show η * (dslope s 1 t).re < 1/2 from hq)
    (sub_pos.mpr (show 1 < t from ht))
  rw [sub_neg_eq_add] at he
  rw [← he]
  linarith only [hm]

private theorem choose_radius (hη : 0 < η) (hv : 0 < v) (N c : ℝ) :
    ∃ R, c ≤ R ∧ 2*N ≤ R ∧ Real.exp (-η*R) ≤ v := by
  have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop hη)
  obtain ⟨R,hc,hN,hR⟩ := ((eventually_ge_atTop c).and
    ((eventually_ge_atTop (2*N)).and (ht.eventually (eventually_le_nhds hv)))).exists
  exact ⟨R,hc,hN,by simpa only [Function.comp_apply,id_eq,neg_mul] using hR⟩

private theorem loss_integrable (hf : Rates.feasible C n hα ψ) (ht : α = alphaZero)
    (h : CriticalBranch U s) (hw : Solution U (Laplace.C₀ n hα) s w 1 D ((n:ℝ)+1) ε)
    (hv : v ∈ Ioc (0:ℝ) (1/8)) (he : v*(1+Real.exp ε)<1)
    (hd : D ∈ Ioc (0:ℝ) (1/4)) (hr : ∀ z ∈ U, D < z.re)
    (hv' : Real.sqrt v ≤ 1/256) :
    ∃ l : ℝ, 1 < l ∧ Integrable (Upper.loss n hα ψ l) (columnsLaw 0 0) := by
  have hD : D ∈ Ioo (0:ℝ) 1 := ⟨hd.1,hd.2.trans_lt (by norm_num)⟩
  have hν : 0 < (n:ℝ)+1 := by positivity
  obtain ⟨r,b,M,δ,P₀,N,hc,_,hA,hB⟩ := common_terms (n+2) h hw hD hν hv.1 he
  obtain ⟨η,hη,hδ,hη'⟩ := choose_slope h hc.angle
  obtain ⟨R,hR,hN,hcut⟩ := choose_radius hη.1 hv.1 N (knownCritical n α 0)
  have hi := retained hf ht h hw hv he hd hr hη hR hv' hcut hN hδ hc hA hB
  obtain ⟨V,ho,hs,_,β,_,L,hβ,_,_,hreg⟩ := lag_regular_lag (n+2)
    (Or.inr ⟨rfl,rfl,h⟩ : LagBranch U s 1 1) hw hD hν hv.1 he
  have hu : (1:ℂ) ∈ V := hs ⟨1,⟨le_rfl,le_rfl⟩,Complex.ofReal_one⟩
  have hl : Tendsto Complex.ofReal (𝓝[>] (1:ℝ)) (𝓝 1) := by
    simpa using (Complex.continuous_ofReal.tendsto 1).mono_left
      (nhdsWithin_le_nhds (s := Ioi (1:ℝ)))
  have ht₁ : ∀ᶠ t : ℝ in 𝓝[>] 1, t ∈ Ioo (1:ℝ) 2 := Ioo_mem_nhdsGT one_lt_two
  have ht₂ : ∀ᶠ t : ℝ in 𝓝[>] 1, (t:ℂ) ∈ V := hl (ho.mem_nhds hu)
  obtain ⟨t,ht',hq,htv,hi'⟩ := (ht₁.and (hη'.and (ht₂.and (hl.eventually hi)))).exists
  apply critical_loss_of_retained (N := L) (ν := (n:ℝ)+1) ht' hq hβ _ hi'
  intro P hp
  exact (((hreg P hp 0 (left_mem_Icc.mpr hv.1.le)).2 1 (by norm_num)).lower t htv).trans
    (Complex.re_le_norm _)

/-- `sec:rapid`, at the exact threshold. Every feasible rule has a
finite boundary loss moment for at least one exponent greater than one.
The exponent here may depend on the rule. -/
theorem loss_moment (hf : Rates.feasible C n hα ψ) (ht : α = alphaZero) :
    ∃ l : ℝ, 1 < l ∧ Integrable (Upper.loss n hα ψ l) (columnsLaw 0 0) := by
  obtain ⟨h₁,h₀,hr,_⟩ := Laplace.lemma_cal n hα
  rw [(threshold_regimes hα).2.1.mp ht,Complex.ofReal_one] at h₀
  have hd : (1/4:ℝ) ∈ Ioo (0:ℝ) 1 := by norm_num
  obtain ⟨V,s,w,h,hw⟩ := critical_volterra hd (by positivity) (show (0:ℝ)<1 by norm_num)
    h₁ h₀ (fun _ hx => hr _ ⟨hx.1,hx.2.trans_lt hd.2⟩)
  let U := V ∩ {z : ℂ | 1/4 < z.re}
  have ho : IsOpen U := h.opened.inter (isOpen_lt continuous_const Complex.continuous_re)
  have hi : (1:ℂ) ∈ U := ⟨h.contains,by norm_num⟩
  have hu : U ⊆ V := inter_subset_left
  obtain ⟨v,hv,hv'⟩ := exists_between
    (show (0:ℝ) < min ((1/256)^2) (1/(1+Real.exp 1)) by positivity)
  obtain ⟨ha,hb⟩ := lt_min_iff.mp hv'
  exact loss_integrable hf ht (h.restrict ho hi hu) (hw.restrict hu)
    ⟨hv,ha.le.trans (by norm_num)⟩ ((lt_div_iff₀ (by positivity)).mp hb)
    ⟨hd.1,le_rfl⟩ (fun _ hz => hz.2) ((Real.sqrt_le_iff).mpr ⟨by norm_num,ha.le⟩)

end CLRT.Critical
