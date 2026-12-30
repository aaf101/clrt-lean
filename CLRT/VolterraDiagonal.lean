module

public import CLRT.VolterraDiagonalDefs
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A joint analytic divided difference

For `eq:volterra`, write the divided difference of each monomial as
a bilinear form on two geometric sequences. The series of these forms
converges in operator norm by the factorial bound on the Kummer
coefficients. This proves joint analyticity at coincident arguments.
-/

@[expose] public section
noncomputable section
open Metric Filter Topology Finset
namespace CLRT.Volterra
open Kummer

private abbrev Seq := lp (fun _ : ℕ => ℂ) 1
private abbrev PairForm := Seq →L[ℂ] Seq →L[ℂ] ℂ

private def ev (i : ℕ) : Seq →L[ℂ] ℂ := lp.evalCLM ℂ _ 1 i
private def vec (x : ℂ) (i : ℕ) : Seq := x^i • lp.single 1 i 1
private def powers (x : ℂ) := ∑' i, vec x i
private def diag (j : ℕ) : PairForm :=
  ∑ i ∈ range j, (ev i).smulRight (ev (j-1-i))

private theorem norm_ev (i : ℕ) : ‖ev i‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  exact lp.norm_apply_le_norm one_ne_zero v i

private theorem norm_vec (x : ℂ) (i : ℕ) : ‖vec x i‖ = ‖x‖^i := by
  rw [vec,norm_smul,norm_pow,lp.norm_single zero_lt_one,norm_one,mul_one]

private theorem norm_diag (j : ℕ) : ‖diag j‖ ≤ 2^j := by
  unfold diag
  refine (norm_sum_le (range j) (fun i => (ev i).smulRight (ev (j-1-i)))).trans ?_
  have h (i : ℕ) : ‖(ev i).smulRight (ev (j-1-i))‖ ≤ 1 := by
    rw [ContinuousLinearMap.norm_smulRight_apply]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_ev _)).trans (norm_ev _)
  apply le_trans (sum_le_card_nsmul _ _ 1 (fun i _ => h i))
  rw [card_range,nsmul_eq_mul,mul_one]
  exact_mod_cast (Nat.lt_two_pow_self (n := j)).le

private theorem eval_powers {x : ℂ} (hx : ‖x‖ < 1) (i : ℕ) :
    ev i (powers x) = x^i := by
  have h : Summable (vec x) := Summable.of_norm_bounded
    (summable_geometric_of_lt_one (norm_nonneg _) hx) (fun j => (norm_vec x j).le)
  rw [powers,(ev i).map_tsum h,tsum_eq_single i]
  · rw [vec,map_smul]
    have he : ev i (lp.single 1 i 1) = 1 := lp.single_apply_self 1 _ _
    rw [he,smul_eq_mul,mul_one]
  · intro j hj
    rw [vec,map_smul]
    have he : ev i (lp.single 1 j 1) = 0 := lp.single_apply_ne (E := fun _ : ℕ => ℂ) 1 j (1:ℂ) hj.symm
    rw [he,smul_zero]

private def pairEval (x y : Seq) : PairForm →L[ℂ] ℂ :=
  (ContinuousLinearMap.apply ℂ ℂ y).comp (ContinuousLinearMap.apply ℂ (Seq →L[ℂ] ℂ) x)

private theorem diag_eval {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (j : ℕ) :
    pairEval (powers x) (powers y) (diag j) * (x-y) = x^j - y^j := by
  rw [diag,map_sum]
  refine Eq.trans ?_ (geom_sum₂_mul x y j)
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change ((ev i).smulRight (ev (j-1-i))) (powers x) (powers y) = _
  change ev i (powers x) * ev (j-1-i) (powers y) = _
  rw [eval_powers hx,eval_powers hy]

private theorem powers_analytic {x : ℂ} (hx : ‖x‖ < 1) : AnalyticAt ℂ powers x := by
  obtain ⟨A,hA,hA'⟩ := exists_between hx
  have hd (j : ℕ) : Differentiable ℂ (fun z => vec z j) := by
    unfold vec
    exact (differentiable_id.pow _).smul_const _
  have h := Complex.differentiableOn_tsum_of_summable_norm
    (F := fun j t => vec t j)
    (summable_geometric_of_lt_one ((norm_nonneg _).trans hA.le) hA')
    (fun j => (hd j).differentiableOn) (isOpen_lt continuous_norm continuous_const)
    (fun j z hz => (norm_vec z j).le.trans
      (pow_le_pow_left₀ (norm_nonneg _) (le_of_lt hz) _))
  exact h.analyticOnNhd (isOpen_lt continuous_norm continuous_const) x hA

private def formTerm (R s : ℂ) (j : ℕ) :=
  (coeff s j * R^j) • diag j

private def form (R s : ℂ) := ∑' j, formTerm R s j

private theorem form_bound (R : ℂ) {S : ℝ} {s : ℂ} (hs : ‖s‖ ≤ S) (j : ℕ) :
    ‖formTerm R s j‖ ≤ ((1+2*S)*‖R*2‖)^j / j.factorial := by
  unfold formTerm
  have h : ‖(coeff s j * R^j) • diag j‖ ≤ ‖coeff s j * R^j‖ * ‖diag j‖ :=
    (inferInstance : NormedSpace ℂ PairForm).norm_smul_le _ _
  apply h.trans
  refine (mul_le_mul_of_nonneg_left (norm_diag j) (norm_nonneg _)).trans ?_
  exact le_trans (le_of_eq (by rw [mul_pow R, ← mul_assoc,norm_mul _ ((2:ℂ)^j),
    norm_pow,Complex.norm_two])) (term_bound hs (le_refl ‖R*2‖) j)

private theorem form_analytic (R s : ℂ) : AnalyticAt ℂ (form R) s := by
  have hd (j : ℕ) : Differentiable ℂ (fun t => formTerm R t j) := by
    have hc : Differentiable ℂ (fun t => coeff t j) :=
      (ascPochhammer ℂ j).differentiable.div_const _
    let : IsBoundedSMul ℂ PairForm := NormedSpace.toIsBoundedSMul (𝕜:=ℂ) (E:=PairForm)
    exact (hc.mul_const (R^j)).smul_const (diag j)
  have h := Complex.differentiableOn_tsum_of_summable_norm
    (F := fun j t => formTerm R t j)
    (Real.summable_pow_div_factorial ((1+2*(‖s‖+1))*‖R*2‖))
    (fun j => (hd j).differentiableOn) (isOpen_lt continuous_norm continuous_const)
    (fun j _ hw => form_bound R (le_of_lt hw) j)
  exact h.analyticOnNhd (isOpen_lt continuous_norm continuous_const) s (lt_add_one _)

private def difference (R s x y : ℂ) :=
  pairEval (powers (x/R)) (powers (y/R)) (form R s) / R

private theorem difference_mul (s : ℂ) {R x y : ℂ} (hr : R ≠ 0)
    (hx : ‖x/R‖ < 1) (hy : ‖y/R‖ < 1) :
    difference R s x y * (x-y) = M s x - M s y := by
  have hs : Summable (formTerm R s) := Summable.of_norm_bounded (f := formTerm R s)
    (Real.summable_pow_div_factorial ((1+2*‖s‖)*‖R*2‖)) (form_bound (s := s) R le_rfl)
  rw [difference, form, ContinuousLinearMap.map_tsum _ hs,
    div_mul_eq_mul_div, ← tsum_mul_right, ← tsum_div_const, M, M,
    ← (summable_M _ _).tsum_sub (summable_M _ _)]
  apply tsum_congr
  intro j
  rw [formTerm,map_smul,smul_eq_mul]
  have he := diag_eval hx hy j
  rw [← sub_div, div_pow, div_pow, ← sub_div] at he
  calc
    _ = coeff s j * R^j *
        (pairEval (powers (x/R)) (powers (y/R)) (diag j) * ((x-y)/R)) := by ring
    _ = _ := by rw [he]; field_simp

private theorem difference_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {s x y : E → ℂ} {p : E} {R : ℂ}
    (hs : AnalyticAt ℂ s p) (hx : AnalyticAt ℂ x p) (hy : AnalyticAt ℂ y p)
    (hx' : ‖x p/R‖ < 1) (hy' : ‖y p/R‖ < 1) :
    AnalyticAt ℂ (fun q => difference R (s q) (x q) (y q)) p := by
  have ha := (powers_analytic hx').comp (f := fun q => x q/R) (hx.div_const (c := R))
  have hb := (powers_analytic hy').comp (f := fun q => y q/R) (hy.div_const (c := R))
  have hc := (form_analytic R (s p)).comp hs
  let H := ContinuousLinearMap.apply ℂ (Seq →L[ℂ] ℂ) (E' := Seq)
  let G := ContinuousLinearMap.apply ℂ ℂ (E' := Seq)
  have hh := (H.analyticAt_bilinear _).comp₂ ha hc
  exact ((G.analyticAt_bilinear _).comp₂ hb hh).div_const

private theorem difference_D (s L c η : ℂ) {R : ℂ} (hr : R ≠ 0)
    (hx : ‖(L*c/2)/R‖ < 1) (hy : ‖((L-η)*c/2)/R‖ < 1) :
    c/2 * difference R s (L*c/2) ((L-η)*c/2) = D s L c η := by
  let g := fun u : ℂ => c/2 * difference R s (L*c/2) ((L-u)*c/2)
  have h (u : ℂ) (hne : u ≠ 0) (hu : ‖((L-u)*c/2)/R‖ < 1) : g u = D s L c u := by
    apply mul_left_cancel₀ hne
    rw [D_mul, ← difference_mul s hr hx hu]
    unfold g
    ring
  by_cases hη : η = 0
  · subst η
    have hg : AnalyticAt ℂ g (0:ℂ) := by
      have hy' : AnalyticAt ℂ (fun u : ℂ => (L-u)*c/2) 0 := by fun_prop
      exact analyticAt_const.mul (difference_analytic
        (s := fun _ => s) (x := fun _ => L*c/2) analyticAt_const analyticAt_const hy' hx hy)
    refine tendsto_nhds_unique_of_eventuallyEq
      (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((D_analytic s L c 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (l := 𝓝[≠] (0:ℂ)) ?_
    rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
    have hc : ContinuousAt (fun u : ℂ => ‖((L-u)*c/2)/R‖) 0 := by fun_prop
    filter_upwards [hc.tendsto.eventually (gt_mem_nhds hy)] with u hu hne
    exact h u hne hu
  · exact h η hη hy

/-- `eq:volterra`. Analytic dependence under simultaneous analytic
variation of all four parameters, including the removable diagonal. -/
theorem D_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {s L c η : E → ℂ} {p : E}
    (hs : AnalyticAt ℂ s p) (hL : AnalyticAt ℂ L p)
    (hc : AnalyticAt ℂ c p) (hη : AnalyticAt ℂ η p) :
    AnalyticAt ℂ (fun q => D (s q) (L q) (c q) (η q)) p := by
  let x := fun q => L q*c q/2
  let y := fun q => (L q-η q)*c q/2
  have hx : AnalyticAt ℂ x p := (hL.mul hc).div_const
  have hy : AnalyticAt ℂ y p := ((hL.sub hη).mul hc).div_const
  let R : ℂ := ↑(‖x p‖+‖y p‖+1)
  have hr : ‖R‖ = ‖x p‖+‖y p‖+1 := Complex.norm_of_nonneg (by positivity)
  have hr' : 0 < ‖R‖ := by rw [hr]; positivity
  have hx' : ‖x p/R‖ < 1 := by rw [norm_div,div_lt_one hr',hr]; linarith [norm_nonneg (y p)]
  have hy' : ‖y p/R‖ < 1 := by rw [norm_div,div_lt_one hr',hr]; linarith [norm_nonneg (x p)]
  have ha := (hc.div_const (c := 2)).mul (difference_analytic hs hx hy hx' hy')
  apply ha.congr
  filter_upwards [(hx.continuousAt.div_const R).norm.tendsto.eventually (gt_mem_nhds hx'),
    (hy.continuousAt.div_const R).norm.tendsto.eventually (gt_mem_nhds hy')] with q h₁ h₂
  exact difference_D _ _ _ _ (norm_pos_iff.mp hr') h₁ h₂

/-- `eq:volterra`. The continued diagonal is jointly entire. -/
theorem D_joint (q : ℂ × ℂ × ℂ × ℂ) :
    AnalyticAt ℂ (fun p => D p.1 p.2.1 p.2.2.1 p.2.2.2) q :=
  D_comp analyticAt_fst (analyticAt_fst.comp analyticAt_snd)
    (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd))
    (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd))

/-- `eq:volterra`. Continuity at real and complex parameters, including
zero scale difference. -/
theorem D_continuous :
    Continuous (fun p : ℂ × ℂ × ℂ × ℂ => D p.1 p.2.1 p.2.2.1 p.2.2.2) :=
  continuous_iff_continuousAt.mpr (fun p => (D_joint p).continuousAt)

end CLRT.Volterra
