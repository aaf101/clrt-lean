module

public import CLRT.CriticalRight
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The lagged right hand side at fixed angle in `eq:ABC`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory CLRT.Volterra CLRT.Kummer
namespace CLRT.ABC

variable {V : Set ℂ} {s F : ℂ → ℂ} {w : ℂ → ℕ → ℝ → ℂ}
  {t α η D ν ε v x q c d : ℝ} {z : ℂ}

/-- The signed boundary difference at a given angle. -/
def rightAngle (n : ℕ) (α : ℝ) (ψ φ : Test (Columns (n+2))) (s : ℂ → ℂ)
    (w : ℂ → ℕ → ℝ → ℂ) (ν D t x : ℝ) (p : Columns (n+2)) :=
  (↑(ψ.reject p - φ.reject p):ℂ) * W s w ν D t (colSq p.2)
    (knownCritical n α (colSq p.2)) (dStat p) x

theorem rightAngle_measurable (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ φ : Test (Columns (n+2)))
    (hw : Solution V F s w 1 D ν ε) (hz : (t:ℂ) ∈ V) (hd : 0 ≤ D) :
    Measurable (Function.uncurry (rightAngle n α ψ φ s w ν D t)) := by
  have hq : Measurable (fun p : ℝ × Columns (n+2) => colSq p.2.2) := by unfold colSq; fun_prop
  exact (Complex.measurable_ofReal.comp ((ψ.measurable.sub φ.measurable).comp measurable_snd)).mul
    (W_measurable hw hz hd hq ((knownCritical_measurable n hα).comp hq)
      (dStat_measurable.comp measurable_snd) measurable_fst)

private theorem rightAngle_bound (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ φ : Test (Columns (n+2)))
    (h : CriticalBranch V s) (hw : Solution V F s w 1 D ν ε)
    (hv : v ∈ Ioc (0:ℝ) (1/8)) (he : v*(1+Real.exp ε)<1) (hD : D ≤ 1/4)
    (hν : 0 < ν) (hz : (t:ℂ) ∈ V) (ht : t ∈ Ico (3/4:ℝ) 1) :
    ∃ g : Columns (n+2) → ℝ, Integrable g (columnsLaw 0 0) ∧
      ∀ p, let f := fun x => rightAngle n α ψ φ s w ν D t x p
      ‖f 0‖ ≤ g p ∧ ∀ x ∈ Ioc (0:ℝ) v, ‖f x - f 0‖ ≤ x * g p := by
  let ρ := (1-t)/4
  have hρ : 0 < ρ := by unfold ρ; linarith [ht.2]
  have ha : (1+t)/2 < 1 := by linarith [ht.2]
  have hu : ‖(t:ℂ)‖ ≤ 3/2 := by
    rw [Complex.norm_of_nonneg (by linarith [ht.1] : 0 ≤ t)]; linarith [ht.2]
  obtain ⟨K,hK,hb⟩ := W_bound h hw hv he hD hν hρ (critical_positive n hα 0).le
  refine ⟨_,(exp_cols_integrable ha).const_mul K,?_⟩
  intro p f
  have hq : 0 ≤ colSq p.2 := by unfold colSq; positivity
  obtain ⟨h₀,h₁⟩ := hb _ hz ht.1 hu (colSq p.2) _ _ hq
    ⟨(critical_positive n hα _).le,FirstOrder.cutoff_upper (n+1) hα _⟩ (dStat_nonneg p)
  have hl : K*Real.exp ((t:ℂ).re*colSq p.2/2 + ρ*colSq p.2+dStat p/8) ≤
      K*Real.exp (((1+t)/2)*(colSq p.1+colSq p.2)/2) := by
    rw [Complex.ofReal_re,← energy]
    unfold ρ
    gcongr
    have ht₀ : 0 ≤ t := le_trans (by norm_num) ht.1
    linarith only [mul_nonneg ht₀ (yStat_nonneg p), mul_nonneg ht₀ (dStat_nonneg p),
      yStat_nonneg p,dStat_nonneg p]
  constructor
  · unfold f rightAngle
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (reject_norm ψ φ p)).trans (h₀.trans hl)
  · intro x hx
    specialize h₁ x hx
    rw [norm_div,Complex.norm_of_nonneg hx.1.le,div_le_iff₀' hx.1] at h₁
    unfold f rightAngle
    rw [← mul_sub,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (reject_norm ψ φ p)).trans
      (h₁.trans (mul_le_mul_of_nonneg_left hl hx.1.le))


theorem rightAngle_integrable (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ φ : Test (Columns (n+2)))
    (h : CriticalBranch V s) (hw : Solution V F s w 1 D ν ε)
    (hv : v ∈ Ioc (0:ℝ) (1/8)) (he : v*(1+Real.exp ε)<1) (hD : D ∈ Ioc (0:ℝ) (1/4))
    (hν : 0 < ν) (hz : (t:ℂ) ∈ V) (ht : t ∈ Ico (3/4:ℝ) 1)
    (hx : x ∈ Icc 0 v) : Integrable (rightAngle n α ψ φ s w ν D t x) (columnsLaw 0 0) := by
  obtain ⟨g,hg,hb⟩ := rightAngle_bound n hα ψ φ h hw hv he hD.2 hν hz ht
  refine (hg.add hg).mono'
    (((rightAngle_measurable n hα ψ φ hw hz hD.1.le).comp
      (measurable_const (a:=x) |>.prodMk measurable_id)).aestronglyMeasurable) (ae_of_all _ ?_)
  intro p
  obtain ⟨h₀,h₁⟩ := hb p
  refine (norm_le_norm_sub_add _ _).trans (add_le_add ?_ h₀)
  rcases hx.1.eq_or_lt with h'|h'
  · rw [← h',sub_self,norm_zero]
    exact (norm_nonneg _).trans h₀
  exact (h₁ x ⟨h',hx.2⟩).trans (mul_le_of_le_one_left ((norm_nonneg _).trans h₀)
    (hx.2.trans (hv.2.trans (by norm_num))))

theorem centered_rightAngle_integrable (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ φ : Test (Columns (n+2)))
    (h : CriticalBranch V s) (hw : Solution V F s w 1 D ν ε)
    (hv : v ∈ Ioc (0:ℝ) (1/8)) (he : v*(1+Real.exp ε)<1) (hD : D ∈ Ioc (0:ℝ) (1/4))
    (hν : 0 < ν) (hz : (t:ℂ) ∈ V) (ht : t ∈ Ico (3/4:ℝ) 1) :
    Integrable (fun p : ℝ × Columns (n+2) => (p.1:ℂ)^(s t) *
      (rightAngle n α ψ φ s w ν D t p.1 p.2 - rightAngle n α ψ φ s w ν D t 0 p.2))
      ((volume.restrict (Ioc (0:ℝ) v)).prod (columnsLaw 0 0)) := by
  obtain ⟨g,hg,hb⟩ := rightAngle_bound n hα ψ φ h hw hv he hD.2 hν hz ht
  have hs : -1 < (s t + 1).re := by
    rw [Complex.add_re,Complex.one_re]
    linarith [(h.strip t hz).1]
  have hm := rightAngle_measurable n hα ψ φ hw hz hD.1.le
  apply ((intervalIntegral.intervalIntegrable_cpow' (a:=0) (b:=v) hs).1.norm.mul_prod hg).mono'
  · exact (Measurable.mul (by fun_prop) (hm.sub
      (hm.comp (measurable_const (a:=(0:ℝ)) |>.prodMk measurable_snd)))).aestronglyMeasurable
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
      with p hp
    rw [norm_mul,Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hp.1.ne'),Complex.cpow_one,
      norm_mul,Complex.norm_of_nonneg hp.1.le,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hb p.2).2 p.1 hp) (norm_nonneg _)


/-- Normalization commutes with taking the expected signed boundary difference
at every real scale just below one. -/
theorem criticalRight_renorm (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ φ : Test (Columns (n+2)))
    (h : CriticalBranch V s) (hw : Solution V F s w 1 D ν ε)
    (hv : v ∈ Ioc (0:ℝ) (1/8)) (he : v*(1+Real.exp ε)<1) (hD : D ∈ Ioc (0:ℝ) (1/4))
    (hν : 0 < ν) (hz : (t:ℂ) ∈ V) (ht : t ∈ Ico (3/4:ℝ) 1) :
    criticalRight n α ψ φ s w ν D v t =
      renorm (s t) v (fun x => ∫ p, rightAngle n α ψ φ s w ν D t x p ∂columnsLaw 0 0) := by
  let R := rightAngle n α ψ φ s w ν D t
  let f (x : ℝ) p := (x:ℂ)^(s t) * (R x p - R 0 p)
  have hi : Integrable (Function.uncurry f)
      ((volume.restrict (Ioc (0:ℝ) v)).prod (columnsLaw 0 0)) :=
    centered_rightAngle_integrable n hα ψ φ h hw hv he hD hν hz ht
  have hr : ∀ x ∈ Icc (0:ℝ) v, Integrable (R x) (columnsLaw 0 0) :=
    fun _ hx => rightAngle_integrable n hα ψ φ h hw hv he hD hν hz ht hx
  have hr₀ := hr _ ⟨le_rfl,hv.1.le⟩
  have hpoint : criticalRight n α ψ φ s w ν D v t =
      ∫ p, ((v:ℂ)^(s t+1)*R 0 p +
        (s t+1) * ∫ x in Ioc (0:ℝ) v, f x p) ∂columnsLaw 0 0 := by
    apply integral_congr_ae
    refine ae_of_all _ fun p => ?_
    dsimp only [renorm,f,R,rightAngle]
    rw [mul_add,mul_left_comm _ ((v:ℂ)^(s t+1)),mul_left_comm _ (s t+1),
      ← integral_const_mul]
    congr 2
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x _
    dsimp only
    ring
  have hif : Integrable (fun p => ∫ x in Ioc (0:ℝ) v, f x p) (columnsLaw 0 0) :=
    hi.integral_prod_right
  rw [hpoint,integral_add (hr₀.const_mul _) (hif.const_mul _),
    integral_const_mul,integral_const_mul,← integral_integral_swap hi,renorm]
  congr 2
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  change (∫ p, f x p ∂columnsLaw 0 0) =
    (x:ℂ)^(s t) * ((∫ p, R x p ∂columnsLaw 0 0) - ∫ p, R 0 p ∂columnsLaw 0 0)
  rw [← integral_sub (hr x (Ioc_subset_Icc_self hx)) hr₀,← integral_const_mul]

end CLRT.ABC
