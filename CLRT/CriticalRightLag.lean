module

public import CLRT.CriticalRightAngle
public import CLRT.CriticalLossDefs
public import CLRT.CriticalGainDefs
public import CLRT.ABCGainIntegral
public import CLRT.ABCPositive
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integrating each fixed-angle kernel in the lag variable in `eq:ABC`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory CLRT.Volterra CLRT.Kummer CLRT.AngularMixture CLRT.FirstOrder
namespace CLRT.ABC.FixedAngle

variable {V : Set ℂ} {s F : ℂ → ℂ} {w : ℂ → ℕ → ℝ → ℂ}
  {t α η D ν ε v x q c d : ℝ} {z : ℂ}

variable {n k i : ℕ} {C : Coordinates} {hα : α ∈ Ioo (0:ℝ) 1}
  {ψ : Test (Columns (n+2))} {l ξ σ : ℝ}

def lag (s : ℂ → ℂ) (w : ℂ → ℕ → ℝ → ℂ) (ν t x ξ : ℝ) :=
  (ξ:ℂ)^(exponent ν t-1) * A s w t ξ x

def gain (ψ φ : Test (Columns k)) (x : ℝ) (l : ℂ) (u : Fin k → ℝ) :=
  (edgeRatio ψ φ u x : ℂ) * weightC l u

def loss (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns (n+2)))
    (x : ℝ) (i : ℕ) (σ : ℝ) (l : ℂ) (p : LossBase (n+2)) :=
  (lossFactor n hα ψ i (p.1,x,p.2):ℂ) * l^i *
    Complex.exp (l * lossPhase n α i σ (p.1,x,p.2))

def rhs (n : ℕ) (α : ℝ) (ψ φ : Test (Columns (n+2))) (x : ℝ) (l : ℂ) (p : Columns (n+2)) :=
  (↑(ψ.reject p - φ.reject p):ℂ) * boundarySlope l (colSq p.2)
    (knownCritical n α (colSq p.2)) (dStat p) x

def Lagged {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (D t : ℝ) (a : ℝ → ℂ) (f : ℂ → X → ℂ) (g : X → ℂ) : Prop :=
  Integrable g μ ∧
    IntegrableOn (fun ξ : ℝ => a ξ * ∫ p, f (t-ξ) p ∂μ) (Ioc (0:ℝ) D) ∧
    (∫ p, g p ∂μ) = ∫ ξ in Ioc (0:ℝ) D, a ξ * ∫ p, f (t-ξ) p ∂μ

theorem lag_integrable (h : CriticalBranch V s) (hw : Solution V F s w 1 D ν ε)
    (hv : 0 < v) (he : v*(1+Real.exp ε)<1)
    (hν : 0 < ν) (hz : (t:ℂ) ∈ V) (ht : t ∈ Ico (3/4:ℝ) 1) (hx : x ∈ Icc 0 v) :
    IntegrableOn (lag s w ν t x) (Ioc (0:ℝ) D) := by
  have hc : ContinuousOn (fun ξ => A s w t ξ x) (Icc 0 D) :=
    (h.A_continuous hw hv he).comp (f := fun ξ => (((t:ℂ),ξ),x))
      (by fun_prop) (fun _ hξ => ⟨⟨hz,hξ⟩,hx⟩)
  have ho := re_exponent_pos (z:=t) hν ht.1
  have hp : -1 < (exponent ν t-1).re := by rw [Complex.sub_re,Complex.one_re];linarith
  have hi := (intervalIntegral.intervalIntegrable_cpow' (a := 0) (b := D) hp).1
  exact hi.mul_continuousOn_of_subset hc measurableSet_Ioc isCompact_Icc Ioc_subset_Icc_self

theorem lagged_of_bound {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {a : ℝ → ℂ} {f : ℂ → X → ℂ} {g : X → ℂ} (ha : IntegrableOn a (Ioc (0:ℝ) D))
    (hm : Measurable (fun p : ℝ × X => f ((t:ℂ)-p.1) p.2))
    {u : X → ℝ} (hu : Integrable u μ)
    (hb : ∀ᵐ p ∂μ, ∀ ξ ∈ Ioc (0:ℝ) D, ‖f ((t:ℂ)-ξ) p‖ ≤ u p)
    (hg : ∀ p, g p = ∫ ξ in Ioc (0:ℝ) D, a ξ * f (t-ξ) p) :
    Lagged μ D t a f g := by
  let G (ξ : ℝ) (p : X) := a ξ * f (t-ξ) p
  have hi : Integrable (Function.uncurry G) ((volume.restrict (Ioc (0:ℝ) D)).prod μ) := by
    apply (ha.norm.mul_prod hu).mono'
    · exact (ha.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).mul hm.aestronglyMeasurable
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc),
        Measure.quasiMeasurePreserving_snd.ae hb] with p hp hp'
      dsimp only [Function.uncurry,G]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hp' p.1 hp) (norm_nonneg _)
  refine ⟨hi.integral_prod_right.congr (ae_of_all _ fun p => (hg p).symm),?_,?_⟩
  · exact hi.integral_prod_left.congr (ae_of_all _ fun ξ => by
      simp only [Function.uncurry,G,integral_const_mul])
  · simp_rw [hg,← integral_const_mul]
    exact (integral_integral_swap hi).symm


theorem loss_measurable (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns (n+2)))
    (x : ℝ) (i : ℕ) (σ t : ℝ) :
    Measurable (fun p : ℝ × LossBase (n+2) =>
      loss n hα ψ x i σ ((t:ℂ)-p.1) p.2) := by
  have hf := lossFactor_measurable n hα ψ i
  have hp := lossPhase_measurable n hα i σ
  unfold loss
  fun_prop

theorem loss_bound (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns (n+2)))
    (hx : x ∈ Icc (0:ℝ) 1) (i : ℕ) (hσ : σ ∈ Icc (-1:ℝ) 1) (ht : t < 1) :
    ∃ u : LossBase (n+2) → ℝ, Integrable u (lossBaseLaw (n+2)) ∧
      ∀ᵐ p ∂lossBaseLaw (n+2), ∀ ξ ∈ Icc (0:ℝ) t,
        ‖loss n hα ψ x i σ ((t:ℂ)-ξ) p‖ ≤ u p := by
  have hi := integrable_const (μ := (volume.restrict (Ioc (0:ℝ) 1)).prod
    (volume.restrict (Ioc (0:ℝ) 1))) (1:ℝ)
  have hj := poly_exp_cols_integrable (k := n+2) ht 2
  refine ⟨_,((hj.mul_prod hi).const_mul
    ((1+knownCritical n α 0)*Real.exp (t*knownCritical n α 0/2))),?_⟩
  filter_upwards [lossBaseLaw_mem (n+2)] with p hp
  intro ξ hξ
  have h₁ := lossFactor_mem n hα ψ i (p.1,x,p.2) hx
  have h₂ := lossPhase_exp n hα i hσ (p.1,x,p.2) hx hp.1 hp.2 hξ
  have h₃ : ‖(t:ℂ)-ξ‖^i ≤ 1 := by
    rw [← Complex.ofReal_sub,Complex.norm_of_nonneg (sub_nonneg.mpr hξ.2)]
    exact pow_le_one₀ (sub_nonneg.mpr hξ.2) ((sub_le_self _ hξ.1).trans ht.le)
  have hc := (critical_positive n hα 0).le
  rw [loss,norm_mul,norm_mul,norm_pow,Complex.norm_of_nonneg h₁.1]
  refine (mul_le_mul (mul_le_mul h₁.2 h₃ (by positivity) (by positivity)) h₂
    (norm_nonneg _) (by positivity)).trans_eq ?_
  ring

theorem loss_integrable (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns (n+2)))
    (hx : x ∈ Icc (0:ℝ) 1) (i : ℕ) (hσ : σ ∈ Icc (-1:ℝ) 1) (hl : l ∈ Ioo (0:ℝ) 1) :
    Integrable (loss n hα ψ x i σ l) (lossBaseLaw (n+2)) := by
  obtain ⟨u,hu,hb⟩ := loss_bound n hα ψ hx i hσ hl.2
  have hm := (loss_measurable n hα ψ x i σ l).comp
    ((measurable_const (a:=(0:ℝ))).prodMk (measurable_id (α:=LossBase (n+2))))
  simp only [Function.comp_def,Complex.ofReal_zero,sub_zero,id] at hm
  refine hu.mono' hm.aestronglyMeasurable (hb.mono (fun p hp => ?_))
  simpa using hp 0 ⟨le_rfl,hl.1.le⟩

theorem loss_lagged (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns (n+2)))
    (hx : x ∈ Icc (0:ℝ) 1) (i : ℕ) (hσ : σ ∈ Icc (-1:ℝ) 1)
    (hD : 0 < D) (ht : t ∈ Ioo D 1)
    (ha : IntegrableOn (lag s w ν t x) (Ioc 0 D)) :
    Lagged (lossBaseLaw (n+2)) D t (lag s w ν t x) (loss n hα ψ x i σ)
      (fun p => lossAngle n hα ψ (fun z => Ji s w ν D z i) i σ p t x) := by
  obtain ⟨u,hu,hb⟩ := loss_bound n hα ψ hx i hσ ht.2
  refine lagged_of_bound ha (loss_measurable n hα ψ x i σ t) hu
    (hb.mono (fun p hp ξ hξ => hp ξ ⟨hξ.1.le,hξ.2.trans ht.1.le⟩)) ?_
  intro p
  dsimp only [lossAngle,Ji]
  rw [intervalIntegral.integral_of_le hD.le,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun ξ => by dsimp only [lag,loss];ring)


theorem gain_lagged (hf : Rates.feasible C n hα ψ)
    (hx : x ∈ Icc (0:ℝ) 1) (hD : 0 < D) (ht : t ∈ Ioo D 1)
    (ha : IntegrableOn (lag s w ν t x) (Ioc 0 D)) :
    Lagged volume D t (lag s w ν t x) (gain ψ (clrtLevel n hα).1 x)
      (fun p => gainAngle ψ (clrtLevel n hα).1 (fun z => H s w ν D z (n+2)) p t x) := by
  obtain ⟨u,hu,hb⟩ := weight_Q_integrable (n+2) ht hD
  refine lagged_of_bound ha ?_ hu (ae_of_all _ fun p ξ hξ => ?_) ?_
  · exact (Complex.measurable_ofReal.comp ((edgeRatio_measurable hf).comp
      (measurable_snd.prodMk measurable_const))).mul (by unfold weightC Q colSq;fun_prop)
  · have hl := sub_pos.mpr (hξ.2.trans_lt ht.1)
    have hr := edgeRatio_mem hf p hx
    rw [gain,norm_mul,Complex.norm_of_nonneg hr.1,← Complex.ofReal_sub,
      ← weight_ofReal hl,Complex.norm_of_nonneg (weight_pos hl p).le]
    exact (mul_le_mul_of_nonneg_right hr.2 (weight_pos hl p).le).trans
      (hb _ (Ioc_subset_Icc_self hξ) p)
  · intro p
    dsimp only [gainAngle,H]
    rw [intervalIntegral.integral_of_le hD.le,← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun ξ => by dsimp only [lag,gain,weightC];ring)

theorem rhs_measurable (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ φ : Test (Columns (n+2)))
    (x t : ℝ) : Measurable (fun p : ℝ × Columns (n+2) =>
      rhs n α ψ φ x ((t:ℂ)-p.1) p.2) := by
  have hc := knownCritical_measurable n hα
  have hd := dStat_measurable (k:=n+2)
  have hψ := ψ.measurable
  have hφ := φ.measurable
  unfold rhs boundarySlope J Y colSq
  split_ifs <;> fun_prop


private theorem rhs_bound (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ φ : Test (Columns (n+2)))
    (hx : x ∈ Icc (0:ℝ) (1/8)) (hD : D ≤ 1/4) (ht : t ∈ Ico (3/4:ℝ) 1) :
    ∃ g : Columns (n+2) → ℝ, Integrable g (columnsLaw 0 0) ∧
      ∀ p, ∀ ξ ∈ Ioc (0:ℝ) D, ‖rhs n α ψ φ x ((t:ℂ)-ξ) p‖ ≤ g p := by
  let ρ := (1-t)/4
  have hρ : 0 < ρ := by unfold ρ; linarith [ht.2]
  have ha : (1+t)/2 < 1 := by linarith [ht.2]
  obtain ⟨K,hK,hb⟩ := angular_diff_bound (K:=1) zero_lt_one (critical_positive n hα 0).le
    (show (1/8:ℝ) ∈ Ioc 0 (1/8) from ⟨by norm_num,le_rfl⟩) hρ
  refine ⟨_,(exp_cols_integrable ha).const_mul (2*K),?_⟩
  intro p ξ hξ
  have hq : 0 ≤ colSq p.2 := by unfold colSq; positivity
  have hl : 1/2 ≤ ((t:ℂ)-ξ).re := by
    rw [Complex.sub_re,Complex.ofReal_re,Complex.ofReal_re];linarith [ht.1,hξ.2]
  have hu : ‖(t:ℂ)-ξ‖ ≤ 2 := by
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_le]
    constructor <;> linarith [ht.1,ht.2,hξ.1,hξ.2]
  obtain ⟨h₀,h₁⟩ := hb (fun _ => 1) analyticOnNhd_const (fun _ _ => norm_one.le)
    _ hu hl (colSq p.2) _ _ hq ⟨(critical_positive n hα _).le,FirstOrder.cutoff_upper (n+1) hα _⟩
    (dStat_nonneg p)
  simp only [one_mul] at h₀ h₁
  let E := K*Real.exp (((t:ℂ)-ξ).re*colSq p.2/2 + ρ*colSq p.2+dStat p/8)
  have h₂ : ‖boundarySlope ((t:ℂ)-ξ) (colSq p.2)
      (knownCritical n α (colSq p.2)) (dStat p) x‖ ≤ 2*E := by
    rw [two_mul]
    refine (norm_le_norm_sub_add _ _).trans (add_le_add ?_ h₀)
    rcases hx.1.eq_or_lt with he|he
    · rw [← he,sub_self,norm_zero]
      exact (norm_nonneg _).trans h₀
    specialize h₁ x ⟨he,hx.2⟩
    rw [norm_div,Complex.norm_of_nonneg he.le,div_le_iff₀ he] at h₁
    exact h₁.trans (mul_le_of_le_one_right ((norm_nonneg _).trans h₀)
      (hx.2.trans (by norm_num)))
  rw [rhs,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (reject_norm ψ φ p)).trans (h₂.trans ?_)
  unfold E ρ
  rw [mul_assoc (2:ℝ) K,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_re,← energy]
  gcongr
  have ht₀ : 0 ≤ t := le_trans (by norm_num) ht.1
  linarith only [mul_nonneg ht₀ (yStat_nonneg p), mul_nonneg ht₀ (dStat_nonneg p),
    yStat_nonneg p,dStat_nonneg p,mul_nonneg hξ.1.le hq]

theorem rhs_lagged (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ φ : Test (Columns (n+2)))
    (hx : x ∈ Icc (0:ℝ) (1/8)) (hD : D ≤ 1/4) (ht : t ∈ Ico (3/4:ℝ) 1)
    (ha : IntegrableOn (lag s w ν t x) (Ioc 0 D)) :
    Lagged (columnsLaw 0 0) D t (lag s w ν t x) (rhs n α ψ φ x)
      (rightAngle n α ψ φ s w ν D t x) := by
  obtain ⟨g,hg,hb⟩ := rhs_bound n hα ψ φ hx hD ht
  refine lagged_of_bound ha (rhs_measurable n hα ψ φ x t) hg (ae_of_all _ hb) ?_
  intro p
  rw [rightAngle,W,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun ξ => by dsimp only [lag,rhs];ring)

end CLRT.ABC.FixedAngle
