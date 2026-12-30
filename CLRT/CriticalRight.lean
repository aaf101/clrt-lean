module

public import CLRT.CriticalRightInterp
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Holomorphy of the normalized right hand side at the threshold in `eq:ABC`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory CLRT.Volterra CLRT.Kummer
namespace CLRT.ABC

variable {V : Set ℂ} {s F : ℂ → ℂ} {w : ℂ → ℕ → ℝ → ℂ}
  {α η D ν ε v x q c d : ℝ} {z : ℂ}

theorem criticalRight_match (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (h : CriticalBranch V s) (hw : Solution V F s w 1 D ν ε)
    (hv : v ∈ Ioc (0:ℝ) (1/8)) (he : v*(1+Real.exp ε)<1) (hD : D ∈ Ioc (0:ℝ) (1/4))
    (hν : 0 < ν) (hb : ∀ z ∈ V, 3/4 ≤ z.re ∧ ‖z‖ ≤ 3/2) (hz : z ∈ V)
    (hs : -1 < (s z).re) (ψ φ : Test (Columns (n+2))) :
    criticalRight n α ψ φ s w ν D v z =
      (s z+1) * right n α ψ φ (s z) z (exponent ν z) (w z) v D := by
  rw [criticalRight,right,← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun p => ?_
  have hq : 0 ≤ colSq p.2 := by unfold colSq; positivity
  dsimp only
  rw [renorm_W_match h hw hv he hD hν hb hz hs hq (critical_positive n hα _).le (dStat_nonneg p)]
  exact mul_left_comm _ _ _

theorem criticalRight_one (n : ℕ) (α : ℝ) (h : CriticalBranch V s)
    (w : ℂ → ℕ → ℝ → ℂ) (ν D v : ℝ) (ψ φ : Test (Columns (n+2))) :
    criticalRight n α ψ φ s w ν D v 1 =
      ∫ p, (↑(ψ.reject p - φ.reject p):ℂ) *
        W s w ν D 1 (colSq p.2) (knownCritical n α (colSq p.2)) (dStat p) 0 ∂columnsLaw 0 0 := by
  simp only [criticalRight,h.base,renorm_endpoint]


/-- The same open neighborhood works for every pair of tests. -/
theorem criticalRight_analytic (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ht : α = alphaZero)
    (h : CriticalBranch V s)
    (hw : Solution V (Laplace.C₀ n hα) s w 1 D ((n:ℝ)+1) ε)
    (hv : v ∈ Ioc (0:ℝ) (1/8)) (he : v*(1+Real.exp ε)<1) (hD : D ∈ Ioc (0:ℝ) (1/4)) :
    ∃ η : ℝ, 0 < η ∧ ball (1:ℂ) η ⊆ V ∧ ∀ ψ φ : Test (Columns (n+2)),
      AnalyticOnNhd ℂ (criticalRight n α ψ φ s w ((n:ℝ)+1) D v) (ball 1 η) ∧
      ∀ z ∈ ball (1:ℂ) η, Integrable (fun p => (↑(ψ.reject p - φ.reject p):ℂ) *
        renorm (s z) v (W s w ((n:ℝ)+1) D z (colSq p.2) (knownCritical n α (colSq p.2))
          (dStat p))) (columnsLaw 0 0) := by
  let U := V ∩ ball (1:ℂ) (1/4)
  have ho : IsOpen U := h.opened.inter isOpen_ball
  have hU : U ⊆ V := inter_subset_left
  have hi : (1:ℂ) ∈ U := ⟨h.contains,mem_ball_self (by norm_num)⟩
  have hb : ∀ z ∈ U, 3/4 ≤ z.re ∧ ‖z‖ ≤ 3/2 := by
    intro z hz
    have hz' := hz.2
    rw [mem_ball,dist_eq_norm] at hz'
    have hl := Complex.abs_re_le_norm (z-1)
    rw [Complex.sub_re,Complex.one_re,abs_le] at hl
    have hh := norm_le_norm_sub_add z 1
    rw [norm_one] at hh
    constructor <;> linarith
  have hu := h.restrict ho hi hU
  have hu' := hw.restrict hU
  obtain ⟨η,K,a,hη,hsub,ha,henv⟩ := renorm_W_envelope n hα ht hu hu' hv he hD hb
  refine ⟨η,hη,hsub.trans hU,?_⟩
  intro ψ φ
  let g := fun z q (_ : ℝ) d => renorm (s z) v (W s w ((n:ℝ)+1) D z q (knownCritical n α q) d)
  have hm : ∀ z ∈ ball (1:ℂ) η, Measurable (fun p : ℝ × ℝ × ℝ => g z p.1 p.2.1 p.2.2) :=
    fun _ hz => renorm_W_measurable hu' (hsub hz) hD.1.le measurable_fst
      ((knownCritical_measurable n hα).comp measurable_fst) (measurable_snd.comp measurable_snd) v
  refine ⟨analytic_cols_poly ψ φ isOpen_ball (F:=g) ha 0 hm ?_ henv,fun z hz =>
    weighted_integrable ψ φ (f:=g z) ha 0 (hm z hz) (henv z hz)⟩
  intro q _ d hq _ hd
  exact (renorm_W_analytic hu hu' hv he hD.2 (by positivity) hb hq
    (critical_positive n hα _).le hd).mono hsub

end CLRT.ABC
