module

public import CLRT.VolterraSolution
public import CLRT.AngularAmplitude
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Regularity of the amplitudes appearing in `eq:ABC`. -/

@[expose] public section
noncomputable section
open Set Metric Filter Topology
open scoped ComplexConjugate
namespace CLRT.Volterra

/-- `eq:ABC`. The angular amplitude A at offset ξ and argument x. -/
def A (s : ℂ → ℂ) (w : ℂ → ℕ → ℝ → ℂ) (z : ℂ) (ξ x : ℝ) :=
  Kummer.amplitude (s z) (fun m => w z m ξ) x

variable {V : Set ℂ} {s F : ℂ → ℂ} {w : ℂ → ℕ → ℝ → ℂ} {z : ℂ}
  {c L ν ε d v x ξ : ℝ}

private theorem weight_estimate (hw : Solution V F s w c d ν ε)
    {r : ℝ} (hr : 0 < r) (hs : ball z r ⊆ V) (m : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ a ∈ ball z r, ∀ y ∈ Icc (0:ℝ) d,
      dist (w a m y) (w z m y) ≤ K * dist a z := by
  obtain ⟨B,hB,hb⟩ := hw.growth
  let C := B * Real.exp (ε*m)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨2*C/r,by positivity,?_⟩
  intro a ha y hy
  have hm : MapsTo (fun b => w b m y) (ball z r) (closedBall (w z m y) (2*C)) := by
    intro b h
    rw [mem_closedBall,dist_eq_norm]
    refine (norm_sub_le _ _).trans ?_
    rw [two_mul]
    exact add_le_add (hb _ (hs h) _ _ hy) (hb _ (hs (mem_ball_self hr)) _ _ hy)
  have he := Complex.norm_dslope_le_div_of_mapsTo_ball
    ((hw.analytic m y hy).differentiableOn.mono hs) hm ha
  rw [dist_eq_norm,dist_eq_norm,← sub_smul_dslope (fun b => w b m y) z a,norm_smul,mul_comm]
  exact mul_le_mul_of_nonneg_right he (norm_nonneg _)

/-- `eq:ABC`. Each Volterra weight is jointly continuous. Uniform control
of the divided difference in z upgrades continuity in ξ to joint continuity. -/
theorem Solution.weight_joint (hw : Solution V F s w c d ν ε)
    (ho : IsOpen V) (m : ℕ) :
    ContinuousOn (fun p : ℂ × ℝ => w p.1 m p.2) (V ×ˢ Icc 0 d) := by
  rintro ⟨z,x⟩ ⟨hz,hx⟩
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp ho z hz
  obtain ⟨K,hK,hb⟩ := weight_estimate hw hr hs m
  apply Metric.continuousWithinAt_iff.mpr
  intro η hη
  obtain ⟨δ,hδ,ht⟩ := Metric.continuousWithinAt_iff.mp (hw.cont z hz m x hx) (η/2) (by positivity)
  refine ⟨min r (min δ (η/2/K)),by positivity,?_⟩
  rintro ⟨a,y⟩ ⟨_,hy⟩ hp
  rw [Prod.dist_eq,max_lt_iff] at hp
  obtain ⟨ha,_,hd⟩ := lt_min_iff.mp hp.1 |>.imp_right lt_min_iff.mp
  have he := ht hy (lt_min_iff.mp (lt_min_iff.mp hp.2).2).1
  have hu : dist (w a m y) (w z m y) < η/2 :=
    (hb a ha y hy).trans_lt ((lt_div_iff₀' hK).mp hd)
  exact (dist_triangle _ (w z m y) _).trans_lt
    ((add_lt_add hu he).trans_eq (add_halves η))

private theorem x_ball (hx : x ∈ Icc (0:ℝ) v) : (x:ℂ) ∈ closedBall (0:ℂ) v := by
  rw [mem_closedBall,dist_zero_right,Complex.norm_of_nonneg hx.1]
  exact hx.2

/-- `eq:ABC`. Joint continuity holds up to both endpoints in each real
variable, on the entire complex neighborhood. -/
theorem A_continuous (h : Branch V s c L) (hw : Solution V F s w c d ν ε)
    (hv : 0 < v) (he : v*(1+Real.exp ε) < 1) :
    ContinuousOn (fun p : (ℂ × ℝ) × ℝ => A s w p.1.1 p.1.2 p.2)
      ((V ×ˢ Icc (0:ℝ) d) ×ˢ Icc (0:ℝ) v) := by
  obtain ⟨B,hB,hb⟩ := hw.growth
  exact Kummer.amplitude_continuousOn (s := fun p : (ℂ × ℝ) × ℝ => s p.1.1)
    (x := fun p => (p.2:ℂ)) (w := fun p m => w p.1.1 m p.1.2)
    hv he hB.le (fun _ hp => (h.small _ hp.1.1).le)
    (fun _ hp m => hb _ hp.1.1 m _ hp.1.2) (fun _ hp => x_ball hp.2)
    (h.analytic.continuousOn.comp (continuousOn_fst.comp continuousOn_fst
      (mapsTo_univ _ _)) (fun _ hp => hp.1.1))
    (fun m => (hw.weight_joint h.opened m).comp continuousOn_fst (fun _ hp => hp.1))
    (Complex.continuous_ofReal.comp continuous_snd).continuousOn

/-- `eq:ABC`. Holomorphic dependence on the scale for each fixed ξ and x. -/
theorem A_analytic (h : Branch V s c L) (hw : Solution V F s w c d ν ε)
    (hv : 0 < v) (he : v*(1+Real.exp ε) < 1) (hξ : ξ ∈ Icc (0:ℝ) d)
    (hx : x ∈ Icc (0:ℝ) v) : AnalyticOnNhd ℂ (fun z => A s w z ξ x) V := by
  obtain ⟨B,hB,hb⟩ := hw.growth
  exact Kummer.amplitude_analytic_curve (x := fun _ => (x:ℂ))
    (w := fun z m => w z m ξ) h.opened hv he hB.le (fun _ hz => (h.small _ hz).le)
    (fun _ hz m => hb _ hz m _ hξ) (fun _ _ => x_ball hx)
    h.analytic (fun m => hw.analytic m ξ hξ) (fun _ _ => analyticAt_const)

/-- `eq:ABC`. At ξ=0 only the zeroth weight contributes. -/
theorem A_zero (hw : Solution V F s w c d ν ε) (hz : z ∈ V) (x : ℝ) :
    A s w z 0 x = (1-(x:ℂ))^(-s z-1/2) := by
  unfold A Kummer.amplitude
  rw [tsum_eq_single 0]
  · simp [hw.initial z hz]
  · intro m hm
    simp [hw.initial z hz,hm]

private theorem A_zero_real (h : Branch V s c L) (hw : Solution V F s w c d ν ε)
    {t : ℝ} (ht : (t:ℂ) ∈ V) (hx : x < 1) :
    A s w t 0 x = ↑((1-x)^(-(s t).re-1/2) : ℝ) := by
  rw [A_zero hw ht, Complex.ofReal_cpow (sub_nonneg.mpr hx.le)]
  push_cast
  rw [h.real_value ht]

/-- `eq:ABC`. Real weights yield a real angular amplitude on the real
part of the scale neighborhood. -/
theorem A_real (h : Branch V s c L) (hw : Solution V F s w c d ν ε)
    (hv : 0 < v) (he : v*(1+Real.exp ε) < 1) {t : ℝ} (ht : (t:ℂ) ∈ V)
    (hξ : ξ ∈ Icc (0:ℝ) d) (hx : x ∈ Icc (0:ℝ) v) : (A s w t ξ x).im = 0 := by
  have hh := A_zero_real h hw ht (hx.2.trans_lt (Kummer.amplitude_radius hv he))
  rw [A_zero hw ht] at hh
  rw [← Complex.conj_eq_iff_im,A,Kummer.amplitude,hh,map_mul,Complex.conj_ofReal,
    Complex.conj_tsum]
  congr 1
  refine tsum_congr fun m => ?_
  rw [map_mul,Complex.conj_eq_iff_im.mpr (hw.real t ht m ξ hξ)]
  simp

/-- `eq:ABC`. The initial amplitude has the explicit positive lower
bound 1−v at every real scale in the given neighborhood. -/
theorem A_zero_lower (h : Branch V s c L) (hw : Solution V F s w c d ν ε)
    (hv : 0 < v) (he : v*(1+Real.exp ε) < 1) {t : ℝ} (ht : (t:ℂ) ∈ V)
    (hx : x ∈ Icc (0:ℝ) v) : 1-v ≤ (A s w t 0 x).re := by
  have hx' := hx.2.trans_lt (Kummer.amplitude_radius hv he)
  rw [A_zero_real h hw ht hx',Complex.ofReal_re]
  refine (sub_le_sub_left hx.2 1).trans ?_
  have hs := (h.strip _ ht).1
  exact (Real.rpow_one (1-x)).ge.trans (Real.rpow_le_rpow_of_exponent_ge
    (sub_pos.mpr hx') (sub_le_self _ hx.1) (by linarith))

end CLRT.Volterra
