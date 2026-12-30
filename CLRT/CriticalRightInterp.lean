module

public import CLRT.CriticalRightFlat
public import CLRT.InterpolationDisk
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Interpolation from the exponentially flat side of the threshold in `eq:ABC`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory CLRT.Volterra CLRT.Kummer
namespace CLRT.ABC

variable {V : Set ℂ} {s F : ℂ → ℂ} {w : ℂ → ℕ → ℝ → ℂ}
  {α η D ν ε v x q c d : ℝ} {z : ℂ}

private theorem exp_interpolation {K ρ a : ℝ} (hη : 0 < η) (hK : 0 < K) (hρ : 0 ≤ ρ)
    (f : ℂ → ℂ) (hd : DifferentiableOn ℂ f (closedBall 0 (200*η)))
    (hsmall : ∀ t ∈ Icc η (2*η), ‖f t‖ ≤ K * Real.exp (a-ρ))
    (hbig : ∀ w ∈ closedBall (0:ℂ) (200*η), ‖f w‖ ≤ K * Real.exp (a+ρ/4))
    (w : ℂ) (hw : ‖w‖ ≤ η) : ‖f w‖ ≤ K * Real.exp (a-ρ/4) := by
  have hl : K*Real.exp (a-ρ) ≤ K*Real.exp (a+ρ/4) := by gcongr;linarith
  apply le_of_pow_le_pow_left₀ (n:=9) (by decide) (by positivity)
  refine (disk_interp hη (by positivity) hl f hd hsmall hbig w hw).trans ?_
  rw [mul_pow,mul_pow,mul_pow,mul_mul_mul_comm,← pow_add,← Real.exp_natCast_mul,
    ← Real.exp_natCast_mul,← Real.exp_natCast_mul,← Real.exp_add]
  norm_num
  gcongr
  linarith


private theorem exp_balance {K ρ T y : ℝ} (hη : 0 < η) (hK : 0 < K)
    (hρ : ρ ∈ Ioc (0:ℝ) (1/16)) (hT : 0 ≤ T)
    (hq : 0 ≤ q) (hy : 0 ≤ y) (hd : 0 ≤ d)
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (closedBall 0 (200*η)))
    (hsmall : T ≤ q → d ≤ q/2 → ∀ t ∈ Icc η (2*η), ‖f t‖ ≤ K * Real.exp (q/2-ρ*q))
    (hbig : ∀ w ∈ closedBall (0:ℂ) (200*η), ‖f w‖ ≤ K * Real.exp (q/2+d/8+ρ*q/4))
    (w : ℂ) (hw : ‖w‖ ≤ η) :
    ‖f w‖ ≤ K * Real.exp (ρ*T) * Real.exp ((1-ρ/4)*(q+y+d)/2) := by
  rw [mul_assoc,← Real.exp_add]
  have hρq := mul_nonneg hρ.1.le hq
  have hρT := mul_nonneg hρ.1.le hT
  have hρy := mul_le_mul_of_nonneg_right hρ.2 hy
  have hρd := mul_le_mul_of_nonneg_right hρ.2 hd
  have hw' : w ∈ closedBall (0:ℂ) (200*η) := by
    rw [mem_closedBall,dist_zero_right];linarith
  rcases le_total q T with hl|hl
  · refine (hbig w hw').trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hK.le)
    linarith [mul_le_mul_of_nonneg_left hl hρ.1.le]
  rcases le_total (q/2) d with hr|hr
  · refine (hbig w hw').trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hK.le)
    linarith [mul_le_mul_of_nonneg_left hr hρ.1.le]
  refine (exp_interpolation hη hK hρq f hf (fun t ht => (hsmall hl hr t ht).trans ?_)
    hbig w hw).trans ?_
  · gcongr;linarith
  · gcongr;linarith


private theorem interp_radius (h : CriticalBranch V s) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ η : ℝ, 0 < η ∧ 200*η ≤ ρ/4 ∧ ∀ u ∈ closedBall (0:ℂ) (200*η), 1+u ∈ V := by
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (h.opened.mem_nhds h.contains)
  let η := min (r/400) (ρ/800)
  have hη : 0 < η := by unfold η; positivity
  refine ⟨η,hη,by linarith [show η ≤ ρ/800 from min_le_right _ _],?_⟩
  intro u hu
  apply hr'
  rw [mem_ball,dist_eq_norm,add_sub_cancel_left]
  rw [mem_closedBall,dist_zero_right] at hu
  linarith [show η ≤ r/400 from min_le_left _ _]

/-- The boundary difference has a uniform Gaussian moment through the critical scale. -/
theorem renorm_W_envelope (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ht : α = alphaZero)
    (h : CriticalBranch V s)
    (hw : Solution V (Laplace.C₀ n hα) s w 1 D ((n:ℝ)+1) ε)
    (hv : v ∈ Ioc (0:ℝ) (1/8)) (he : v*(1+Real.exp ε)<1) (hD : D ∈ Ioc (0:ℝ) (1/4))
    (hb : ∀ z ∈ V, 3/4 ≤ z.re ∧ ‖z‖ ≤ 3/2) :
    ∃ η K a : ℝ, 0 < η ∧ ball (1:ℂ) η ⊆ V ∧ a < 1 ∧
      ∀ z ∈ ball (1:ℂ) η, ∀ q y d : ℝ, 0 ≤ q → 0 ≤ y → 0 ≤ d →
        ‖renorm (s z) v (W s w ((n:ℝ)+1) D z q (knownCritical n α q) d)‖ ≤
          K * (1+(q+y+d))^0 * Real.exp (a*(q+y+d)/2) := by
  let ρ := min D v / 8
  have hρD : 8*ρ ≤ D := by unfold ρ; linarith [min_le_left D v]
  have hρv : 8*ρ ≤ v := by unfold ρ; linarith [min_le_right D v]
  have hρ : ρ ∈ Ioc (0:ℝ) (1/16) := ⟨div_pos (lt_min hD.1 hv.1) (by norm_num),
    by linarith [hv.2]⟩
  obtain ⟨η,hη,hη',hi⟩ := interp_radius h hρ.1
  have ht' : ∀ t ∈ Icc η (2*η), 1 + (t:ℂ) ∈ V := by
    intro t ht
    apply hi
    rw [mem_closedBall,dist_zero_right,Complex.norm_of_nonneg (hη.le.trans ht.1)]
    linarith [ht.2]
  have hsub : ball (1:ℂ) η ⊆ V := by
    intro z hz
    rw [mem_ball,dist_eq_norm] at hz
    rw [← add_sub_cancel (1:ℂ) z]
    apply hi
    rw [mem_closedBall,dist_zero_right]
    linarith
  obtain ⟨M,hM,hflat⟩ := renorm_W_flat n hα ht h hw hv he hD hb hη ht' hρ.1 hρD hρv
    (by linarith)
  obtain ⟨T,hT⟩ := eventually_atTop.1 (hflat.and (eventually_ge_atTop 0))
  have hν : 0 < (n:ℝ)+1 := by positivity
  obtain ⟨B,hB,hb'⟩ := renorm_W_bound h hw hv he hD.2 hν
    (show 0 < ρ/8 by exact div_pos hρ.1 (by norm_num)) (critical_positive n hα 0).le
  refine ⟨η,max M B * Real.exp (ρ*T),1-ρ/4,hη,hsub,by linarith [hρ.1],?_⟩
  intro z hz q y d hq hy hd
  let f := fun u : ℂ => renorm (s (1+u)) v
    (W s w ((n:ℝ)+1) D (1+u) q (knownCritical n α q) d)
  have hA := renorm_W_analytic h hw hv he hD.2 hν hb hq (critical_positive n hα q).le hd
  have hf : DifferentiableOn ℂ f (closedBall 0 (200*η)) := by
    exact hA.differentiableOn.comp (f:=fun u : ℂ => 1+u) (by fun_prop) hi
  rw [mem_ball,dist_eq_norm] at hz
  rw [show z = 1+(z-1) by ring,pow_zero,mul_one]
  apply exp_balance hη (lt_max_of_lt_left hM) hρ (hT T le_rfl).2 hq hy hd f hf _ _ _ hz.le
  · intro hq' hd' t ht
    exact ((hT q hq').1 t ht d ⟨hd,hd'⟩).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · intro u hu
    have hu' := hi _ hu
    have hh := hb' _ hu' (hb _ hu').1 (hb _ hu').2 q _ d hq
      ⟨(critical_positive n hα q).le,FirstOrder.cutoff_upper (n+1) hα q⟩ hd
    refine hh.trans (mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr ?_)
      (Real.exp_pos _).le (le_max_of_le_right hB.le))
    rw [mem_closedBall,dist_zero_right] at hu
    rw [Complex.add_re,Complex.one_re]
    linarith [mul_le_mul_of_nonneg_right (u.re_le_norm.trans (hu.trans hη')) hq]

end CLRT.ABC
