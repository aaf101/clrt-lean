module

public import CLRT.CriticalBoundaryRegular
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integrable normalization of the angular singularity in `eq:ABC`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory CLRT.Volterra
namespace CLRT.ABC

variable {V : Set ℂ} {s F : ℂ → ℂ} {w : ℂ → ℕ → ℝ → ℂ}
  {D ν ε v x q c d : ℝ} {z : ℂ}

theorem W_integrable (h : CriticalBranch V s) (hw : Solution V F s w 1 D ν ε)
    (hv : 0 < v) (he : v*(1+Real.exp ε)<1) (hz : z ∈ V) (ho : 0 < (exponent ν z).re)
    (q c d : ℝ) (hx : x ∈ Icc 0 v) :
    IntegrableOn (fun ξ : ℝ => (ξ:ℂ)^(exponent ν z-1) * A s w z ξ x *
      boundarySlope (z-ξ) q c d x) (Ioc (0:ℝ) D) := by
  have hc : ContinuousOn (fun ξ => A s w z ξ x) (Icc 0 D) :=
    (h.A_continuous hw hv he).comp (f := fun ξ => ((z,ξ),x))
      (by fun_prop) (fun _ hξ => ⟨⟨hz,hξ⟩,hx⟩)
  have hb : Continuous (fun ξ : ℝ => boundarySlope (z-ξ) q c d x) := by
    unfold boundarySlope J
    split_ifs <;> fun_prop
  have hp : -1 < (exponent ν z-1).re := by rw [Complex.sub_re,Complex.one_re];linarith
  have hi := (intervalIntegral.intervalIntegrable_cpow' (a := 0) (b := D) hp).1
  exact (hi.mul_continuousOn_of_subset hc measurableSet_Ioc isCompact_Icc
    Ioc_subset_Icc_self).mul_continuousOn_of_subset hb.continuousOn measurableSet_Ioc
    isCompact_Icc Ioc_subset_Icc_self

private theorem power_bound {a : ℝ} (ha : -1 < a) (hD : D ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℂ, a ≤ y.re → ∀ g : ℝ → ℂ, ∀ B : ℝ,
      (∀ ξ ∈ Ioc (0:ℝ) D, ‖g ξ‖ ≤ B) →
      ‖∫ ξ in Ioc (0:ℝ) D, (ξ:ℂ)^y * g ξ‖ ≤ C*|B| := by
  let R := ∫ ξ in Ioc (0:ℝ) D, ξ^a
  refine ⟨max R 1,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  intro y hy g B hb
  have hi := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := D) ha).1
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg B))
  unfold R
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (hi.mul_const _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with ξ hξ
  rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hξ.1]
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_ge hξ.1 (hξ.2.trans hD) hy)
    ((hb ξ hξ).trans (le_abs_self B)) (norm_nonneg _) (Real.rpow_nonneg hξ.1.le _)

/-- The first two angular terms have one common bound. The loss in the
exponent of q can be made arbitrarily small before the scale is varied. -/
theorem W_bound (h : CriticalBranch V s) (hw : Solution V F s w 1 D ν ε)
    (hv : v ∈ Ioc (0:ℝ) (1/8)) (he : v*(1+Real.exp ε)<1)
    (hD : D ≤ 1/4) (hν : 0 < ν) {ρ B : ℝ} (hρ : 0 < ρ) (hB : 0 ≤ B) :
    ∃ K : ℝ, 0 < K ∧ ∀ z ∈ V, 3/4 ≤ z.re → ‖z‖ ≤ 3/2 →
      ∀ q c d : ℝ, 0 ≤ q → c ∈ Icc 0 B → 0 ≤ d →
      let E := K * Real.exp (z.re*q/2+ρ*q+d/8)
      ‖W s w ν D z q c d 0‖ ≤ E ∧ ∀ x ∈ Ioc (0:ℝ) v,
        ‖(W s w ν D z q c d x - W s w ν D z q c d 0)/(x:ℂ)‖ ≤ E := by
  obtain ⟨R,hR,hg⟩ := hw.growth
  obtain ⟨K,hK,hk⟩ := Kummer.amplitude_bound ε v R hv.1 he hR.le
  obtain ⟨M,hM,hm⟩ := angular_diff_bound hK hB hv hρ
  obtain ⟨C,hC,hc⟩ := power_bound (show -1 < ν/4-1 by linarith) (show D ≤ 1 by linarith)
  refine ⟨C*M,by positivity,?_⟩
  intro z hz hl hz' q c d hq hc' hd E
  let B₀ := M * Real.exp (z.re*q/2+ρ*q+d/8)
  have hu : ν/4 ≤ (exponent ν z).re := by
    rw [exponent,Complex.div_ofNat_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero]
    nlinarith
  have hu' : ν/4-1 ≤ (exponent ν z-1).re := by
    rw [Complex.sub_re,Complex.one_re]
    linarith
  have h₀ : 0 < (exponent ν z).re := by linarith
  have h₁ (ξ : ℝ) (hξ : ξ ∈ Ioc (0:ℝ) D) :
      ‖A s w z ξ 0 * boundarySlope (z-ξ) q c d 0‖ ≤ B₀ ∧
        ∀ x ∈ Ioc (0:ℝ) v, ‖(A s w z ξ x * boundarySlope (z-ξ) q c d x -
          A s w z ξ 0 * boundarySlope (z-ξ) q c d 0)/(x:ℂ)‖ ≤ B₀ := by
    obtain ⟨ha,hb⟩ := hk _ _ (h.small z hz).le (fun m => hg z hz m ξ (Ioc_subset_Icc_self hξ))
    have hp : ‖z-(ξ:ℂ)‖ ≤ 2 := (norm_sub_le _ _).trans (by
      rw [Complex.norm_of_nonneg hξ.1.le];linarith [hξ.2])
    have hl' : 1/2 ≤ (z-ξ).re := by rw [Complex.sub_re,Complex.ofReal_re];linarith [hξ.2]
    obtain ⟨h₂,h₃⟩ := hm _ ha hb _ hp hl' _ _ _ hq hc' hd
    have h₄ : M * Real.exp ((z-ξ).re*q/2+ρ*q+d/8) ≤ B₀ := by
      unfold B₀
      rw [Complex.sub_re,Complex.ofReal_re]
      gcongr
      exact sub_le_self _ hξ.1.le
    unfold A
    simpa only [Complex.ofReal_zero] using
      And.intro (h₂.trans h₄) (fun x hx => (h₃ x hx).trans h₄)
  have hE : E = C*|B₀| := by
    unfold E B₀
    rw [abs_of_pos (by positivity),mul_assoc]
  constructor
  · rw [hE,W]
    simp_rw [mul_assoc]
    exact hc _ hu' _ B₀ (fun _ hξ => (h₁ _ hξ).1)
  intro x hx
  have hi {u : ℝ} := W_integrable (x := u) h hw hv.1 he hz h₀ q c d
  rw [hE,W,W,← integral_sub (hi (Ioc_subset_Icc_self hx)) (hi ⟨le_rfl,hv.1.le⟩),
    ← integral_div]
  simp_rw [mul_assoc,← mul_sub,div_eq_mul_inv,mul_assoc]
  exact hc _ hu' _ B₀ (fun ξ hξ => by
    simpa only [div_eq_mul_inv,mul_assoc] using (h₁ ξ hξ).2 x hx)

theorem renorm_eq (u : ℂ) (v : ℝ) (f : ℝ → ℂ) :
    renorm u v f = (v:ℂ)^(u+1) * f 0 + (u+1) *
      ∫ x in Ioc (0:ℝ) v, (x:ℂ)^(u+1) * ((f x-f 0)/(x:ℂ)) := by
  unfold renorm
  congr 2
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  have h := Complex.ofReal_ne_zero.mpr hx.1.ne'
  dsimp only
  rw [Complex.cpow_add _ _ h,Complex.cpow_one,mul_assoc,mul_div_cancel₀ _ h]

theorem renorm_W_bound (h : CriticalBranch V s) (hw : Solution V F s w 1 D ν ε)
    (hv : v ∈ Ioc (0:ℝ) (1/8)) (he : v*(1+Real.exp ε)<1)
    (hD : D ≤ 1/4) (hν : 0 < ν) {ρ B : ℝ} (hρ : 0 < ρ) (hB : 0 ≤ B) :
    ∃ K : ℝ, 0 < K ∧ ∀ z ∈ V, 3/4 ≤ z.re → ‖z‖ ≤ 3/2 →
      ∀ q c d : ℝ, 0 ≤ q → c ∈ Icc 0 B → 0 ≤ d →
      ‖renorm (s z) v (W s w ν D z q c d)‖ ≤
        K * Real.exp (z.re*q/2+ρ*q+d/8) := by
  obtain ⟨C,hC,hc⟩ := W_bound h hw hv he hD hν hρ hB
  have hv' := hv.2.trans (show (1/8:ℝ) ≤ 1 by norm_num)
  obtain ⟨M,hM,hm⟩ := power_bound (show (-1:ℝ) < -1/2 by norm_num) hv'
  have hvp := hv.1
  refine ⟨(v^(-1/2:ℝ)+2*M)*C,by positivity,?_⟩
  intro z hz hl hz' q c d hq hc' hd
  obtain ⟨h₁,h₂⟩ := hc z hz hl hz' q c d hq hc' hd
  have hs : -1/2 ≤ (s z + 1).re := by rw [Complex.add_re,Complex.one_re];linarith [(h.strip z hz).1]
  have ht : ‖s z + 1‖ ≤ 2 := by
    have hu := h.small z hz
    rw [show s z + 1 = (s z + 1/2) + 1/2 by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_div,norm_one,Complex.norm_two]
    linarith
  have hp := hm _ hs (fun x => (W s w ν D z q c d x-W s w ν D z q c d 0)/(x:ℂ)) _ h₂
  rw [abs_of_pos (by positivity)] at hp
  rw [renorm_eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hv.1]
  refine (add_le_add (mul_le_mul
    (Real.rpow_le_rpow_of_exponent_ge hv.1 hv' hs) h₁ (norm_nonneg _) (by positivity))
    (mul_le_mul ht hp (norm_nonneg _) (by positivity))).trans_eq ?_
  ring

theorem re_exponent_pos (hν : 0 < ν) (hz : 3/4 ≤ z.re) : 0 < (exponent ν z).re := by
  rw [exponent,Complex.div_ofNat_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero]
  have ht : 0 < z.re := by linarith
  positivity

/-- Holomorphy at the critical exponent follows after subtracting the
constant term in the slope. The integrand now has power s+1. -/
theorem renorm_W_analytic (h : CriticalBranch V s) (hw : Solution V F s w 1 D ν ε)
    (hv : v ∈ Ioc (0:ℝ) (1/8)) (he : v*(1+Real.exp ε)<1)
    (hD : D ≤ 1/4) (hν : 0 < ν) (hz : ∀ z ∈ V, 3/4 ≤ z.re ∧ ‖z‖ ≤ 3/2)
    (hq : 0 ≤ q) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    AnalyticOnNhd ℂ (fun z => renorm (s z) v (W s w ν D z q c d)) V := by
  have ho := fun z hz' => re_exponent_pos hν (hz z hz').1
  have ha {x : ℝ} := W_analytic (x := x) h hw hv.1 he ho q c d
  have ha₀ := ha (x := 0) ⟨le_rfl,hv.1.le⟩
  let f (z : ℂ) (x : ℝ) := (W s w ν D z q c d x - W s w ν D z q c d 0)/(x:ℂ)
  have hi : AnalyticOnNhd ℂ (fun z =>
      ∫ x in Ioc (0:ℝ) v, (x:ℂ)^(s z+1) * f z x) V := by
    refine power_analytic h.opened (fun z hz => (h.analytic _ hz).add analyticAt_const) ?_ ?_ ?_ ?_
    · intro z hz'
      rw [Complex.add_re,Complex.one_re]
      linarith [(h.strip _ hz').1]
    · intro z hz'
      exact ((W_continuousOn h hw hv.1 he hz' (ho z hz') q c d).sub continuousOn_const).div
        Complex.continuous_ofReal.continuousOn (fun _ hx => Complex.ofReal_ne_zero.mpr hx.1.ne')
    · exact fun x hx z hz' =>
        ((ha (Ioc_subset_Icc_self hx) z hz').sub (ha₀ z hz')).div_const
    · intro K _ hsub
      obtain ⟨C,hC,hb⟩ := W_bound h hw hv he hD hν zero_lt_one hc
      refine ⟨C * Real.exp ((3/2)*q/2+1*q+d/8),?_⟩
      intro z hz' x hx
      obtain ⟨h₁,h₂⟩ := hz z (hsub hz')
      exact ((hb z (hsub hz') h₁ h₂ q c d hq ⟨hc,le_rfl⟩ hd).2 x hx).trans
        (by have := (Complex.re_le_norm z).trans h₂; gcongr)
  simp_rw [renorm_eq]
  intro z hz'
  have hs := (h.analytic z hz').add (analyticAt_const (v := (1:ℂ)))
  exact (((analyticAt_const.cpow hs) (Complex.ofReal_mem_slitPlane.mpr hv.1)).mul
    (ha₀ z hz')).add (hs.mul (hi z hz'))

end CLRT.ABC
