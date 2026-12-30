module

public import CLRT.LaplaceIntegral
import Mathlib.Tactic.FunProp
public import CLRT.VolterraKernel
import Mathlib.Tactic.Linarith

/-! The Lagrange inversion series for the calibration density in `lem:cal`. -/

@[expose] public section
noncomputable section
open Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate
namespace CLRT.Laplace

/-- `lem:cal`. The convolution density associated with the fixed point. -/
def inverseDensity (B : ℂ → ℂ → ℂ) (r : ℂ) :=
  ∑' j : ℕ, Singularity.coeff (fun w => Volterra.conv (B w) (j+1) r) 0 j / ((j:ℂ)+1)

/-- `lem:cal`. Every higher convolution vanishes at zero. -/
theorem inverseDensity_zero (B : ℂ → ℂ → ℂ) : inverseDensity B 0 = B 0 0 := by
  rw [inverseDensity, tsum_eq_single 0]
  · simp [Singularity.coeff, Volterra.conv_one]
  · intro j hj
    cases j with
    | zero => exact (hj rfl).elim
    | succ j => simp [Singularity.coeff, Volterra.conv_zero]

private theorem real_convolution {F : ℂ → ℂ}
    (hf : ∀ y ∈ Ico (0:ℝ) 1, (F y).im = 0) (j : ℕ) {r : ℝ} (hr : r ∈ Ico (0:ℝ) 1) :
    (Volterra.conv F (j+1) r).im = 0 := by
  induction j generalizing r with
  | zero => rw [Volterra.conv_one]; exact hf r hr
  | succ j ih =>
    rw [Volterra.conv_real, ← Complex.conj_eq_iff_im,
      intervalIntegral.integral_of_le hr.1, ← integral_conj]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only
    rw [map_mul, Complex.conj_eq_iff_im.mpr (ih ⟨ht.1.le,ht.2.trans_lt hr.2⟩),
      Complex.conj_eq_iff_im.mpr (hf (r-t) ⟨sub_nonneg.mpr ht.2,
        (sub_le_self _ ht.1.le).trans_lt hr.2⟩)]

variable {B : ℂ → ℂ → ℂ} {U : Set ℂ} {R : ℝ}

private theorem scaled_ball {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    {r : ℂ} (hr : r ∈ ball (0:ℂ) 1) : (t:ℂ)*r ∈ ball (0:ℂ) 1 := by
  rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt
    (by simpa only [mem_ball,dist_zero_right] using hr)

private theorem regular_scale (hb : Regular U (ball (0:ℂ) 1) B)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Regular U (ball (0:ℂ) 1) (fun w r => B w ((t:ℂ)*r)) := by
  refine ⟨hb.first,hb.second,?_,fun r hr => hb.left _ (scaled_ball ht hr),?_⟩
  · exact hb.continuous.comp (f := fun p : ℂ × ℂ => (p.1,(t:ℂ)*p.2)) (by fun_prop)
      (fun _ hp => ⟨hp.1,scaled_ball ht hp.2⟩)
  · intro w hw r hr
    exact (hb.right w hw _ (scaled_ball ht hr)).comp
      (f := fun z => (t:ℂ)*z) (analyticAt_const.mul analyticAt_id)

private theorem joint_scale (hb : Regular U (ball (0:ℂ) 1) B)
    {a : ℝ → ℝ} (ha : Continuous a) (hm : MapsTo a (Icc 0 1) (Icc 0 1)) :
    ContinuousOn (fun p : (ℂ × ℂ) × ℝ => B p.1.1 ((a p.2:ℂ)*p.1.2))
      ((U ×ˢ ball (0:ℂ) 1) ×ˢ Icc (0:ℝ) 1) :=
  hb.continuous.comp (f := fun p : (ℂ × ℂ) × ℝ => (p.1.1,(a p.2:ℂ)*p.1.2))
    (by fun_prop) (fun _ hp => ⟨hp.1.1,scaled_ball (hm hp.2) hp.1.2⟩)

/-- `lem:cal`. The convolution powers have the same parameter domain as B. -/
theorem Regular.conv (hB : Regular U (ball (0:ℂ) 1) B) (j : ℕ) :
    Regular U (ball (0:ℂ) 1) (fun w => Volterra.conv (B w) (j+1)) := by
  induction j with
  | zero => simpa only [zero_add, Volterra.conv_one] using hB
  | succ j ih =>
    have hs : MapsTo (fun t : ℝ => 1-t) (Icc 0 1) (Icc 0 1) :=
      fun _ ht => ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
    have h := regular_average (a := fun _ => (1:ℂ))
      (f := fun w r t => B w ((1-t:ℝ)*r) * Volterra.conv (B w) (j+1) (t*r))
      hB.first hB.second (integrableOn_const (by finiteness))
      ((joint_scale hB (by fun_prop) hs).mul (joint_scale ih continuous_id (mapsTo_id _)))
      (fun _ ht => (regular_scale hB (hs ht)).mul (regular_scale ih ht))
    have hi : Regular U (ball (0:ℂ) 1) (fun _ r => r) :=
      ⟨hB.first,hB.second,continuous_snd.continuousOn,fun _ _ _ _ => analyticAt_const,
        fun _ _ _ _ => analyticAt_id⟩
    have he (w : ℂ) : Volterra.conv (B w) (j+2) = fun r =>
        r * ∫ t in Ioo (0:ℝ) 1, (1:ℂ) *
          (B w ((1-t:ℝ)*r) * Volterra.conv (B w) (j+1) (t*r)) := by
      funext r
      simp only [one_mul, Volterra.conv_succ,integral_Ioc_eq_integral_Ioo]
    simp_rw [he]
    exact hi.mul h

/-- `lem:cal`. The inverse density is real on the real segment whenever
the local trial kernels are real there. -/
theorem inverseDensity_real (hR : 0 < R) (hB : Regular (ball (0:ℂ) R) (ball 0 1) B)
    (hre : ∀ᶠ w : ℝ in 𝓝 0, ∀ y ∈ Ico (0:ℝ) 1, (B w y).im = 0)
    {r : ℝ} (hr : r ∈ Ico (0:ℝ) 1) : (inverseDensity B r).im = 0 := by
  have hr' : (r:ℂ) ∈ ball (0:ℂ) 1 := by
    rw [mem_ball,dist_zero_right,Complex.norm_of_nonneg hr.1]
    exact hr.2
  rw [← Complex.conj_eq_iff_im, inverseDensity, Complex.conj_tsum]
  apply tsum_congr
  intro j
  have he := Singularity.coeff_real (F := fun w => Volterra.conv (B w) (j+1) r)
    (x := 0) ((hB.conv j).left _ hr' _ (by simp [hR]))
    (hre.mono (fun w hw => real_convolution hw j hr)) j
  rw [Complex.ofReal_zero] at he
  rw [map_div₀,Complex.conj_eq_iff_im.mpr he,map_add,map_natCast,map_one]

end CLRT.Laplace
