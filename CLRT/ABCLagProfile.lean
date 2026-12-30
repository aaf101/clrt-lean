module

public import CLRT.ABCLagBounds
public import CLRT.ABCLagUniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exponential phases of the two lag integrals in `eq:ABC`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology CLRT.Volterra
namespace CLRT.ABC.Lag

variable {V U : Set ℂ} {s F : ℂ → ℂ} {w : ℂ → ℕ → ℝ → ℂ}
  {c L ν ε D v x : ℝ} {f G : ℂ → ℂ} {R : ℂ → ℝ → ℂ}

/-- Both phases decay away from the endpoint inside this neighborhood. -/
def region (D : ℝ) := {z : ℂ | D < z.re ∧ z.im^2 < z.re*(z.re-D)}

theorem region_open (D : ℝ) : IsOpen (region D) :=
  (isOpen_lt (continuous_const (y := D)) Complex.continuous_re).inter
    (isOpen_lt (Complex.continuous_im.pow 2) (Complex.continuous_re.mul (Complex.continuous_re.sub continuous_const)))

theorem scales_region (hd : D < 1) : scales L ⊆ region D := by
  rintro _ ⟨t,ht,rfl⟩
  have hp := hd.trans_le ht.1
  exact ⟨hp,by simpa only [Complex.ofReal_im,Complex.ofReal_re,zero_pow (by decide : 2 ≠ 0)]
    using mul_pos (zero_lt_one.trans_le ht.1) (sub_pos.mpr hp)⟩

structure Profile (D : ℝ) (f G : ℂ → ℂ) (R : ℂ → ℝ → ℂ) : Prop where
  phase : AnalyticOnNhd ℂ f {z | 0 < z.re}
  prefactor : AnalyticOnNhd ℂ G {z | 0 < z.re}
  positive : ∀ t : ℝ, 0 < t → 0 < (G t).re ∧ (G t).im = 0
  rate : ContinuousOn (Function.uncurry R) (region D ×ˢ Icc 0 D)
  decay : ∀ z ∈ region D, ∀ ξ ∈ Icc (0:ℝ) D, 0 < (R z ξ).re
  real : ∀ t : ℝ, (t:ℂ) ∈ region D → ∀ ξ ∈ Icc (0:ℝ) D, (R t ξ).im = 0
  change : ∀ z ∈ region D, ∀ ξ ∈ Icc (0:ℝ) D, f (z-ξ) - f z = -(R z ξ * ξ)

theorem loss_profile (D : ℝ) (i : ℕ) : Profile D id (fun z => z^i) (fun _ _ => 1) where
  phase _ _ := analyticAt_id
  prefactor _ _ := analyticAt_id.pow i
  positive t ht := by rw [← Complex.ofReal_pow]; exact ⟨pow_pos ht i,rfl⟩
  rate := continuousOn_const
  decay _ _ _ _ := zero_lt_one
  real _ _ _ _ := rfl
  change z _ ξ _ := by simp

private theorem prod_pos {z : ℂ} {ξ : ℝ} (hz : z ∈ region D) (hξ : ξ ∈ Icc (0:ℝ) D) :
    0 < (z * (z-ξ)).re := by
  rw [Complex.mul_re,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
    sub_zero, ← sq,sub_pos]
  exact hz.2.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub_left hξ.2 _)
    ((hξ.1.trans hξ.2).trans hz.1.le))

private theorem prod_ne {z : ℂ} {ξ : ℝ} (hz : z ∈ region D) (hξ : ξ ∈ Icc (0:ℝ) D) :
    z * (z-ξ) ≠ 0 := by
  intro he
  have h := prod_pos hz hξ
  simp [he] at h

theorem gain_profile (D : ℝ) (k : ℕ) :
    Profile D (fun z => 1-1/z) (fun z => (2 * (Real.pi:ℂ) * z)^(-((k:ℂ)/2)))
      (fun z ξ => (z*(z-ξ))⁻¹) where
  phase := phase_H_analytic
  prefactor := prefactor_H_analytic k
  positive t ht := by
    have he : (2 * (Real.pi:ℂ) * t)^(-((k:ℂ)/2)) =
        ↑((2*Real.pi*t)^(-((k:ℝ)/2)) : ℝ) := by
      rw [Complex.ofReal_cpow (by positivity)]
      push_cast
      rfl
    rw [he,Complex.ofReal_re,Complex.ofReal_im]
    exact ⟨by positivity,rfl⟩
  rate := by
    change ContinuousOn (fun p : ℂ × ℝ => (p.1 * (p.1-p.2))⁻¹) _
    exact ContinuousOn.inv₀ (by fun_prop) (fun _ hp => prod_ne hp.1 hp.2)
  decay z hz ξ hξ := by
    rw [Complex.inv_re]
    exact div_pos (prod_pos hz hξ) (Complex.normSq_pos.mpr (prod_ne hz hξ))
  real t _ ξ _ := by
    rw [← Complex.ofReal_sub,← Complex.ofReal_mul,← Complex.ofReal_inv,Complex.ofReal_im]
  change z hz ξ hξ := by
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp (prod_ne hz hξ)
    field_simp
    ring

theorem Profile.strip_core (h : Profile D f G R) {z : ℂ} (hz : z ∈ region D)
    (hd : 0 < D) (s : ℂ → ℂ) (w : ℂ → ℕ → ℝ → ℂ) (ν P x : ℝ) :
    strip f (fun y => lag s w ν D f G y P x) ν P z =
      core D P (exponent ν z) (fun ξ => A s w z ξ x * G (z-ξ)) (R z) := by
  rw [strip,core,lag,mul_comm (Complex.exp _) _,mul_assoc,← intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr fun ξ hξ => ?_
  rw [uIcc_of_le hd.le] at hξ
  rw [mul_left_comm,← Complex.exp_add,Complex.ofReal_mul]
  have he : -f z * P + f (z-ξ) * P = -(R z ξ * ((P:ℂ)*ξ)) := by
    rw [show -f z * P + f (z-ξ) * P = (f (z-ξ) - f z) * P by ring, h.change z hz ξ hξ]
    ring
  rw [he]
  ring

open scoped ComplexConjugate

private theorem cpow_real {r : ℝ} (hr : 0 ≤ r) {a : ℂ} (ha : a.im = 0) :
    conj ((r:ℂ)^a) = (r:ℂ)^a := by
  have he := Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr ha)
  have hh := Complex.ofReal_cpow hr a.re
  rw [he] at hh
  rw [← hh,Complex.conj_ofReal]

theorem Profile.strip_real_lag (hh : Profile D f G R) (h : LagBranch V s c L)
    (hw : Solution V F s w c D ν ε) (hd : 0 < D)
    (hv : 0 < v) (he : v*(1+Real.exp ε)<1)
    {t : ℝ} (ht : (t:ℂ) ∈ V) (hr : (t:ℂ) ∈ region D)
    {P : ℝ} (hP : 0 < P) (hx : x ∈ Icc (0:ℝ) v) :
    (strip f (fun z => lag s w ν D f G z P x) ν P t).im = 0 := by
  rw [hh.strip_core hr hd,core,← Complex.conj_eq_iff_im,map_mul,
    cpow_real hP.le (exponent_real ν t),intervalIntegral.integral_of_le hd.le,← integral_conj]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun ξ hξ => ?_
  have hm := Ioc_subset_Icc_self hξ
  have hg :=
    Complex.conj_eq_iff_im.mpr (hh.positive (t-ξ) (sub_pos.mpr (hξ.2.trans_lt hr.1))).2
  rw [Complex.ofReal_sub] at hg
  have ha := Complex.conj_eq_iff_im.mpr (LagBranch.A_real h hw hv he ht hm hx)
  have hR := Complex.conj_eq_iff_im.mpr (hh.real t hr ξ hm)
  have hω : (exponent ν t-1).im = 0 := by rw [Complex.sub_im,exponent_real]; simp
  simp only [map_mul,cpow_real hξ.1.le hω,ha,hg,← Complex.exp_conj,map_neg,hR,Complex.conj_ofReal]

theorem Profile.strip_real (hh : Profile D f G R) (h : Branch V s c L)
    (hw : Solution V F s w c D ν ε) (hd : 0 < D)
    (hv : 0 < v) (he : v*(1+Real.exp ε)<1)
    {t : ℝ} (ht : (t:ℂ) ∈ V) (hr : (t:ℂ) ∈ region D)
    {P : ℝ} (hP : 0 < P) (hx : x ∈ Icc (0:ℝ) v) :
    (strip f (fun z => lag s w ν D f G z P x) ν P t).im = 0 :=
  Profile.strip_real_lag hh (Or.inl h) hw hd hv he ht hr hP hx

end CLRT.ABC.Lag
