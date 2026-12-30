module

public import CLRT.ComparisonTableSphere
import all CLRT.WeightedConcentrationKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Segment geometry and absorption of the cross term in `eq:kernel-bounds`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff
namespace CLRT.Scale
open Metric

variable {k : ℕ} {A T D E C τ K m L : ℝ} {w c r : ℂ} {x : Alt}



private theorem cluster_norm (hm : 0 ≤ m) (hm' : m ≤ 1) (hw : ‖w-m‖ ≤ m/4) :
    ‖w‖ ≤ 2*m ∧ ‖1-w‖ ≤ 1-3*m/4 := by
  constructor
  · have h := norm_add_le (w-m) (m:ℂ)
    rw [sub_add_cancel, Complex.norm_real, Real.norm_of_nonneg hm] at h
    linarith
  · have h := norm_sub_le ((1:ℂ)-m) (w-m)
    rw [sub_sub_sub_cancel_right, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hm'), Complex.ofReal_one] at h
    linarith


private theorem cluster_sq (hm : 0 ≤ m) (hw : ‖w‖ ≤ 2*m) (hc : ‖c‖ ≤ K)
    (hr : r^2 = w*c) : ‖r‖^2 ≤ 2*m*K := by
  rw [← norm_pow, hr, norm_mul]
  exact mul_le_mul hw hc (norm_nonneg c) (by positivity)


private theorem cross_bound (x : Alt) (hr : ‖r‖^2 ≤ 2*m*K) (hm' : 0 ≤ m) (hk : 0 ≤ K) :
    2*x.a*x.b*A*‖r‖ ≤ m*A^2*x.b^2/4 + 8*K*x.a^2 := by
  by_cases hm : 0 < m
  · apply (mul_le_mul_iff_right₀ hm).mp
    linarith only [sq_nonneg (m*A*x.b - 4*x.a*‖r‖),
      mul_le_mul_of_nonneg_left hr (sq_nonneg x.a)]
  · have hz := le_antisymm (le_of_not_gt hm) hm'
    rw [hz, mul_zero, zero_mul] at hr
    have hr' : ‖r‖ = 0 := by nlinarith
    rw [hz, hr']
    simp only [zero_mul,mul_zero,zero_div,zero_add]
    positivity



private theorem profile_zero (x : Alt) (hw : ‖1-w‖ ≤ 1-3*m/4)
    (hm : 0 ≤ m) (hc : ‖c‖ ≤ K) :
    ‖Yzero A w c x‖ ≤ (A*radius x)^2 - m*A^2*radius x^2/2 + 9*K*radius x^2 := by
  have hk := (norm_nonneg c).trans hc
  unfold Yzero
  apply (norm_sub_le _ _).trans
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hr : x.b^2 ≤ radius x^2 := by rw [radius_sq]; linarith [sq_nonneg x.a]
  linarith only [mul_le_mul_of_nonneg_right hw (mul_nonneg (sq_nonneg A) (sq_nonneg (radius x))),
    mul_nonneg hm (mul_nonneg (sq_nonneg A) (sq_nonneg (radius x))),
    mul_nonneg hk (sq_nonneg (radius x)),
    mul_le_mul_of_nonneg_left hr hk, mul_le_mul_of_nonneg_right hc (sq_nonneg x.b)]


private theorem profile_step (x : Alt) (hm : 0 ≤ m)
    (hw : ‖1-w‖ ≤ 1-3*m/4) (hc : ‖c‖ ≤ K)
    (hr : ‖r‖^2 ≤ 2*m*K) (hA : 0 < A) :
    ‖Yzero A w c x + x.a * step A w r x‖ ≤
      (A*radius x)^2 - m*A^2*x.b^2/2 + 9*K*radius x^2 := by
  have hk := (norm_nonneg c).trans hc
  rw [argument_eq]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_sub_le _ _) (le_refl _)).trans
  apply (add_le_add (add_le_add (norm_add_le _ _) (le_refl _)) (le_refl _)).trans
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg x.ha.le, abs_of_nonneg x.hb, abs_of_nonneg hA.le,
    Complex.norm_I, Complex.norm_ofNat, mul_one]
  rw [mul_pow, radius_sq]
  linarith only [cross_bound (A:=A) x hr hm hk, mul_nonneg hk (sq_nonneg x.a),
    mul_nonneg hk (sq_nonneg x.b), mul_le_mul_of_nonneg_right hc (sq_nonneg x.b),
    mul_le_mul_of_nonneg_right hw (mul_nonneg (sq_nonneg A) (sq_nonneg x.b))]


theorem table_segment (x : Alt) (hm : 0 ≤ m) (hm' : m ≤ 1)
    (hw : ‖w-m‖ ≤ m/4) (hc : ‖c‖ ≤ K)
    (hr : r^2 = w*c) (hA : 0 < A) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    ‖Yzero A w c x + s * (x.a:ℂ) * step A w r x‖ ≤
      (A*radius x)^2 * (1 - m * (1-s + s*(1-angle x))/2 + 9*K/A^2) := by
  obtain ⟨hw₁,hw₂⟩ := cluster_norm hm hm' hw
  have hr₁ := profile_zero (A:=A) x hw₂ hm hc
  have hr₂ := profile_step x hm hw₂ hc (cluster_sq hm hw₁ hc hr) hA
  have he : Yzero A w c x + s * (x.a:ℂ) * step A w r x =
      (↑(1-s:ℝ):ℂ)* Yzero A w c x + s * (Yzero A w c x + x.a * step A w r x) := by
    push_cast
    ring
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr hs.2),Real.norm_of_nonneg hs.1]
  refine (add_le_add (mul_le_mul_of_nonneg_left hr₁ (sub_nonneg.mpr hs.2))
    (mul_le_mul_of_nonneg_left hr₂ hs.1)).trans_eq ?_
  have hv : x.b^2 = radius x^2 - x.a^2 := by rw [radius_sq];ring
  rw [hv,angle]
  have hR := radius_pos x
  field_simp
  ring



theorem table_segment_sqrt (x : Alt) (hm : 0 ≤ m) (hm' : m ≤ 1)
    (hw : ‖w-m‖ ≤ m/4) (hc : ‖c‖ ≤ K)
    (hr : r^2 = w*c) (hA : 0 < A) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    let y := Yzero A w c x + s * (x.a:ℂ) * step A w r x
    (Complex.sqrt y).re ≤
      A * radius x * (1 - m * (1-s + s*(1-angle x))/4 + 9*K/(2*A^2)) := by
  intro y
  have h := table_segment x hm hm' hw hc hr hA hs
  have hsq : (Complex.sqrt y)^2 = y := by
    rw [Complex.sqrt, ← Complex.cpow_mul_nat]
    norm_num
  have hu : ‖Complex.sqrt y‖^2 ≤
      (A*radius x)^2 * (1 - m * (1-s + s*(1-angle x))/2 + 9*K/A^2) := by
    rw [← norm_pow,hsq]
    exact h
  have ht := mul_pos hA (radius_pos x)
  refine (Complex.re_le_norm _).trans ((mul_le_mul_iff_right₀ ht).mp ?_)
  rw [show 9*K/(2*A^2) = (9*K/A^2)/2 by ring]
  linarith only [hu,sq_nonneg (‖Complex.sqrt y‖ - A*radius x)]


private theorem step_size (x : Alt) (hm : 0 ≤ m) (hw : ‖w‖ ≤ 2*m) (hK : 0 ≤ K)
    (hr : ‖r‖^2 ≤ 2*m*K) (hA : 0 < A) (hR : radius x/A ≤ 2/τ) :
    ‖step A w r x‖^2 / (A*radius x) ≤ (16/τ) * ((m*A^2)^2 + 2*K*(m*A^2)) := by
  have ha := x.ha
  have hb := x.hb
  have ht := mul_pos hA (radius_pos x)
  have hu : ‖step A w r x‖ ≤ x.a*A^2*(2*m) + 2*x.b*A*‖r‖ := by
    unfold step
    apply (norm_add_le _ _).trans
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha,
      abs_of_nonneg hb, abs_of_pos hA, Complex.norm_I, Complex.norm_ofNat, mul_one]
    exact add_le_add (mul_le_mul_of_nonneg_left hw (by positivity)) le_rfl
  have h₁ : ‖step A w r x‖^2 ≤ 8*(radius x)^2*((m*A^2)^2 + 2*K*(m*A^2)) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans ?_
    rw [radius_sq]
    linarith only [sq_nonneg (x.a*A^2*(2*m) - 2*x.b*A*‖r‖),
      mul_le_mul_of_nonneg_left hr (mul_nonneg (sq_nonneg x.b) (sq_nonneg A)),
      mul_nonneg (sq_nonneg x.a) (mul_nonneg hK (mul_nonneg hm (sq_nonneg A))),
      mul_nonneg (sq_nonneg x.b) (sq_nonneg (m*A^2))]
  refine (div_le_div_of_nonneg_right h₁ ht.le).trans ?_
  calc
    _ = 8*(radius x/A)*((m*A^2)^2 + 2*K*(m*A^2)) := by
      have := radius_pos x
      field_simp
    _ ≤ 8*(2/τ)*((m*A^2)^2 + 2*K*(m*A^2)) := by gcongr
    _ = _ := by ring



theorem table_geometry (x : Alt) (hm : 0 ≤ m) (hm' : m ≤ 1)
    (hw : ‖w-m‖ ≤ m/4) (hc : ‖c‖ ≤ K)
    (hr : r^2 = w*c) (hA : 0 < A) (hτ : 0 < τ) (hR : radius x/A ≤ 2/τ) :
    let T := A * radius x
    let D := m*x.b^2*τ/8
    let E := 9*K/τ
    let L := m*A^2
    D ≤ T/2 ∧
    ‖Yzero A w c x‖ ≤ (T-D+E)^2 ∧
    ∀ u ∈ ({r,-r} : Set ℂ), ‖Yzero A w c x + x.a*step A w u x‖ ≤ (T-D+E)^2 ∧
       ‖step A w u x‖^2 / T ≤ (16/τ)*(L^2 + 2*K*L) := by
  intro T D E L
  obtain ⟨hw₁,hw₂⟩ := cluster_norm hm hm' hw
  have hk := (norm_nonneg c).trans hc
  have hp := radius_pos x
  have ht := mul_pos hA hp
  have hb : x.b^2 ≤ radius x^2 := by rw [radius_sq];linarith [sq_nonneg x.a]
  have hs : radius x*τ ≤ 2*A := (div_le_div_iff₀ hA hτ).mp hR
  have h₁ : D ≤ T/2 := by
    unfold D T
    linarith only [ht,mul_le_mul_of_nonneg_left hs hp.le,
      mul_le_mul_of_nonneg_right hb hτ.le,
      mul_le_mul_of_nonneg_right hm' (mul_nonneg (sq_nonneg x.b) hτ.le)]
  have h₂ : T^2-m*A^2*x.b^2/2+9*K*radius x^2 ≤ (T-D+E)^2 := by
    have he : 9*K*radius x^2 ≤ 2*T*E := by
      unfold T E
      rw [← mul_div_assoc, le_div_iff₀ hτ]
      linarith only [mul_le_mul_of_nonneg_left hs (mul_nonneg hk hp.le)]
    have hd : 2*T*D ≤ m*A^2*x.b^2/2 := by
      unfold T D
      linarith only [mul_le_mul_of_nonneg_left hs
        (mul_nonneg hm (mul_nonneg hA.le (sq_nonneg x.b)))]
    linarith only [hd,he,sq_nonneg (E-D)]
  refine ⟨h₁, (profile_zero x hw₂ hm hc).trans (le_trans ?_ h₂), ?_⟩
  · unfold T
    linarith only [mul_le_mul_of_nonneg_left hb (mul_nonneg hm (sq_nonneg A))]
  · intro u hu
    have hu' : u^2 = w*c := by
      rcases hu with hu|hu
      · rw [hu, hr]
      · rw [show u = -r from hu,neg_sq,hr]
    have hu₂ := cluster_sq hm hw₁ hc hu'
    exact ⟨(profile_step x hm hw₂ hc hu₂ hA).trans h₂, step_size x hm hw₁ hk hu₂ hA hR⟩

end CLRT.Scale

