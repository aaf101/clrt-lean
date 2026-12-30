module

public import CLRT.ComparisonTableGeometry
import all CLRT.WeightedConcentrationKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The four uniform estimates in `eq:kernel-bounds`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff
namespace CLRT.Scale
open Metric

variable {k : ℕ} {A T D E C τ K m L : ℝ} {w c r : ℂ} {x : Alt}



private theorem table_large (x : Alt) (hτ : 0 < τ) (hA : 0 < A)
    (hR : 1/(2*τ) ≤ radius x/A) (hv : 1/4 ≤ angle x) :
    8*(A*radius x)/x.a^2 ≤ 64*τ := by
  rw [angle,div_pow, le_div_iff₀ (sq_pos_of_pos (radius_pos x))] at hv
  rw [div_le_div_iff₀ (by positivity) hA] at hR
  rw [div_le_iff₀ (sq_pos_of_pos x.ha)]
  linarith only [mul_le_mul_of_nonneg_left hv hτ.le,
    mul_le_mul_of_nonneg_right hR (radius_pos x).le]


private theorem table_small (x : Alt) (hτ : 0 < τ) (hm : 0 ≤ m) (hA : 0 < A)
    (hR : 1/(2*τ) ≤ radius x/A) (hv : angle x < 1/4) :
    -(m*x.b^2*τ/8)/2 ≤ -(1/(128*τ))*(m*A^2) := by
  rw [angle,div_pow, div_lt_iff₀ (sq_pos_of_pos (radius_pos x))] at hv
  rw [div_le_div_iff₀ (by positivity) hA] at hR
  have hs := pow_le_pow_left₀ (show 0 ≤ 1*A by positivity) hR 2
  have he : A^2 ≤ 8*τ^2*x.b^2 := by
    have hr := radius_sq x
    linarith only [hs,mul_le_mul_of_nonneg_left
      (show radius x^2 ≤ 2*x.b^2 by linarith [sq_nonneg x.b]) (sq_nonneg τ)]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left he hm]


private theorem table_coeff (hτ : 0 < τ) (hm : 0 ≤ m) (hK : 0 ≤ K)
    (hw : ‖w-m‖ ≤ m/4) :
    A^2*‖w‖ + (16/τ)*((m*A^2)^2 + 2*K*(m*A^2)) ≤
      (2+(16/τ)*(1+2*K)) * (m*A^2+(m*A^2)^2) := by
  have hh : ‖w‖ ≤ 2*m := by
    have h := norm_add_le (w-m) (m:ℂ)
    rw [sub_add_cancel, Complex.norm_real, Real.norm_of_nonneg hm] at h
    linarith
  generalize he : 16/τ = v
  have hv : 0 ≤ v := he ▸ (by positivity : 0 ≤ 16/τ)
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg A),
    mul_nonneg hv (mul_nonneg hm (sq_nonneg A)),
    mul_nonneg hv (mul_nonneg hK (sq_nonneg (m*A^2))), sq_nonneg (m*A^2)]



theorem table_centered (i : Fin k) (hτ : 0 < τ) (hK : 0 ≤ K) :
    ∀ᶠ A : ℝ in atTop, ∀ x : Alt, radius x/A ∈ Icc (1/(2*τ)) (2/τ) →
    ∀ m : ℝ, 0 ≤ m → m ≤ 1 → ∀ w c r : ℂ, ‖w-m‖ ≤ m/4 → ‖c‖ ≤ K → r^2 = w*c →
      let L := m*A^2
      (1/4 ≤ angle x → ‖J i A w c r x‖ ≤
        64*τ*Real.exp (9*K/τ) * Real.exp (-(τ/16)*m*x.b^2)) ∧
      (angle x < 1/4 → ‖J i A w c r x‖ ≤
        ((2+16/τ*(1+2*K))*Real.exp (9*K/τ))*(L+L^2)*Real.exp (-(1/(128*τ))*L)) := by
  obtain ⟨T₀,hT₀⟩ := eventually_atTop.1 (table_taylor i)
  have ht : Tendsto (fun A : ℝ => A^2/(2*τ)) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).atTop_div_const (by positivity)
  filter_upwards [ht.eventually (eventually_ge_atTop T₀),
    eventually_gt_atTop (0:ℝ)] with A hT hA
  intro x hR m hm hm' w c r hw hc hr L
  have hT' : T₀ ≤ A * radius x := by
    have hu := (div_le_div_iff₀ (by positivity) hA).mp hR.1
    exact hT.trans ((div_le_iff₀ (by positivity)).mpr
      (by linarith only [mul_le_mul_of_nonneg_left hu hA.le]))
  obtain ⟨hD,hy,hb⟩ := table_geometry x hm hm' hw hc hr hA hτ hR.2
  have hh := hT₀ _ hT' (m*x.b^2*τ/8) (9*K/τ) (by positivity) hD (by positivity)
    A x w c r _ rfl hy hb
  constructor
  · intro hv
    refine hh.1.trans ((mul_le_mul_of_nonneg_right (table_large x hτ hA hR.1 hv)
      (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)).trans_eq ?_)
    rw [show -(m*x.b^2*τ/8)/2 = -(τ/16)*m*x.b^2 by ring]
    ring
  · intro hv
    refine hh.2.trans ?_
    have h := table_coeff (A:=A) hτ hm hK hw
    have hd := Real.exp_le_exp.mpr (table_small x hτ hm hA hR.1 hv)
    refine (mul_le_mul h (mul_le_mul_of_nonneg_left hd (Real.exp_pos _).le)
      (by positivity) (by positivity)).trans_eq ?_
    unfold L
    ring



private theorem table_absorb {a : ℝ} (ha : 0 < a) (hL : 0 ≤ L) :
    (L+L^2)*Real.exp (-(2*a)*L) ≤ (1/a+2/a^2)*Real.exp (-a*L) := by
  have h := Real.quadratic_le_exp_of_nonneg (mul_nonneg ha.le hL)
  have h₁ : L ≤ 1/a * Real.exp (a*L) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]
    linarith only [h,sq_nonneg (a*L)]
  have h₂ : L^2 ≤ 2/a^2 * Real.exp (a*L) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos ha)]
    linarith only [h,mul_nonneg ha.le hL]
  refine (mul_le_mul_of_nonneg_right (add_le_add h₁ h₂) (Real.exp_pos _).le).trans_eq ?_
  rw [← add_mul,mul_assoc,← Real.exp_add,show a*L+-(2*a)*L = -a*L by ring]

/- Both columns use the same constants, including for complex c. The
real column allows the whole interval [0,1]. -/

theorem J_table (i : Fin k) (hτ : 0 < τ) (hK : 0 ≤ K) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioc (0:ℝ) 1) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧
    ∀ᶠ A : ℝ in atTop, ∀ x : Alt, radius x/A ∈ Icc (1/(2*τ)) (2/τ) →
      ∀ c : ℂ, ‖c‖ ≤ K →
      (∀ w r : ℂ, ‖w-w₀‖ ≤ w₀/4 → r^2 = w*c →
        (1/4 ≤ angle x → ‖J i A w c r x‖ ≤ C*Real.exp (-γ*x.b^2)) ∧
        (angle x < 1/4 → ‖J i A w c r x‖ ≤ C*Real.exp (-γ*A^2))) ∧
      (∀ w ∈ Icc (0:ℝ) 1, ∀ r : ℂ, r^2 = ↑w*c →
        (1/4 ≤ angle x → ‖J i A w c r x‖ ≤ C*Real.exp (-γ*w*x.b^2)) ∧
        (angle x < 1/4 → ‖J i A w c r x‖ ≤
          C*(w*A^2+(w*A^2)^2)*Real.exp (-γ*(w*A^2)))) := by
  let d := τ/16
  let a := (1/(128*τ))/2
  let U := 64*τ*Real.exp (9*K/τ)
  let V := (2+16/τ*(1+2*K))*Real.exp (9*K/τ)
  let C := max U (max V (V*(1/a+2/a^2)))
  let γ := min (d*w₀) (a*w₀)
  have ha : 0 < a := by unfold a; positivity
  have hd : 0 < d := by unfold d; positivity
  have hV : 0 < V := by unfold V; positivity
  have hU : 0 < U := by unfold U; positivity
  have hUC : U ≤ C := le_max_left _ _
  have hVC : V ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC : 0 < C := hU.trans_le hUC
  have hg : 0 < γ := lt_min (mul_pos hd hw₀.1) (mul_pos ha hw₀.1)
  have hgd : γ ≤ d*w₀ := min_le_left _ _
  have hga : γ ≤ a*w₀ := min_le_right _ _
  refine ⟨C,γ,hC,hg,?_⟩
  filter_upwards [table_centered i hτ hK] with A h
  intro x hx c hc
  constructor
  · intro w r hw hr
    have hF := h x hx w₀ hw₀.1.le hw₀.2 w c r hw hc hr
    constructor
    · intro hv
      refine (hF.1 hv).trans (mul_le_mul hUC (Real.exp_le_exp.mpr ?_)
        (Real.exp_pos _).le hC.le)
      exact mul_le_mul_of_nonneg_right (by rw [neg_mul]; exact neg_le_neg hgd) (sq_nonneg _)
    · intro hv
      have hu := table_absorb ha (mul_nonneg hw₀.1.le (sq_nonneg A))
      rw [show 2*a = 1/(128*τ) by unfold a; ring] at hu
      have hb := hF.2 hv
      rw [mul_assoc] at hb
      refine hb.trans ((mul_le_mul_of_nonneg_left hu hV.le).trans ?_)
      rw [← mul_assoc]
      refine mul_le_mul ((le_max_right _ _).trans (le_max_right _ _))
        (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hC.le
      rw [← mul_assoc,neg_mul]
      exact mul_le_mul_of_nonneg_right (neg_le_neg hga) (sq_nonneg _)
  · intro w hw r hr
    have hF := h x hx w hw.1 hw.2 w c r
      (by rw [sub_self,norm_zero]; exact div_nonneg hw.1 (by norm_num)) hc hr
    constructor
    · intro hv
      have h₀ := hgd.trans (mul_le_of_le_one_right hd.le hw₀.2)
      refine (hF.1 hv).trans (mul_le_mul hUC (Real.exp_le_exp.mpr ?_)
        (Real.exp_pos _).le hC.le)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (neg_le_neg h₀) hw.1) (sq_nonneg _)
    · intro hv
      have h₀ := hga.trans (mul_le_of_le_one_right ha.le hw₀.2)
      have h₁ : γ ≤ 1/(128*τ) := h₀.trans (by unfold a at *; linarith only [ha])
      have h₂ := mul_nonneg hw.1 (sq_nonneg A)
      exact (hF.2 hv).trans (mul_le_mul (mul_le_mul_of_nonneg_right hVC (by positivity))
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h₁) h₂))
        (Real.exp_pos _).le (by positivity))

end CLRT.Scale

