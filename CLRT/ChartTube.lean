module

public import CLRT.ChartQuadric
public import CLRT.Continuity
public import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Growth on multivariate tubes in `eq:complex`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Metric
namespace CLRT.Chart
open DirectionUpper Rates Upper FirstOrder
variable {k n : ℕ}

/-- Tube control used for the Fourier argument following `eq:complex`. -/
structure Tube (g : (Fin n → ℂ) → ℂ) (A C d B : ℝ) : Prop where
  entire : ∀ z : ℂ → Fin n → ℂ, Differentiable ℂ z → Differentiable ℂ (fun t => g (z t))
  meas : Measurable g
  cont : Continuous (fun x : Fin n → ℝ => g (fun i => (x i:ℂ)))
  growth : ∀ z, colSq (imCol z) ≤ (d*B)^2 →
    ‖g z‖ ≤ A * Real.exp (C * colSq (imCol z))

def scaled (H : Vec (n+1) ≃ₗᵢ[ℝ] Vec (n+1)) (B : ℝ) (z : Fin n → ℂ) :=
  point H (fun i => z i / (B:ℂ))

def realChart (H : Vec (n+1) ≃ₗᵢ[ℝ] Vec (n+1)) (B : ℝ) (x : Fin n → ℝ) :=
  reCol (scaled H B fun i => (x i : ℂ))

theorem scaled_cont (H : Vec (n+1) ≃ₗᵢ[ℝ] Vec (n+1)) (B : ℝ) :
    Continuous (scaled H B) :=
  (point_cont H).comp (show Continuous (fun z : Fin n → ℂ => fun i => z i / (B:ℂ))
    by fun_prop)

theorem realChart_cont (H : Vec (n+1) ≃ₗᵢ[ℝ] Vec (n+1)) (B : ℝ) :
    Continuous (realChart H B) := by
  have h := scaled_cont H B
  unfold realChart reCol
  fun_prop

private theorem scaled_im (H : Vec (n+1) ≃ₗᵢ[ℝ] Vec (n+1)) (B : ℝ) (x : Fin n → ℝ) :
    imCol (scaled H B fun i => (x i:ℂ)) = 0 := by
  rw [← colSq_eq_zero]
  refine le_antisymm ((point_spread H ?_).trans ?_) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · intro i
    simp [← Complex.ofReal_div]
  · simp [imCol, colSq, ← Complex.ofReal_div]

theorem realChart_unit (H : Vec (n+1) ≃ₗᵢ[ℝ] Vec (n+1)) (B : ℝ) (x : Fin n → ℝ) :
    colSq (realChart H B x) = 1 := by
  have he : colSq (realChart H B x) = 1 + colSq (imCol (scaled H B fun i => (x i:ℂ))) :=
    (point_split H _).1
  simpa [scaled_im,colSq] using he

def gain (H : Vec (n+1) ≃ₗᵢ[ℝ] Vec (n+1)) (ψ φ : Test (Columns (n+1)))
    (a B : ℝ) (z : Fin n → ℂ) :=
  extension ψ φ a B (scaled H B z)

theorem gain_real (H : Vec (n+1) ≃ₗᵢ[ℝ] Vec (n+1)) (ψ φ : Test (Columns (n+1)))
    (a B : ℝ) (x : Fin n → ℝ) : gain H ψ φ a B (fun i => (x i:ℂ)) =
      (pairGain ψ φ a B (realChart H B x) : ℂ) := by
  rw [gain,← extension_real]
  apply congrArg (extension ψ φ a B)
  funext i
  exact Complex.ext rfl ((congrFun (scaled_im H B x) i).trans (Complex.ofReal_im _).symm)

theorem paired_cont (ψ φ : Test (Columns k)) (a B : ℝ) :
    Continuous (pairGain ψ φ a B) := by
  have hc (r : ℝ) : Continuous (fun v : Fin k → ℝ => (r • v,B • v)) := by fun_prop
  have hg (r : ℝ) := ((continuous_power ψ).sub (continuous_power φ)).comp (hc r)
  exact ((hg a).add (hg (-a))).div_const _

private theorem gain_cont (H : Vec (n+1) ≃ₗᵢ[ℝ] Vec (n+1)) (ψ φ : Test (Columns (n+1)))
    (a B : ℝ) : Continuous (fun x : Fin n → ℝ => gain H ψ φ a B (fun i => (x i:ℂ))) := by
  simp_rw [gain_real]
  exact Complex.continuous_ofReal.comp ((paired_cont ψ φ a B).comp (realChart_cont H B))


private theorem scale_height {C B R x : ℝ} (hC : 1 ≤ C) (hB : 4 ≤ B) (hr : B ≤ R)
    (hR : R^2 ≤ 2*B^2) (hx : 0 ≤ x) (hd : x ≤ (1/(4*C)*B)^2) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1/2 ∧ 1 ≤ R*s ∧ C*(B⁻¹^2*x) ≤ s^2 ∧
      3*(R*s)^2 ≤ 6 + 6*C*x := by
  let s := Real.sqrt (1+C*x) / B
  have h₀ : 0 < B := by linarith
  have h₁ : 0 < C := by linarith
  have hs : s^2 = (1+C*x)/B^2 := by
    rw [show s = _ from rfl, div_pow,Real.sq_sqrt (by positivity)]
  have hs' : 0 ≤ s := by unfold s; positivity
  have hh : C*x ≤ B^2/16 := by
    refine (mul_le_mul_of_nonneg_left hd h₁.le).trans ?_
    field_simp
    linarith
  refine ⟨s,hs',?_,?_,?_,?_⟩
  · apply le_of_sq_le_sq _ (by norm_num)
    rw [hs,div_le_iff₀ (by positivity)]
    nlinarith
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hr hs')
    unfold s
    rw [mul_div_cancel₀ _ h₀.ne']
    exact Real.one_le_sqrt.mpr (by nlinarith)
  · rw [hs,inv_pow,← mul_assoc,mul_right_comm,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · rw [mul_pow,hs]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hR
      (show 0 ≤ (1+C*x)/B^2 by positivity)) (by norm_num : (0:ℝ)≤3)).trans ?_
    field_simp
    linarith


private theorem spread_scaled {B : ℝ} (hB : 4 ≤ B) (H : Vec (n+1) ≃ₗᵢ[ℝ] Vec (n+1))
    {z : Fin n → ℂ} (hz : colSq (imCol z) ≤ (1/(4*2^(n+1))*B)^2) :
    colSq (imCol (scaled H B z)) ≤ 2^(n+1) * (B⁻¹ ^ 2 * colSq (imCol z)) := by
  have h₀ : 0 < B := by linarith
  have hc : (1:ℝ) ≤ 2^(n+1) := one_le_pow₀ (by norm_num)
  have he : imCol (fun i => z i / (B:ℂ)) = B⁻¹ • imCol z := by
    ext i
    change (z i / (B:ℂ)).im = B⁻¹ * (z i).im
    rw [Complex.div_ofReal_im,div_eq_inv_mul]
  rw [← colSq_smul,← he]
  apply point_spread
  intro i
  have hi : |(z i).im| ≤ 1/(4*2^(n+1))*B := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    exact (Finset.single_le_sum (f:=fun j => (z j).im ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ _)).trans hz
  rw [Complex.div_ofReal_im,abs_div,abs_of_pos h₀,div_le_iff₀ h₀]
  exact hi.trans (mul_le_mul_of_nonneg_right (by rw [div_le_iff₀ (by positivity)]; linarith) h₀.le)


/-- `eq:complex` with the full product of scaled rotations. The constants
are uniform over directions, over weak improvements, and over |a| ≤ B. -/
theorem gain_tube (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) :
    ∃ A C d : ℝ, 0<A ∧ 0<C ∧ 0<d ∧
      ∀ X ψ, feasible X n hα ψ → ∀ (a B : ℝ), 4 ≤ B → a^2 ≤ B^2 →
      ∀ H : Vec (n+2) ≃ₗᵢ[ℝ] Vec (n+2),
        Tube (gain H ψ (clrtLevel n hα).1 a B) (A/B^2) C d B := by
  obtain ⟨A,hA,hf⟩ := pair_strip n hα
  let c : ℝ := 2^(n+1+1)
  have hc : 1 ≤ c := one_le_pow₀ (by norm_num)
  have hcp : 0 < c := zero_lt_one.trans_le hc
  refine ⟨A*Real.exp 6,6*c,1/(4*c),by positivity,by positivity,by positivity,?_⟩
  intro X ψ hψ a B hB hab H
  let φ := (clrtLevel n hα).1
  refine ⟨fun z hz => extension_entire ψ φ a B (point_entire H
    (differentiable_pi.mpr fun i => (differentiable_pi.mp hz i).div_const _)),
    (extension_meas ψ φ a B).comp (scaled_cont H B).measurable,gain_cont H ψ φ a B,?_⟩
  intro z hz
  let R := Real.sqrt (a^2+B^2)
  have he : a^2+B^2 = R^2 := (Real.sq_sqrt (by positivity)).symm
  have hr : B ≤ R := le_of_sq_le_sq (by linarith [sq_nonneg a]) (Real.sqrt_nonneg _)
  have h₀ : 0 < B := by linarith
  have h₁ : 0 < R := h₀.trans_le hr
  obtain ⟨s,hs,hs',hrs,hu,ht⟩ := scale_height hc hB hr (by linarith)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) hz
  have hb := hf X ψ hψ R a B s (by linarith) he hab hs' hrs
  obtain ⟨h₁',h₂'⟩ := point_split H (fun i => z i / (B:ℂ))
  refine (circle_transport hb h₁' h₂' hs ((spread_scaled hB H hz).trans hu)).trans ?_
  refine (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr ht) hA.le) (sq_pos_of_pos h₀)
    (pow_le_pow_left₀ h₀.le hr 2)).trans_eq ?_
  rw [Real.exp_add]
  unfold colSq
  ring

end CLRT.Chart
