module

public import CLRT.GainTailNormalize

/-! Transfer from the retained interval to discarded angles in `eq:tiny-angle`. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology CLRT.AngularMixture
namespace CLRT.ABC
variable {k n : ℕ} {C : Coordinates} {α : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}
  {ψ : Test (Columns (n+2))} {V : Set ℂ} {s f : ℂ → ℂ} {ν v b M N : ℝ}
  {K : ℂ → ℝ → ℝ → ℂ} {t ρ : ℝ}

variable {P u σ δ r Δ : ℝ}

/-- The endpoint terms and the error in the Taylor approximation use
different parts of the available exponential decay. -/
private theorem error_bound {m : ℕ} (hP : 0 ≤ P) (hm : ρ+2 ≤ δ*m/2)
    (he : Δ = Real.exp (-δ*P/2)) :
    Real.exp (ρ*P) * ((1+P)^(m+1)*Δ^m) ≤
      ((m+1).factorial:ℝ)*Real.exp 1 * Real.exp (-P) := by
  have hp : (1+P)^(m+1) ≤ ((m+1).factorial:ℝ)*Real.exp (1+P) := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp
      (Real.pow_div_factorial_le_exp _ (by positivity) _)
  rw [he,← Real.exp_natCast_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le)
    (Real.exp_pos _).le).trans ?_
  rw [mul_assoc ((m+1).factorial:ℝ) (Real.exp (1+P)), mul_left_comm,
    ← Real.exp_add,← Real.exp_add,mul_assoc,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hm hP]))
    (by positivity)

private theorem transfer_point {w g : ℝ} (hg : 0 ≤ g) (hw : w ∈ Icc Δ (2*Δ))
    (hP : 0 ≤ P) (hu : u ∈ Ioo (-1:ℝ) 0) (he : Δ = Real.exp (-δ*P/2))
    (hs : ρ-r ≤ δ*(1+2*σ-u)/2) :
    Real.exp (ρ*P)*Δ⁻¹^2*g ≤
      4*Real.exp (δ*(1+σ)*P) * (g/w*w^u*Real.exp (r*P)) := by
  have hΔ : 0 < Δ := he.symm ▸ Real.exp_pos _
  have hw' := hΔ.trans_le hw.1
  have hpow : w^(-u) ≤ 2*Real.exp (-δ*P/2 * (-u)) := by
    refine (Real.rpow_le_rpow hw'.le hw.2 (neg_nonneg.mpr hu.2.le)).trans ?_
    rw [Real.mul_rpow (by norm_num) hΔ.le,he,Real.exp_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show -u ≤ 1 by linarith [hu.1])
  have hbound : Real.exp (ρ*P)*Δ⁻¹^2*w*w^(-u) ≤
      4*Real.exp (δ*(1+σ)*P)*Real.exp (r*P) := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hw.2 (by positivity)) hpow
      (by positivity) (by positivity)).trans ?_
    rw [he,← Real.exp_neg,← Real.exp_natCast_mul]
    calc
      _ = 4*Real.exp (ρ*P + 2*(-(-δ*P/2)) + (-δ*P/2) + -δ*P/2*(-u)) := by
        simp only [Real.exp_add,Nat.cast_ofNat]
        ring
      _ ≤ _ := by
        rw [mul_assoc,← Real.exp_add]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right hs hP])
  have hb := mul_le_mul_of_nonneg_right hbound (show 0 ≤ g/w*w^u by positivity)
  rw [Real.rpow_neg hw'.le] at hb
  have hp : 0 < w^u := by positivity
  convert hb using 1
  · field_simp
  · ring

/-- The reference mass in the angular variable at a lower real parameter. -/
def refMass (τ φ : Test (Columns k)) (v u r : ℝ) (W : Fin k → ℝ) :=
  ∫ x in Ioc 0 v, ‖realGain τ φ u r (W,x)‖

private theorem transfer_integral {τ φ : Test (Columns k)} (W : Fin k → ℝ)
    (hn : ∀ x, 0 ≤ signedGain τ φ W x)
    (hi : IntegrableOn (fun x => realGain τ φ u r (W,x)) (Ioc 0 v))
    (hu : u ∈ Ioo (-1:ℝ) 0) (he : Δ = Real.exp (-δ*Q W/2))
    (hΔv : 2*Δ ≤ v) (hs : ρ-r ≤ δ*(1+2*σ-u)/2) :
    Real.exp (ρ*Q W)*Δ⁻¹^2*(∫ w in Δ..2*Δ, signedGain τ φ W w) ≤
      4*Real.exp (δ*(1+σ)*Q W) * refMass τ φ v u r W := by
  have hΔ : 0 < Δ := he.symm ▸ Real.exp_pos _
  have hsub : Ioc Δ (2*Δ) ⊆ Ioc 0 v := Ioc_subset_Ioc hΔ.le hΔv
  have hall := setIntegral_mono_set hi.norm (ae_of_all _ fun _ => norm_nonneg _)
    (ae_of_all _ fun _ => @hsub _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hall (by positivity))
  rw [intervalIntegral.integral_of_le (by linarith : Δ ≤ 2*Δ),
    ← integral_const_mul,← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun x =>
    mul_nonneg (by positivity) (hn x)) ((IntegrableOn.mono_set hi.norm hsub).const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
  exact (transfer_point (hn w) (Ioc_subset_Icc_self hw) (Q_nonneg W) hu he hs).trans
    (mul_le_mul_of_nonneg_left (Real.le_norm_self _) (by positivity))

theorem mass_nonneg (τ φ : Test (Columns k)) (v u r : ℝ) (W : Fin k → ℝ) :
    0 ≤ refMass τ φ v u r W := integral_nonneg fun _ => norm_nonneg _

theorem mass_measurable (τ φ : Test (Columns k)) (v u r : ℝ) :
    Measurable (refMass τ φ v u r) :=
  (realGain_measurable τ φ u r).stronglyMeasurable.norm.integral_prod_right'.measurable

/-- `eq:tiny-angle`. Real integrand bound on the small-angle part at large signal.
Its first term is integrable because the weight has constant angular mass. -/
theorem gain_transfer {m : ℕ} (hm : 1 ≤ m) (hm' : ρ+2 ≤ δ*m/2)
    (hu : u ∈ Ioo (-1:ℝ) 0) (hs : ρ-r ≤ δ*(1+2*σ-u)/2) :
    ∃ A : ℝ, 0 < A ∧ ∀ {ψ : Test (Columns (n+2))}, Rates.feasible C n hα ψ →
      ∀ W : Fin (n+2) → ℝ,
      IntegrableOn (fun x => realGain ψ (FirstOrder.clrtLevel n hα).1 u r (W,x)) (Ioc 0 v) →
      2*Real.exp (-δ*Q W/2) < min v (1/4) →
      ∀ x ∈ Ioo (0:ℝ) (Real.exp (-δ*Q W)),
        realGain ψ (FirstOrder.clrtLevel n hα).1 σ ρ (W,x) ≤
          A * (4*(tailWeight δ σ (W,x) *
            refMass ψ (FirstOrder.clrtLevel n hα).1 v u r W) +
          ((m+1).factorial:ℝ)*Real.exp 1 * (Real.exp (-Q W)*x^σ)) := by
  obtain ⟨A,hA,ha⟩ := tiny_angle m hm
  refine ⟨A,hA,?_⟩
  intro ψ hw W hi hΔ x hx
  let Δ := Real.exp (-δ*Q W/2)
  have ht : Δ^2 = Real.exp (-δ*Q W) := by
    rw [sq,← Real.exp_add]
    ring_nf
  have hx' : x ∈ Ioo (0:ℝ) (Δ^2) := ht.symm ▸ hx
  have hga := ha hw W (Real.exp_pos _) (lt_min_iff.mp hΔ).2 hx'
  have htr := transfer_integral (φ := (FirstOrder.clrtLevel n hα).1) W (signedGain_nonneg hw W) hi hu rfl
    (lt_min_iff.mp hΔ).1.le hs
  have herr := error_bound (Q_nonneg W) hm' rfl
  have h₁ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hga (Real.rpow_nonneg hx.1.le σ)) (Real.exp_pos (ρ * Q W)).le
  have h₂ := mul_le_mul_of_nonneg_left (add_le_add htr herr)
    (mul_nonneg hA.le (Real.rpow_nonneg hx.1.le σ))
  refine h₁.trans ?_
  simp only [tailWeight,ite_eq_left hx.2.le]
  convert h₂ using 1 <;> ring

end CLRT.ABC
