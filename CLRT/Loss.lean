module

public import CLRT.FixedT
public import CLRT.Continuity

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
namespace CLRT
open Conditional (gaussian gaussian_ac)
open FixedT (powerAt)

variable {n : ℕ}
local notation "Col" => (Fin (n+1) → ℝ)

/-- `prop:conditional`. All Gaussian laws have the same null sets, so
two rules that differ in risk must differ conditional on a positive mass of t. -/
theorem dominance_requires_disagreement (C : Coordinates)
    {ψ φ : Test (Columns (n+1))}
    (h : Dominates (structuralLaw C (n+1)) (fun θ => θ.1 = C.β₀) ψ φ) :
    ¬ ∀ᵐ t ∂gaussian (0 : Col),
      (fun x => ψ.reject (x,t)) =ᵐ[gaussian 0] (fun x => φ.reject (x,t)) := by
  intro he
  obtain ⟨⟨β, v⟩, hlt⟩ := h.2
  have hp (s t : Col) : (∫ p, ψ.reject p ∂columnsLaw s t) =
      ∫ p, φ.reject p ∂columnsLaw s t := by
    unfold columnsLaw
    rw [integral_prod_symm _ (ψ.integrable _), integral_prod_symm _ (φ.integrable _)]
    apply integral_congr_ae
    filter_upwards [(gaussian_ac t 0).ae_le he] with y hy
    exact integral_congr_ae ((gaussian_ac s 0).ae_eq hy)
  simp only [risk, power, structuralLaw, hp, lt_self_iff_false] at hlt

private theorem fixed_continuous (ψ : Test (Columns (n+1))) (t : Col) :
    Continuous (powerAt ψ t) := by
  let test : Test Col := ⟨fun x => ψ.reject (x,t),
    ψ.measurable.comp (measurable_id.prodMk measurable_const), fun _ => ψ.bounds _⟩
  exact continuous_column test

private theorem fixed_measurable (ψ : Test (Columns (n+1))) (m : Col) :
    Measurable (fun t => powerAt ψ t m) :=
  ψ.measurable.stronglyMeasurable.integral_prod_left'.measurable

private theorem small_shift {d η : ℝ} (hd : d ≠ 0) (hη : 0 < η)
    {m : Col} (hm : m ≠ 0) (hs : colSq m < (|d| * η) ^ 2) :
    ∃ v : Col, (0 < strength v ∧ strength v < η) ∧ d • v = m := by
  let v := d⁻¹ • m
  have he : d • v = m := smul_inv_smul₀ hd m
  have hv : v ≠ 0 := fun hz => hm (by rw [← he, hz, smul_zero])
  have hp : 0 < strength v :=
    lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm (mt (strength_zero_iff v).mp hv))
  have hh : d ^ 2 * strength v ^ 2 < d ^ 2 * η ^ 2 := by
    rw [strength_sq, ← colSq_smul, he]
    simpa only [mul_pow, sq_abs] using hs
  exact ⟨v, ⟨hp, (sq_lt_sq₀ hp.le hη.le).mp
    ((mul_lt_mul_iff_right₀ (sq_pos_of_ne_zero hd)).mp hh)⟩, he⟩

/-- `prop:conditional`. The common weak first stage selected for a fixed
false coefficient is evaluated under its own marginal law of T. -/
theorem loss_given_conditional_size (C : Coordinates) {β η : ℝ}
    (hβ : β ≠ C.β₀) (hη : 0 < η) {c : ℝ → ℝ} (hc : Measurable c)
    (hp : ∀ q, 0 ≤ q → 0 < c q) (ψ : Test (Columns (n+1))) :
    let φ := asTest (clrt c hc) (n+1)
    Dominates (structuralLaw C (n+1)) (fun θ => θ.1 = C.β₀) ψ φ →
    (∀ᵐ t ∂gaussian (0 : Col), conditionalRejection ψ t ≤ conditionalRejection φ t) →
    ∃ v : Col, 0 < strength v ∧ strength v < η ∧
      0 < gaussian ((C.r₂ + C.r₃ * (β - C.β₀)) • v)
        {t | powerAt ψ t ((C.r₁ * (β - C.β₀)) • v) <
          powerAt φ t ((C.r₁ * (β - C.β₀)) • v)} := by
  intro φ hdom hs
  let d := C.r₁ * (β - C.β₀)
  have hd : d ≠ 0 := mul_ne_zero C.hr₁ (sub_ne_zero.mpr hβ)
  let V := {v : Col // 0 < strength v ∧ strength v < η}
  let ν := fun v : V => gaussian ((C.r₂ + C.r₃ * (β - C.β₀)) • v.val)
  let g := fun (t : Col) (v : V) => powerAt ψ t (d • v.val) - powerAt φ t (d • v.val)
  have hcont (t : Col) : Continuous (g t) :=
    ((fixed_continuous ψ t).sub (fixed_continuous φ t)).comp
      (show Continuous (fun v : V => d • v.val) by fun_prop)
  have hm (v : V) : Measurable (fun t => g t v) :=
    (fixed_measurable ψ _).sub (fixed_measurable φ _)
  have hl : ¬ ∀ᵐ t ∂gaussian (0 : Col), ∀ v : V, 0 ≤ g t v := by
    intro hn
    apply dominance_requires_disagreement C hdom
    filter_upwards [hn, hs] with t ht hts
    by_contra hne
    have hq : 0 ≤ colSq t := Finset.sum_nonneg fun _ _ => sq_nonneg _
    obtain ⟨m, hne', hsmall, hlt⟩ := FixedT.clrt_local_loss hc t (hp _ hq) ψ
      (mul_pos (abs_pos.mpr hd) hη) hts hne
    obtain ⟨v, hv, hvm⟩ := small_shift hd hη hne' hsmall
    have hx := ht ⟨v,hv⟩
    change 0 ≤ powerAt ψ t (d • v) - powerAt φ t (d • v) at hx
    rw [hvm] at hx
    exact hlt.not_ge (sub_nonneg.mp hx)
  obtain ⟨v, _, hv⟩ := Conditional.common_loss ν (fun _ => gaussian_ac 0 _) g hcont hm hl
  exact ⟨v.val, v.property.1, v.property.2, by simpa only [g, ν, d, sub_neg] using hv⟩

end CLRT
