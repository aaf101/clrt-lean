module

public import CLRT.TinyAngleTaylor

/-! Uniform control of discarded angles by gains on a retained interval. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace CLRT.AngularMixture

private theorem poly_integral {m : ℕ} {g : ℝ → ℝ} (hg : Continuous g)
    (hn : ∀ x, 0 ≤ g x) {a : Fin m → ℂ} {Δ E : ℝ} (hΔ : 0 < Δ)
    (hap : ∀ v ∈ Ioc (0:ℝ) (2*Δ), ‖(↑(g v / v) : ℂ) - anglePoly a (v/Δ)‖ ≤ E) :
    (∫ y in (1:ℝ)..2, ‖anglePoly a y‖) ≤
      Δ⁻¹^2 * (∫ w in Δ..2*Δ, g w) + E := by
  have hi : IntervalIntegrable (fun x => g (Δ*x) / Δ) volume 1 2 :=
    (by fun_prop : Continuous (fun x => g (Δ*x) / Δ)).intervalIntegrable _ _
  have hp : Continuous (fun y => ‖anglePoly a y‖) := by unfold anglePoly; fun_prop
  calc
    _ ≤ ∫ y in (1:ℝ)..2, g (Δ*y)/Δ + E := by
      refine intervalIntegral.integral_mono_on (by norm_num) (hp.intervalIntegrable _ _)
        (hi.add intervalIntegrable_const) ?_
      intro y hy
      have hl : Δ ≤ Δ*y := le_mul_of_one_le_right hΔ.le hy.1
      have he := hap (Δ*y) ⟨hΔ.trans_le hl,by nlinarith [hy.2]⟩
      rw [mul_div_cancel_left₀ _ hΔ.ne'] at he
      refine (norm_le_norm_add_norm_sub _ _).trans (add_le_add ?_ he)
      rw [Complex.norm_real,Real.norm_of_nonneg (div_nonneg (hn _) (hΔ.le.trans hl))]
      exact div_le_div_of_nonneg_left (hn _) hΔ hl
    _ = _ := by
      rw [intervalIntegral.integral_add hi intervalIntegrable_const,intervalIntegral.integral_div,
        intervalIntegral.integral_comp_mul_left _ hΔ.ne', intervalIntegral.integral_const,
        mul_one,mul_comm Δ 2,smul_eq_mul,smul_eq_mul]
      ring

private theorem large_cutoff {Q Δ : ℝ} (hQ : 0 ≤ Q)
    (hs : 1 < 128*(1+Q)*Δ) (m : ℕ) :
    Q ≤ 128^m * ((1+Q)^(m+1)*Δ^m) := by
  calc
    _ ≤ (1+Q)*(128*(1+Q)*Δ)^m :=
      (le_add_of_nonneg_left zero_le_one).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hs.le))
    _ = _ := by rw [pow_succ, mul_pow, mul_pow]; ring

private theorem tiny_generic (m : ℕ) (hm : 1 ≤ m) :
    ∃ A : ℝ, 0 < A ∧ ∀ (g : ℝ → ℝ) {q Δ v : ℝ}, Continuous g → (∀ w, 0 ≤ g w) →
      0 ≤ q → 0 < Δ → 2*Δ < 1/4 → v ∈ Ioo (0:ℝ) (Δ^2) → g v ≤ v*q →
      (128*(1+q)*Δ ≤ 1 → ∃ a : Fin m → ℂ, ∀ x ∈ Ioc (0:ℝ) (2*Δ),
        ‖(↑(g x / x) : ℂ) - anglePoly a (x/Δ)‖ ≤ angleError m * ((1+q)^(m+1) * Δ^m)) →
      g v / v ≤ A * (Δ⁻¹^2 * (∫ w in Δ..2*Δ, g w) + (1+q)^(m+1) * Δ^m) := by
  obtain ⟨M,hM,hp⟩ := anglePoly_bound m
  have herr : 0 < angleError m := by unfold angleError; positivity
  let A := M + (M+1)*angleError m + 128^m
  have hA : 0 < A := by
    have hpow : (128:ℝ)^1 ≤ 128^m := pow_le_pow_right₀ (by norm_num) hm
    unfold A
    exact add_pos (by positivity) ((by norm_num : (0:ℝ) < 128^1).trans_le hpow)
  refine ⟨A,hA,?_⟩
  intro g q Δ v hg hn hq hΔ hu hv hl hh
  let I := Δ⁻¹^2 * (∫ w in Δ..2*Δ, g w)
  let E := (1+q)^(m+1) * Δ^m
  have hI : 0 ≤ I := mul_nonneg (sq_nonneg _) (intervalIntegral.integral_nonneg
    (by linarith) (fun _ _ => hn _))
  have hE : 0 ≤ E := by unfold E; positivity
  have ht : v ≤ Δ := hv.2.le.trans (by nlinarith)
  change g v / v ≤ A * (I + E)
  by_cases hs : 128*(1+q)*Δ ≤ 1
  · obtain ⟨a,ha⟩ := hh hs
    have hy : v/Δ ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hv.1.le hΔ.le,(div_le_one hΔ).mpr ht⟩
    have hpoly := (hp a _ hy).trans (mul_le_mul_of_nonneg_left (poly_integral hg hn hΔ ha) hM.le)
    have hab := ha v ⟨hv.1,ht.trans (by linarith)⟩
    have hnorm := (norm_le_norm_add_norm_sub' _ _).trans (add_le_add hpoly hab)
    rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (hn _) hv.1.le)] at hnorm
    change g v/v ≤ M*(I+angleError m*E)+angleError m*E at hnorm
    refine hnorm.trans ?_
    rw [mul_add A]
    have h₁ : M ≤ A := by
      unfold A
      exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
    have h₂ : (M+1)*angleError m ≤ A :=
      (le_add_of_nonneg_left hM.le).trans (le_add_of_nonneg_right (by positivity))
    linarith [mul_le_mul_of_nonneg_right h₁ hI,mul_le_mul_of_nonneg_right h₂ hE]
  · have hle : g v / v ≤ q := (div_le_iff₀ hv.1).mpr (by rwa [mul_comm])
    have hB : (128:ℝ)^m ≤ A := le_add_of_nonneg_left (by positivity)
    exact (hle.trans (large_cutoff hq (lt_of_not_ge hs) m)).trans
      (mul_le_mul hB (le_add_of_nonneg_left hI) hE hA.le)

private theorem gain_cont {k : ℕ} (ψ φ : Test (Columns k)) (V : Fin k → ℝ) :
    Continuous (signedGain ψ φ V) := by
  have h := (signedGain_continuous ψ φ).comp (show Continuous (fun w : ℝ => (V,w)) by fun_prop)
  exact h

/-- `eq:tiny-angle`. The gain divided by the squared angle on the discarded
interval is controlled by the actual gain on [Δ,2Δ] plus a polynomial error.
The constant depends only on the order of the Taylor approximation. -/
theorem tiny_angle (m : ℕ) (hm : 1 ≤ m) :
    ∃ A : ℝ, 0 < A ∧ ∀ {C : Coordinates} {n : ℕ} {α : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}
      {ψ : Test (Columns (n+2))}, Rates.feasible C n hα ψ →
      ∀ (V : Fin (n+2) → ℝ) {Δ v : ℝ}, 0 < Δ → 2*Δ < 1/4 → v ∈ Ioo (0:ℝ) (Δ^2) →
        signedGain ψ (FirstOrder.clrtLevel n hα).1 V v / v ≤
          A * (Δ⁻¹^2 * (∫ w in Δ..2*Δ, signedGain ψ (FirstOrder.clrtLevel n hα).1 V w) +
            (1+Q V)^(m+1) * Δ^m) := by
  obtain ⟨A,hA,h⟩ := tiny_generic m hm
  refine ⟨A,hA,?_⟩
  intro C n α hα ψ hw V Δ v hΔ hu hv
  let g := signedGain ψ (FirstOrder.clrtLevel n hα).1 V
  have hg := gain_cont ψ (FirstOrder.clrtLevel n hα).1 V
  have hn : ∀ w, 0 ≤ g w := signedGain_nonneg hw V
  refine h g hg hn (Q_nonneg V) hΔ hu hv ?_ ?_
  · have ht : v ≤ Δ := hv.2.le.trans (by nlinarith)
    exact (signedGain_le hw V (v := v) ⟨hv.1.le,ht.trans (by linarith)⟩).trans (min_le_left _ _)
  · exact signedGain_approx ψ (FirstOrder.clrtLevel n hα).1 V (signedGain_zero hw V) m hΔ

end CLRT.AngularMixture
