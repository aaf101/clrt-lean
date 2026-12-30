module

public import CLRT.ArcSetFirst
public import CLRT.ArcSetTilt
public import CLRT.SwapLower

/-! Lower arc-length rates from the common improvement in Theorem 2. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Real ENNReal
namespace CLRT.Arc
open Inversion Rates FirstOrder
variable {k n l : ℕ} {C : Coordinates} {α : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}
  {φ ψ : Test (Columns k)} {u : Fin k → ℝ} {v : ℝ × ℝ} {p : ℝ → ℝ × ℝ}

variable {τ : Test Data} {w : Fin (n+2) → ℝ}

private theorem window {ε R T t : ℝ} (hε : 0 < ε)
    (hR : 0 ≤ R) (hT : 2*T ≤ R) (ht : t ∈ Icc (0:ℝ) (min (π/2) (min 1 (ε/2)))) :
    T ≤ R*Real.cos t ∧
      Real.exp (-(1/6+ε/2)*R^2) ≤
        Real.exp (-((R*Real.sin t)^2)/2) * Real.exp (-(1/6+ε/4)*(R*Real.cos t)^2) := by
  have ht₀ := ht.1
  have ht₁ := (le_min_iff.mp (le_min_iff.mp ht.2).2).1
  have ht₂ := (le_min_iff.mp (le_min_iff.mp ht.2).2).2
  have hcos : 1/2 ≤ Real.cos t := by
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := t)]
  refine ⟨by nlinarith,?_⟩
  have hsin : (Real.sin t)^2 ≤ ε/2 := by
    refine (sq_le_sq.mpr Real.abs_sin_le_abs).trans ?_
    nlinarith
  have ha := mul_le_mul_of_nonneg_left hsin (sq_nonneg R)
  have hb := mul_le_mul_of_nonneg_left
    (show Real.cos t ^ 2 ≤ 1 by nlinarith [Real.cos_le_one t])
    (show 0 ≤ (1/6+ε/4)*R^2 by positivity)
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith

private theorem window_integral {ε R : ℝ} (hε : 0 < ε)
    {F : ℝ → ℝ → ℝ} (hc : Continuous (Function.uncurry F))
    (hn : ∀ a b, 0 ≤ F a b)
    (hl : ∀ t ∈ Icc (0:ℝ) (min (π/2) (min 1 (ε/2))),
      Real.exp (-(1/6+ε/2)*R^2) ≤ F (R*Real.sin t) (R*Real.cos t)) :
    min (π/2) (min 1 (ε/2)) * Real.exp (-(1/6+ε/2)*R^2) ≤ centered R F := by
  let d := min (π/2) (min 1 (ε/2))
  have hd : 0 < d := by unfold d; positivity
  have hs : Icc 0 d ⊆ angles := Icc_subset_Icc (by linarith [Real.pi_pos]) (min_le_left _ _)
  have hi : IntegrableOn (fun t => F (R*Real.sin t) (R*Real.cos t)) angles :=
    (hc.comp (show Continuous (fun t => (R*Real.sin t,R*Real.cos t)) by fun_prop)).integrableOn_Icc
  rw [centered_eq]
  refine le_trans ?_ (setIntegral_mono_set hi (ae_of_all _ fun _ => hn _ _)
    (ae_of_all _ (fun _ => @hs _)))
  have hm := setIntegral_mono_on (continuous_const.integrableOn_Icc)
    (hi.mono_set hs) measurableSet_Icc hl
  rw [setIntegral_const,Real.volume_real_Icc,sub_zero,max_eq_left hd.le,smul_eq_mul] at hm
  exact hm

theorem absorb {ε : ℝ} (he : 0 < ε) (A : ℝ) :
    ∀ᶠ R : ℝ in atTop, A ≤ Real.exp (ε*R^2) :=
  (Real.tendsto_exp_atTop.comp ((tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop he)).eventually (eventually_ge_atTop A)

theorem changed_lower (h : Swap.NullLower n hα τ)
    (hb : τ.Binary) (hw : colSq w = 1) (hv : v.1^2+v.2^2 = 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, Real.exp (-(1/6+ε)*R^2) ≤
      changed (clrtLevel n hα).1 (asTest τ (n+2)) R w v := by
  let d := min (π/2) (min 1 (ε/2))
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨T,hT⟩ := eventually_atTop.1 (h (ε/4) (by positivity))
  filter_upwards [eventually_ge_atTop (0:ℝ),eventually_ge_atTop (2*T),
    absorb (show 0 < ε/2 by positivity) d⁻¹] with R hR hRT hd'
  rw [changed_center (φ := (clrtLevel n hα).1) (ψ := asTest τ (n+2)) (fun x => known_binary n hα (statistic x)) (fun x => hb (statistic x))
    (invariant_data (knownRule n hα)) (invariant_data τ) R hw hv]
  have h₁ : Real.exp (-(1/6+ε)*R^2) ≤ d*Real.exp (-(1/6+ε/2)*R^2) := by
    have h₀ : 1 ≤ d*Real.exp (ε/2*R^2) := by
      rw [mul_comm]
      exact (inv_le_iff_one_le_mul₀ hd).mp hd'
    refine (le_mul_of_one_le_left (Real.exp_pos _).le h₀).trans_eq ?_
    rw [mul_assoc,← Real.exp_add]
    congr 2
    ring
  refine h₁.trans (window_integral hε
    (reject_continuous (diff (asTest τ (n+2)) (clrtLevel n hα).1) w)
    (fun a b => (disagreement_mem _ _ _).1) ?_)
  intro t ht
  obtain ⟨ht',he⟩ := window hε hR hRT ht
  exact (he.trans (mul_le_mul_of_nonneg_left (hT _ ht' w hw)
    (Real.exp_pos _).le)).trans (disagreement_floor (knownRule n hα) τ _ _ hw)

private theorem squared_sine : (∫ t in angles, Real.sin t ^ 2) = π/2 := by
  rw [angles,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le
    (by linarith [Real.pi_pos] : -(π/2) ≤ π/2),integral_sin_sq]
  simp

theorem gain_continuous (φ ψ : Test (Columns k)) (u : Fin k → ℝ) :
    Continuous (Function.uncurry (fun a b : ℝ => gain (columnsLaw (a • u) (b • u)) ψ φ)) :=
  (reject_continuous ψ u).sub (reject_continuous φ u)

/-- The common rule's integrated gain has the same exponential lower rate. -/
theorem reduction_lower {χ : Test (Columns (n+2))} (hr : Rule C n hα χ)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ a b : ℝ, ∀ u : Fin (n+2) → ℝ,
        colSq u = 1 → a ≠ 0 → a^2+b^2 = R^2 →
          a^2 * Real.exp (-(1/4+ε)*R^2) ≤
            gain (columnsLaw (a • u) (b • u)) χ (clrtLevel n hα).1)
    (hw : colSq w = 1) (hv : v.1^2+v.2^2 = 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, Real.exp (-(1/4+ε)*R^2) ≤
      reduction (clrtLevel n hα).1 χ R w v := by
  have hsq : Tendsto (fun R : ℝ => R^2*(π/2)) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).atTop_mul_const (by positivity)
  filter_upwards [h ε hε,hsq.eventually (eventually_ge_atTop 1)] with R hR hlarge
  let φ := (clrtLevel n hα).1
  let F := fun a b : ℝ => gain (columnsLaw (a • w) (b • w)) χ φ
  have hc := gain_continuous φ χ w
  have hi : IntegrableOn (fun t => F (R*Real.sin t) (R*Real.cos t)) angles :=
    (hc.comp (show Continuous (fun t => (R*Real.sin t,R*Real.cos t)) by fun_prop)).integrableOn_Icc
  let E := Real.exp (-(1/4+ε)*R^2)
  have he : IntegrableOn (fun t => E*R^2*(Real.sin t)^2) angles :=
    (by fun_prop : Continuous (fun t => E*R^2*(Real.sin t)^2)).integrableOn_Icc
  rw [reduction_center (self C n hα).binary hr.binary (self C n hα).invariant hr.invariant R hw hv,
    centered_eq]
  refine le_trans ?_ (integral_mono he hi ?_)
  · rw [integral_const_mul, squared_sine,mul_assoc]
    exact le_mul_of_one_le_right (Real.exp_pos _).le hlarge
  · intro t
    have heq : E*R^2*Real.sin t^2 = (R*Real.sin t)^2 * E := by ring
    dsimp only
    rw [heq]
    by_cases hz : R*Real.sin t = 0
    · rw [hz,zero_pow (by decide : 2 ≠ 0),zero_mul]
      exact feasible_nonneg hr.feasible _ _ _ hw
    · exact hR _ _ w hw hz (by
        rw [mul_pow,mul_pow,← mul_add,Real.sin_sq_add_cos_sq,mul_one])

end CLRT.Arc

