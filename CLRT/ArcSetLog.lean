module

public import CLRT.ArcSetLower
public import CLRT.TheoremTwo

/-! Sharp conventional-level rates for both expected arc-length comparisons. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Real ENNReal
namespace CLRT.Arc
open Inversion Rates FirstOrder
variable {k n l : ℕ} {C : Coordinates} {α : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}
  {φ ψ : Test (Columns k)} {u : Fin k → ℝ} {v : ℝ × ℝ} {p : ℝ → ℝ × ℝ}

variable {w : Fin (n+2) → ℝ} {τ : Test (Columns (n+2))}

theorem reduction_bound (hr : Rule C n hα τ) (R : ℝ) (hw : colSq w = 1)
    (hv : v.1^2+v.2^2 = 1) :
    reduction (clrtLevel n hα).1 τ R w v ≤ π * G C n hα R := by
  rw [reduction_integral (self C n hα).binary hr.binary]
  have he : (∫ _ : ℝ, G C n hα R ∂arc) = π*G C n hα R := by
    rw [integral_const,arc,measureReal_restrict_apply_univ,Real.volume_real_Ioc,
      sub_zero,max_eq_left Real.pi_pos.le,smul_eq_mul]
  rw [← he]
  exact integral_mono_of_nonneg (ae_of_all _ fun t => feasible_nonneg hr.feasible _ _ _ hw)
    (integrable_const _) (ae_of_all _ fun t =>
      le_G hr.feasible (signal_square R hv (circular_unit t)) hw)

private theorem transfer_upper {g : ℝ → ℝ} {c : ℝ}
    (h : Tendsto (fun R => Real.log (g R) / R^2) atTop (𝓝 (-c)))
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, π * g R ≤ Real.exp (-(c-ε)*R^2) := by
  filter_upwards [h.eventually (gt_mem_nhds (by linarith : -c < -(c-ε/2))),
    absorb (show 0 < ε/2 by positivity) π,eventually_gt_atTop (0:ℝ)] with R hR ha hP
  have h₁ : g R ≤ Real.exp (-(c-ε/2)*R^2) := by
    rcases le_or_gt (g R) 0 with hg|hg
    · exact hg.trans (Real.exp_pos _).le
    · exact (Real.log_le_iff_le_exp hg).mp ((div_lt_iff₀ (sq_pos_of_pos hP)).mp hR).le
  refine (mul_le_mul_of_nonneg_left h₁ Real.pi_pos.le).trans ?_
  refine (mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

/-- Exponential rate of an arc objective, in the normalization of Theorem 2. -/
def LogRate (g : ℝ → ℝ) (c : ℝ) : Prop :=
  Tendsto (fun R => Real.log (g R)/R^2) atTop (𝓝 (-c))

abbrev Objective (k : ℕ) :=
  Test (Columns k) → Test (Columns k) → ℝ → (Fin k → ℝ) → ℝ × ℝ → ℝ

theorem best_bounds {obj : Objective (n+2)} (hr : Rule C n hα τ)
    {R B : ℝ} (h : ∀ χ, Rule C n hα χ → obj (clrtLevel n hα).1 χ R w v ≤ B) :
    obj (clrtLevel n hα).1 τ R w v ≤ best C n hα obj R w v ∧
      best C n hα obj R w v ≤ B := by
  constructor
  · refine le_csSup ⟨B,?_⟩ ⟨τ,hr,rfl⟩
    rintro y ⟨χ,hχ,rfl⟩
    exact h χ hχ
  · refine csSup_le ⟨_,τ,hr,rfl⟩ ?_
    rintro y ⟨χ,hχ,rfl⟩
    exact h χ hχ

private theorem best_log {obj : Objective (n+2)} (hr : Rule C n hα τ)
    {g : ℝ → ℝ} {c : ℝ} (hg : LogRate g c)
    (hh : ∀ R χ, Rule C n hα χ → obj (clrtLevel n hα).1 χ R w v ≤ π*g R)
    (hl : ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop,
      Real.exp (-(c+ε)*R^2) ≤ obj (clrtLevel n hα).1 τ R w v) :
    LogRate (fun R => obj (clrtLevel n hα).1 τ R w v) c ∧
      LogRate (fun R => best C n hα obj R w v) c := by
  have hb (R : ℝ) := best_bounds hr (hh R)
  refine ⟨log_limit hl ?_,log_limit ?_ ?_⟩
  · intro ε he
    filter_upwards [transfer_upper hg ε he] with R hR
    exact (hh R τ hr).trans hR
  · intro ε he
    filter_upwards [hl ε he] with R hR
    exact hR.trans (hb R).1
  · intro ε he
    filter_upwards [transfer_upper hg ε he] with R hR
    exact (hb R).2.trans hR

private theorem two_limits (C : Coordinates) (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (ht : α < alphaZero) :
    LogRate (G C n hα) (1/4) ∧ LogRate (D C n hα) (1/6) := by
  let p := (Icc (0:ℝ) 1).indicator (1 : ℝ → ℝ)
  have hn : ∀ x, 0 ≤ p x := by
    intro x
    exact indicator_nonneg (fun _ _ => zero_le_one) _
  have hi : (∫ x, p x) = 1 := by
    unfold p
    rw [integral_indicator_one measurableSet_Icc,Real.volume_real_Icc]
    norm_num
  obtain ⟨hG,_,_,hD,_⟩ := Upper.theorem_two C n hα ht hn hi
  exact ⟨hG,hD⟩

/-- `cor:setsrate`. One common test realizes the two logarithmic rates
at all true lines. The upper bounds allow the optimizer to vary with radius. -/
theorem conventional (C : Coordinates) (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (ht : α < alphaZero) :
    ∃ τ : Test (Columns (n+2)), Rule C n hα τ ∧
      ∀ w : Fin (n+2) → ℝ, colSq w = 1 → ∀ v : ℝ × ℝ, v.1^2+v.2^2 = 1 →
        (LogRate (fun R => reduction (clrtLevel n hα).1 τ R w v) (1/4) ∧
          LogRate (fun R => best C n hα reduction R w v) (1/4)) ∧
        (LogRate (fun R => changed (clrtLevel n hα).1 τ R w v) (1/6) ∧
          LogRate (fun R => best C n hα changed R w v) (1/6)) := by
  obtain ⟨hG,hD⟩ := two_limits C n hα ht
  obtain ⟨χ,δ,hi,hf,_,_,hg,hd⟩ := Swap.common_lower n hα ht.le
  have hr := Rule.of_data hi.binary (hf C)
  refine ⟨_,hr,fun w hw v hv => ?_⟩
  exact ⟨best_log (obj := reduction) hr hG
      (fun R _ h => reduction_bound h R hw hv) (reduction_lower hr hg hw hv),
    best_log (obj := changed) hr hD
      (fun R _ h => changed_bound h.binary h.feasible R hw hv)
      (changed_lower hd hi.binary hw hv)⟩

end CLRT.Arc

