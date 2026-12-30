module

public import CLRT.DisagreementShellStrip
public import CLRT.ABCMoments
public import CLRT.UpperUniformLoss
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Summing shells and removing polynomial factors in the proof of J.7. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
namespace CLRT.Upper
open Rates FirstOrder
variable {C : Coordinates} {n : ℕ} {α j w l : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}

private theorem polynomial_margin (m : ℕ) {δ : ℝ} (hδ : 0 < δ) (M : ℝ) :
    ∀ᶠ R : ℝ in atTop, M * (2+16*R^2)^m ≤ Real.exp (δ*R^2) := by
  have ht : Tendsto (fun R : ℝ => 2+16*R^2) atTop atTop :=
    tendsto_atTop_add_const_left _ 2
      ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).const_mul_atTop (by norm_num))
  have hh := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero m (δ/16)
    (by positivity)).comp ht).const_mul (M * Real.exp (δ/8))
  rw [mul_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds zero_lt_one)] with R hR
  simp only [Function.comp_apply,Real.rpow_natCast] at hR
  rw [mul_mul_mul_comm,←Real.exp_add,
      show δ/8 + -(δ/16)*(2+16*R^2) = -(δ*R^2) by ring,
      Real.exp_neg,←div_eq_mul_inv,div_lt_one (Real.exp_pos _)] at hR
  exact hR.le

private theorem exponent_margin {ε : ℝ} (he : 0 < ε) :
    ∃ l ∈ Ioo (1:ℝ) 2, -1/2 + 1/(1+l) < -(1/6-ε) := by
  have hc : ContinuousAt (fun t : ℝ => -1/2 + 1/(1+t)) 2 := by
    fun_prop (disch := norm_num)
  have hv : -(1:ℝ)/2 + 1/(1+2) < -(1/6-ε) := by linarith
  have hi : ∀ᶠ t in 𝓝[<] (2:ℝ), t ∈ Ioo (1:ℝ) 2 := Ioo_mem_nhdsLT (by norm_num)
  exact (hi.and ((hc.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hv))).exists


/-- J.7. For each interior exponent, sum the shells with their likelihood
weights. Letting that exponent increase to two gives the uniform bound
with an arbitrarily small exponential margin. -/
theorem disagreement_shell (C : Coordinates) (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (ha : α < alphaZero) :
    (∀ l ∈ Ioo (1:ℝ) 2, ∃ M : ℝ, 0 < M ∧ ∀ R : ℝ, 0 < R →
      D C n hα R ≤ M * (2+16*R^2)^(n+3) * Real.exp ((-1/2+1/(1+l))*R^2)) ∧
    Swap.DUpper C n hα := by
  have hb := loss_uniform C n hα (ABC.moments C n hα ha).2
  refine ⟨fun _ hl => hb.shell_D hl,?_⟩
  intro ε he
  obtain ⟨l,hl,hδ⟩ := exponent_margin he
  obtain ⟨M,_,hM⟩ := hb.shell_D hl
  filter_upwards [eventually_gt_atTop (0:ℝ),polynomial_margin (n+3) (sub_pos.mpr hδ) M]
    with R hR h
  apply (hM R hR).trans
  apply (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq
  rw [← Real.exp_add,sub_mul,sub_add_cancel]

end CLRT.Upper
