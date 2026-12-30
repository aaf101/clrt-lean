module

public import CLRT.AnnulusBandTheorem
public import CLRT.AnnulusSignalShift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform rapid disagreement over all signals in `sec:rapid`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff
namespace CLRT.Annulus
open Real

open Conditional (gaussian)
open Rates FirstOrder ProbabilityTheory WithLp
variable {n k N : ℕ} {a b B R α : ℝ} {hα : α ∈ Ioo (0:ℝ) 1} {C : Coordinates}
    {u : Fin k → ℝ} {ψ : Test (Columns (n+2))}

private theorem interpolate {d K M γ θ : ℝ} (hd : 0 ≤ d)
    (hK : 0 < K) (hM : 0 < M) (hγ : 0 < γ)
    (hθ : θ ∈ Ioo 0 (2*γ/(1+2*γ)))
    (hs : d * (1+|b|)^N ≤ K * exp (a^2/2)) (ha : d ≤ M * exp (-γ*a^2)) :
    d * (1+|b|)^((N:ℝ)*θ) ≤ K^θ * M^(1-θ) * exp (-(γ*(1-θ)-θ/2)*a^2) := by
  have h₁ : θ < 1 := hθ.2.trans ((div_lt_one (by positivity)).mpr (by linarith))
  rcases hd.eq_or_lt with he|hp
  · rw [←he,zero_mul]; positivity
  have hh := mul_le_mul (rpow_le_rpow (by positivity) hs hθ.1.le)
    (rpow_le_rpow hd ha (sub_nonneg.mpr h₁.le))
    (by positivity) (by positivity)
  rw [mul_rpow hd (by positivity),mul_rpow hK.le (exp_pos _).le,
    mul_rpow hM.le (exp_pos _).le,mul_right_comm (d^θ),←rpow_add hp,add_sub_cancel,
    rpow_one,←rpow_natCast_mul (by positivity),mul_mul_mul_comm (K^θ),
    ← Real.exp_mul,← Real.exp_mul,←exp_add] at hh
  exact hh.trans_eq (by congr 2; ring)


/-- The geometric-mean step in `sec:rapid`: every inverse power in the T-mean
is available while retaining a strictly positive exponential rate in the S-mean. -/
theorem combined_rapid (hb : BandRapid C n hα) (N : ℕ) :
    ∃ M γ : ℝ, 0 < M ∧ 0 < γ ∧ ∀ ψ, feasible C n hα ψ → ∀ a b : ℝ,
      ∀ u : Fin (n+2) → ℝ, colSq u = 1 →
      disagreement (columnsLaw (a • u) (b • u)) ψ (clrtLevel n hα).1 * (1+|b|)^N ≤
        M * exp (-γ*a^2) := by
  obtain ⟨M,γ,hM,hγ,ha⟩ := disagreement_acceptance C n hα
  obtain ⟨θ,ht,ht'⟩ := exists_between (by positivity : (0:ℝ) < 2*γ/(1+2*γ))
  obtain ⟨m,hm⟩ := exists_nat_gt ((N:ℝ)/θ)
  obtain ⟨K,hK,hs⟩ := shifted_rapid hb m
  have hc : 0 < γ*(1-θ)-θ/2 := by
    linarith [(lt_div_iff₀ (by positivity)).mp ht']
  refine ⟨_,_,show 0 < K^θ * M^(1-θ) by positivity,hc,fun ψ hf a b u hu => ?_⟩
  have hd := (disagreement_mem (columnsLaw (a • u) (b • u)) ψ (clrtLevel n hα).1).1
  apply le_trans _ (interpolate hd hK hM hγ ⟨ht,ht'⟩ (hs _ hf a b u hu) (ha _ hf a b u hu))
  apply mul_le_mul_of_nonneg_left _ hd
  rw [← rpow_natCast]
  exact rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (abs_nonneg _))
    ((div_lt_iff₀ ht).mp hm).le


private theorem sphere_scale {γ : ℝ} (hγ : 0 < γ) (hR : 0 ≤ R)
    (hr : a^2+b^2 = R^2) (N : ℕ) :
    (1+R)^N ≤ (1+|b|)^N * ((2/γ)^N * N.factorial * exp γ) * exp (γ*a^2) := by
  have hs : R ≤ |a| + |b| := (sq_le_sq₀ hR (by positivity)).mp (by
    nlinarith [sq_abs a,sq_abs b,mul_nonneg (abs_nonneg a) (abs_nonneg b)])
  have hh : 1+R ≤ (1+|b|)*2*(1+a^2) := by
    nlinarith [sq_nonneg (|a|-1),sq_abs a,mul_nonneg (abs_nonneg b) (sq_nonneg a),abs_nonneg b]
  apply (pow_le_pow_left₀ (by positivity) hh N).trans
  rw [show (1+|b|)*2*(1+a^2) = (1+|b|)*(2/γ)*(γ*(1+a^2)) by field_simp,mul_pow,mul_pow]
  have h := (div_le_iff₀' (by positivity : 0 < (N.factorial:ℝ))).mp
    (pow_div_factorial_le_exp (γ*(1+a^2)) (by positivity) N)
  rw [show exp (γ*(1+a^2)) = exp γ * exp (γ*a^2) by rw [←exp_add];congr 1;ring] at h
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (1+|b|)^N * (2/γ)^N)).trans_eq
    (by ring)


theorem rapid_of_band (hb : BandRapid C n hα) (N : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 0 ≤ R → D C n hα R ≤ K / (1+R)^N := by
  obtain ⟨M,γ,hM,hγ,hh⟩ := combined_rapid hb N
  let K := (2/γ)^N * N.factorial * exp γ
  have hK : 0 < K := by unfold K; positivity
  refine ⟨M*K,by positivity,fun R hR => ?_⟩
  refine csSup_le (values_nonempty 0 _ _ _ _ (feasible_self C n hα)) ?_
  rintro _ ⟨ψ,hf,a,b,hr,u,hu,rfl⟩
  rw [le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_left (sphere_scale hγ hR hr N) (disagreement_mem _ _ _).1).trans
  rw [← mul_assoc,← mul_assoc]
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hh ψ hf a b u hu) hK.le) (exp_pos _).le).trans
  rw [neg_mul,exp_neg,mul_right_comm _ K, mul_assoc M,inv_mul_cancel₀ (exp_pos _).ne',mul_one]

/-- The direct Appendix F proof of `thm:rates` (i), uniformly over the entire
comparison class and every signal, including the threshold. -/
theorem rapid (C : Coordinates) (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (ht : α ≤ alphaZero) (N : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 0 ≤ R → D C n hα R ≤ K / (1+R)^N :=
  rapid_of_band (band_rapid C n hα ht) N

end CLRT.Annulus

