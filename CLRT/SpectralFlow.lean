module

public import CLRT.SpectralFlowOps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From the Gaussian transform to a real flow

Appendix D.4. The substitution t = exp(s) removes the time factor.
Multiplying the solution by exp(y²/2) gives the Gaussian weighted
spatial operator with a constant killing term.
-/

@[expose] public section
noncomputable section
open Set Filter Topology

namespace CLRT.Scale

open Nuisance

variable {C M : ℝ} {f : ℂ × ℂ → ℂ}

private theorem weight_deriv (y : ℝ) :
    HasDerivAt (fun u : ℝ => Real.exp (u^2/2)) (Real.exp (y^2/2)*y) y := by
  have h := (((hasDerivAt_id' y).fun_pow 2).div_const 2).exp
  simpa using h

private theorem log_time (hf : Evolution M f) (s y : ℝ) :
    HasDerivAt (fun t => logProfile f t y)
      (Real.exp (y^2/2) * (deriv (fun v => realPart f v y) (Real.exp s) * Real.exp s)) s := by
  have h := (hf.realPDE.analyticTime y _ (Real.exp_pos s : Real.exp s ∈ Ioi 0)).differentiableAt
  exact (h.hasDerivAt.comp s (Real.hasDerivAt_exp s)).const_mul _

private theorem log_smooth (hf : Evolution M f) (s : ℝ) :
    ContDiff ℝ 2 (realPart f (Real.exp s)) :=
  contDiff_iff_contDiffAt.mpr fun y =>
    (hf.realPDE.analyticSpace _ (Real.exp_pos s) y).contDiffAt

private theorem log_space (hf : Evolution M f) (s : ℝ) :
    deriv (logProfile f s) = (fun y => Real.exp (y^2/2) *
      (y * realPart f (Real.exp s) y + deriv (realPart f (Real.exp s)) y)) := by
  funext y
  have hy := (log_smooth hf s).differentiable (by decide) y
  exact ((weight_deriv y).fun_mul hy.hasDerivAt).deriv.trans (by ring)


private theorem log_second (hf : Evolution M f) (s y : ℝ) :
    deriv (deriv (logProfile f s)) y = Real.exp (y^2/2) *
      ((y^2+1) * realPart f (Real.exp s) y + 2*y * deriv (realPart f (Real.exp s)) y +
        deriv (deriv (realPart f (Real.exp s))) y) := by
  have hy := (log_smooth hf s).differentiable (by decide) y
  have hyy := ((log_smooth hf s).deriv' (n := 1)).differentiable one_ne_zero y
  rw [log_space hf]
  have h := (weight_deriv y).fun_mul
    (((hasDerivAt_id' y).fun_mul hy.hasDerivAt).fun_add hyy.hasDerivAt)
  exact h.deriv.trans (by ring)

private theorem log_equation (hf : Evolution M f) (s y : ℝ) :
    2 * deriv (fun t => logProfile f t y) s =
      deriv (deriv (logProfile f s)) y - y * deriv (logProfile f s) y - logProfile f s y := by
  rw [(log_time hf s y).deriv, log_second hf, log_space hf, logProfile]
  linear_combination 2 * Real.exp (y^2/2) * hf.realPDE.equation _ (Real.exp_pos s) y

private theorem log_left (hf : Evolution M f) (s : ℝ) : deriv (logProfile f s) 0 = 0 := by
  have he : (fun y => logProfile f s (-y)) = logProfile f s := by
    funext y
    unfold logProfile Nuisance.realPart
    rw [neg_sq,Complex.ofReal_neg,hf.even _ (by rw [Complex.ofReal_re]; exact Real.exp_pos s)]
  have h := deriv_comp_neg (logProfile f s) 0
  rw [he,neg_zero] at h
  linarith


private theorem log_growth (hf : Evolution M f) (C : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ s : ℝ in atBot, ∀ y ∈ Icc 0 C,
      |logProfile f s y| ≤ K * Real.exp (-(M/2)*s) := by
  obtain ⟨K,hK⟩ := hf.growth
  refine ⟨Real.exp (C^2/2) * (|K|+1),by positivity,?_⟩
  filter_upwards [eventually_le_atBot (0:ℝ)] with s hs
  intro y hy
  have h₁ := hK _ ⟨Real.exp_pos s, Real.exp_le_one_iff.mpr hs⟩ y
  rw [← Real.exp_mul,mul_comm s] at h₁
  have h₂ : Real.exp (y^2/2) ≤ Real.exp (C^2/2) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (pow_le_pow_left₀ hy.1 hy.2 _) zero_le_two)
  rw [logProfile,abs_mul,abs_of_pos (Real.exp_pos _),mul_assoc]
  refine mul_le_mul h₂ ?_ (abs_nonneg _) (Real.exp_pos _).le
  exact ((Complex.abs_re_le_norm _).trans h₁).trans (mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) (Real.exp_pos _).le)


/-- `eq:profile`. An even solution of `eq:gaussian-transform` with vanishing
boundary values induces a real solution in logarithmic time. -/
theorem Evolution.flow (hf : Evolution M f) (hd : Dirichlet C f) :
    Flow C M (logProfile f) := by
  let p : ℝ × ℝ → ℝ × ℝ := fun z => (Real.exp z.1,z.2)
  have hp : Continuous p := continuous_fst.rexp.prodMk continuous_snd
  have hpos : ∀ z, p z ∈ {q : ℝ × ℝ | 0 < q.1} := fun z => Real.exp_pos z.1
  have h₀ := hf.realPDE.continuous.comp_continuous hp hpos
  have ht := hf.realPDE.continuousTime.comp_continuous hp hpos
  have hy := hf.realPDE.continuousSpace.comp_continuous hp hpos
  have hyy := hf.realPDE.continuousSecond.comp_continuous hp hpos
  have hw : Continuous (fun z : ℝ × ℝ => Real.exp (z.2^2/2)) := by fun_prop
  refine ⟨hw.mul h₀,?_,?_,?_,?_,fun y s => (log_time hf s y).differentiableAt,
    log_equation hf,log_left hf,?_,log_growth hf C⟩
  · simp only [fun s y => (log_time hf s y).deriv]
    exact hw.mul (ht.mul continuous_fst.rexp)
  · simp only [log_space hf]
    exact hw.mul ((continuous_snd.mul h₀).add hy)
  · simp only [log_second hf]
    have h₁ : Continuous (fun z : ℝ × ℝ => z.2^2+1) := by fun_prop
    have h₂ : Continuous (fun z : ℝ × ℝ => 2*z.2) := by fun_prop
    exact hw.mul (((h₁.mul h₀).add (h₂.mul hy)).add hyy)
  · intro s
    unfold logProfile
    exact ContDiff.mul (by fun_prop) (log_smooth hf s)
  · intro s
    rw [logProfile,Nuisance.realPart,(hd _ (Real.exp_pos s)).1,Complex.zero_re,mul_zero]

end CLRT.Scale
