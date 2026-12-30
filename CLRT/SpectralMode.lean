module

public import CLRT.SpectralFlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Separation of variables for a one-dimensional space of time slices

Appendix D.4, `eq:profile`. Injectivity of evaluation at d forces the
initial profiles of all time translates to be proportional. Evaluating the
equation at this interior point gives a scalar differential equation.
The resulting eigenfunction equation holds up to the endpoints because
the original evolution equation does.
-/

@[expose] public section
noncomputable section
open Set Filter Topology

namespace CLRT.Scale.Flow

variable {C M d : ℝ} {F : ℝ → ℝ → ℝ}

private theorem mode_slice (h : Flow C M F) (hC : 1 < C) (hn : F 0 0 = 1)
    (hu : ∀ H, Flow C M H → H 0 d = 0 → ∀ x ∈ Icc (0:ℝ) C, H 0 x = 0) :
    F 0 d ≠ 0 ∧ ∀ s : ℝ, ∀ x ∈ Icc 0 C, F s x = F s 0 * F 0 x := by
  have h₀ : (0:ℝ) ∈ Icc 0 C := left_mem_Icc.mpr (zero_lt_one.trans hC).le
  have hd : F 0 d ≠ 0 := fun hz => one_ne_zero (hn.symm.trans (hu F h hz 0 h₀))
  refine ⟨hd,?_⟩
  intro s x hx
  let b := F s d / F 0 d
  have hh : ∀ y ∈ Icc 0 C, F s y = b * F 0 y := by
    have hs := hu _ ((h.translate s).sub (h.smul b)) (by
      rw [zero_add,sub_eq_zero]
      exact (div_mul_cancel₀ _ hd).symm)
    simpa only [zero_add,sub_eq_zero] using hs
  have he : F s 0 = b := by rw [hh 0 h₀,hn,mul_one]
  rw [he]
  exact hh x hx


private theorem mode_amplitude (h : Flow C M F) (hd : d ∈ Ioo (0:ℝ) C) (hn : F 0 d ≠ 0)
    (hp : ∀ s : ℝ, ∀ x ∈ Icc 0 C, F s x = F s 0 * F 0 x) (s : ℝ) :
    deriv (fun t => F t 0) s = F s 0 * deriv (fun t => F t 0) 0 := by
  have ht (t : ℝ) : deriv (fun u => F u d) t = deriv (fun u => F u 0) t * F 0 d := by
    have he : (fun u => F u d) = (fun u => F u 0 * F 0 d) :=
      funext fun u => hp u d (Ioo_subset_Icc_self hd)
    rw [he]
    exact ((h.time 0 t).hasDerivAt.mul_const (F 0 d)).deriv
  have hy : F s =ᶠ[𝓝 d] (fun y => F s 0 * F 0 y) := by
    filter_upwards [Icc_mem_nhds hd.1 hd.2] with y hy
    exact hp s y hy
  have h₁ : deriv (F s) d = F s 0 * deriv (F 0) d :=
    hy.deriv_eq.trans (deriv_const_mul_field _)
  have h₂ : deriv (deriv (F s)) d = F s 0 * deriv (deriv (F 0)) d := by
    have hd' : deriv (fun y => F s 0 * F 0 y) = (fun y => F s 0 * deriv (F 0) y) :=
      funext fun _ => deriv_const_mul_field _
    rw [hy.deriv.deriv_eq,hd',deriv_const_mul_field]
  have hs := h.equation s d
  have h₀ := h.equation 0 d
  rw [ht,h₂,h₁,hp s d (Ioo_subset_Icc_self hd)] at hs
  rw [ht] at h₀
  apply mul_right_cancel₀ hn
  linear_combination (hs - F s 0 * h₀) / 2


private theorem mode_exp {B : ℝ → ℝ} (hb : Differentiable ℝ B) (hn : B 0 = 1)
    (he : ∀ s, deriv B s = B s * deriv B 0) (s : ℝ) :
    B s = Real.exp (deriv B 0 * s) := by
  let H := fun t => B t * Real.exp (-(deriv B 0) * t)
  have hh (t : ℝ) : HasDerivAt H 0 t := by
    have h := (hb t).hasDerivAt.fun_mul (((hasDerivAt_id' t).const_mul (-deriv B 0)).exp)
    rw [he t] at h
    convert h using 1
    ring
  have hs := is_const_of_deriv_eq_zero (fun t => (hh t).differentiableAt)
    (fun t => (hh t).deriv) s 0
  unfold H at hs
  rw [hn,mul_zero,Real.exp_zero,mul_one,neg_mul,Real.exp_neg,← div_eq_mul_inv,
    div_eq_iff (Real.exp_pos _).ne',one_mul] at hs
  exact hs

private theorem mode_growth (h : Flow C M F) (hC : 1 < C) {lam : ℝ}
    (he : ∀ s : ℝ, F s 0 = Real.exp ((-1/2-lam)*s)) :
    1+2*lam ≤ M := by
  by_contra! hlt
  obtain ⟨K,_,hK⟩ := h.growth
  have ht : Tendsto (fun s : ℝ => Real.exp ((-1/2-lam+M/2)*s)) atBot atTop :=
    Real.tendsto_exp_atTop.comp
      (tendsto_id.const_mul_atBot_of_neg (by linarith : -1/2-lam+M/2 < 0))
  obtain ⟨s,hs,hh⟩ := (hK.and (ht.eventually (eventually_gt_atTop K))).exists
  have hv := hs 0 (left_mem_Icc.mpr (zero_lt_one.trans hC).le)
  rw [he,abs_of_pos (Real.exp_pos _),← div_le_iff₀ (Real.exp_pos _),← Real.exp_sub] at hv
  exact hh.not_ge (by rw [show (-1/2-lam+M/2)*s = (-1/2-lam)*s - -(M/2)*s by ring]; exact hv)


/-- `eq:profile`. If a time slice of an admissible flow is determined by
its value at d, the normalized solution is one exponential in log time.
Its growth rate bounds the corresponding eigenvalue. -/
theorem mode (h : Flow C M F) (hC : 1 < C) (hd : d ∈ Ioo (0:ℝ) 1) (hn : F 0 0 = 1)
    (hu : ∀ H, Flow C M H → H 0 d = 0 → ∀ x ∈ Icc (0:ℝ) C, H 0 x = 0) :
    ∃ lam : ℝ, (∀ s : ℝ, ∀ x ∈ Icc 0 C, F s x = Real.exp ((-1/2-lam)*s)*F 0 x) ∧
      (∀ x ∈ Icc (0:ℝ) C, deriv (deriv (F 0)) x - x * deriv (F 0) x = -2 * lam * F 0 x) ∧
      1+2*lam ≤ M := by
  obtain ⟨hd',hp⟩ := mode_slice h hC hn hu
  have ha := mode_amplitude h ⟨hd.1,hd.2.trans hC⟩ hd' hp
  let lam := -1/2 - deriv (fun t => F t 0) 0
  have hl : -1/2-lam = deriv (fun t => F t 0) 0 := by unfold lam; ring
  have he (s : ℝ) : F s 0 = Real.exp ((-1/2-lam)*s) := by
    rw [hl]
    exact mode_exp (h.time 0) hn ha s
  refine ⟨lam,?_,?_,mode_growth h hC he⟩
  · intro s x hx
    rw [hp s x hx,he]
  · intro x hx
    have ht : deriv (fun t => F t x) 0 = (-1/2-lam) * F 0 x := by
      have hh : (fun t => F t x) = (fun t => F t 0 * F 0 x) := funext fun t => hp t x hx
      rw [hh,hl]
      exact ((h.time 0 0).hasDerivAt.mul_const (F 0 x)).deriv
    have h₀ := h.equation 0 x
    rw [ht] at h₀
    linarith

end CLRT.Scale.Flow
