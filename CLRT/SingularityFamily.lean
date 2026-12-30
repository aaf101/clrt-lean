module

public import CLRT.SingularityParameter
public import CLRT.SingularityKernel

/-!
# The kernels of Lemma `lem:singularity`

The phase and amplitude bounds are local at the point of continuation.
The two phase choices may occur in the same sum. Each may have its own
positive measure, and the parameters of integration need not be bounded
above.
-/

@[expose] public section
noncomputable section
open Metric Set
namespace CLRT.Singularity

/-- One integrand in the statement of `lem:singularity`. -/
structure Term where
  P : ℝ
  v : ℝ
  f : ℂ → ℂ
  s : ℂ → ℂ
  ω : ℂ → ℂ
  a : ℂ → ℂ

def Term.kernel (T : Term) (z : ℂ) : ℂ :=
  Complex.exp (T.f z * (T.P:ℂ)) * (T.v:ℂ) ^ (T.s z) * (T.P:ℂ) ^ (-T.ω z) * T.a z

/-- Common disk and bounds at a real center. A positive lower bound
for the amplitude is needed only at the center. -/
structure Term.Regular (T : Term) (x r b M δ P₀ : ℝ) : Prop where
  large : P₀ ≤ T.P
  angle : T.v ∈ Ioc (0:ℝ) 1
  log_bound : |Real.log T.v| ≤ δ*T.P
  phase : T.f = id ∨ T.f = fun z => 1 - 1/z
  analytic_s : AnalyticOnNhd ℂ T.s (closedBall (x:ℂ) r)
  analytic_ω : AnalyticOnNhd ℂ T.ω (closedBall (x:ℂ) r)
  analytic_a : AnalyticOnNhd ℂ T.a (closedBall (x:ℂ) r)
  bound_s : ∀ z ∈ closedBall (x:ℂ) r, ‖T.s z‖ ≤ M
  bound_ω : ∀ z ∈ closedBall (x:ℂ) r, ‖T.ω z‖ ≤ M
  bound_a : ∀ z ∈ closedBall (x:ℂ) r, ‖T.a z‖ ≤ M
  lower : b ≤ (T.a x).re
  real : ∀ t : ℝ, (t:ℂ) ∈ closedBall (x:ℂ) r →
    (T.s t).im = 0 ∧ (T.ω t).im = 0 ∧ (T.a t).im = 0

/-- `lem:singularity`. Take small enough δ and large enough P₀
uniformly over both exponential phases and all the amplitudes. -/
theorem kernel_control {r b M : ℝ} (hr : r ∈ Ioo (0:ℝ) (1/2)) (hb : 0 < b) (hM : 0 < M) :
    ∃ δ P₀ d β A : ℝ, 0 < δ ∧ 0 < P₀ ∧ 0 < d ∧ 0 < β ∧ 0 < A ∧
      ∀ x ∈ Icc (1:ℝ) 2, ∀ T : Term, T.Regular x r b M δ P₀ →
        ∃ h, Control T.kernel h T.P x d β A := by
  obtain ⟨δ,hδ,d,hd,β,hβ,A,hA,P₀,h₀,hc⟩ := parameter_control hr hb hM
  refine ⟨δ,P₀,d,β,A,hδ,h₀,hd.1,hβ,hA,?_⟩
  intro x hx T h
  have he : T.kernel = fun z =>
      T.a z * Complex.exp (T.P * parameterPhase T.f T.s T.ω T.P T.v z) :=
    funext (kernel_eq _ _ _ _ (h₀.trans_le h.large) h.angle.1)
  rw [he]
  exact hc h.large h.angle h.log_bound hx h.phase h.analytic_s h.analytic_ω h.analytic_a
    h.bound_s h.bound_ω h.bound_a h.lower h.real

end CLRT.Singularity

