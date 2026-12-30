module

public import CLRT.AngularEndpoint

/-! The two summands on either side of angular integration by parts in `lem:angular`. -/

@[expose] public section
noncomputable section
namespace CLRT.Kummer

/-- The normalized interior term after integration by parts. -/
def interior (s : ℂ) (f : ℕ → ℂ → ℂ) (j : ℕ) (x : ℂ) :=
  iterD s j (f j) x / ((ascPochhammer ℂ j).eval (1/2) * (j.factorial:ℂ))

/-- The normalized term of the angular series before integration by parts. -/
def rawTerm (z : ℂ) (f : ℕ → ℂ → ℂ) (j : ℕ) (x : ℂ) :=
  (z*x)^j * f j x / ((ascPochhammer ℂ j).eval (1/2) * (j.factorial:ℂ))

theorem interior_analytic (s : ℂ) {f : ℕ → ℂ → ℂ} (j : ℕ) {x : ℂ}
    (hf : AnalyticAt ℂ (f j) x) : AnalyticAt ℂ (interior s f j) x :=
  (iterD_analytic s j hf).div_const

theorem rawTerm_analytic (z : ℂ) {f : ℕ → ℂ → ℂ} (j : ℕ) {x : ℂ}
    (hf : AnalyticAt ℂ (f j) x) : AnalyticAt ℂ (rawTerm z f j) x :=
  (((analyticAt_const.mul analyticAt_id).pow j).mul hf).div_const

end CLRT.Kummer
