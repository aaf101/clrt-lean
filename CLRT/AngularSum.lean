module

public import CLRT.AngularSumFinite
public import CLRT.AngularInteriorDefs
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic.Ring

/-! Summing the repeated angular integration by parts in `lem:angular`. -/

@[expose] public section
noncomputable section
open Set Metric
namespace CLRT.Kummer

variable {s z : ℂ} {v R : ℝ} {f : ℕ → ℂ → ℂ}

/-- `lem:angular`. A common analytic multiplier can be left outside the
uniform bounds required for termwise integration. -/
theorem finitePart_hasSum_mul (hs : -1 < s.re) (hv : 0 < v) (hR : v < R)
    {g p : ℂ → ℂ} {u : ℕ → ℝ} (hp : AnalyticOnNhd ℂ p (closedBall (0:ℂ) R))
    (ha : ∀ j, AnalyticOnNhd ℂ (f j) (closedBall (0:ℂ) R)) (hu : Summable u)
    (hb : ∀ j, ∀ x ∈ closedBall (0:ℂ) R, ‖f j x‖ ≤ u j)
    (hg : ∀ x ∈ closedBall (0:ℂ) R, HasSum (fun j => f j x) (g x)) :
    HasSum (fun j => finitePart s v (fun x => p x * f j x))
      (finitePart s v (fun x => p x * g x)) := by
  obtain ⟨K,hK⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hp.continuousOn
  have hn : 0 ≤ K := (norm_nonneg _).trans (hK 0 (mem_closedBall_self (hv.trans hR).le))
  refine finitePart_hasSum (f := fun j x => p x * f j x) (g := fun x => p x * g x)
    hs hv hR (fun j => hp.mul (ha j)) (hu.mul_left K) ?_
    (fun x hx => (hg _ hx).mul_left _)
  intro j x hx
  rw [norm_mul]
  exact mul_le_mul (hK x hx) (hb j x hx) (norm_nonneg _) hn

/-- `lem:angular`. Integration by parts transfers the normalized j-th
derivative from the interior term to the exponential, leaving precisely
the j-th endpoint term. -/
theorem finitePart_iterD_endpoint (hs : -1 < s.re) (h₀ : s ≠ 0)
    (hv : 0 < v) (z : ℂ) (j : ℕ)
    (hf : ∀ x ∈ Icc (0:ℝ) v, AnalyticAt ℂ (f j) (x:ℂ)) :
    finitePart s v (fun x => Complex.exp (-z*x) * interior s f j x) =
      finitePart s v (fun x => Complex.exp (-z*x) * rawTerm z f j x) +
        endpoint s z v f j := by
  have ha (x : ℝ) (hx : x ∈ Icc (0:ℝ) v) :
      AnalyticAt ℂ (fun y => Complex.exp (-z*y) * f j y) (x:ℂ) :=
    (analyticAt_const.mul analyticAt_id).cexp.mul (hf x hx)
  have he (x : ℝ) : Complex.exp (-z*x) * ((z*x)^j * f j x) =
      z^j * ((x:ℂ)^j * (Complex.exp (-z*x) * f j x)) := by rw [mul_pow]; ring
  simp only [interior,rawTerm,← mul_div_assoc,finitePart_div_const,he]
  rw [iterD_finitePart hs h₀ hv z j hf,add_div,finitePart_const_mul,finitePart_shift hs hv j ha]
  rfl

/-- `lem:angular`. The whole difference of the two finite parts is
the sum of the endpoint series. The exponential is retained exactly. -/
theorem finitePart_sum_endpoint (hs : -1 < s.re) (h₀ : s ≠ 0) (hv : 0 < v)
    (hR : v < R) (z : ℂ) {g h : ℂ → ℂ} {u w : ℕ → ℝ}
    (ha : ∀ j, AnalyticOnNhd ℂ (f j) (closedBall (0:ℂ) R))
    (hu : Summable u) (hw : Summable w)
    (hb : ∀ j, ∀ x ∈ closedBall (0:ℂ) R, ‖interior s f j x‖ ≤ u j)
    (hc : ∀ j, ∀ x ∈ closedBall (0:ℂ) R, ‖rawTerm z f j x‖ ≤ w j)
    (hg : ∀ x ∈ closedBall (0:ℂ) R, HasSum (fun j => interior s f j x) (g x))
    (hh : ∀ x ∈ closedBall (0:ℂ) R, HasSum (fun j => rawTerm z f j x) (h x)) :
    HasSum (endpoint s z v f)
      (finitePart s v (fun x => Complex.exp (-z*x) * g x) -
        finitePart s v (fun x => Complex.exp (-z*x) * h x)) := by
  have hp : AnalyticOnNhd ℂ (fun x => Complex.exp (-z*x)) (closedBall (0:ℂ) R) :=
    fun _ _ => (analyticAt_const.mul analyticAt_id).cexp
  have hi := finitePart_hasSum_mul (f := interior s f) hs hv hR hp
    (fun j _ hx => interior_analytic s j (ha j _ hx)) hu hb hg
  have hr := finitePart_hasSum_mul (f := rawTerm z f) hs hv hR hp
    (fun j _ hx => rawTerm_analytic z j (ha j _ hx)) hw hc hh
  refine (hi.sub hr).congr_fun ?_
  intro j
  have hm (x : ℝ) (hx : x ∈ Icc (0:ℝ) v) : (x:ℂ) ∈ closedBall (0:ℂ) R := by
    rw [mem_closedBall,dist_zero_right,Complex.norm_of_nonneg hx.1]
    exact hx.2.trans hR.le
  rw [finitePart_iterD_endpoint hs h₀ hv z j (fun _ hx => ha j _ (hm _ hx)),add_sub_cancel_left]

end CLRT.Kummer
