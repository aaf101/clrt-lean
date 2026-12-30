module

public import CLRT.ABCDefs
public import CLRT.ABCEnvelope
public import CLRT.ABCAnalytic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The analytic right side of `eq:ABC`

The two evaluations entering the difference have a common integrable
envelope over the entire scale domain. No upper moment of the test
difference is used in obtaining that envelope.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory CLRT.Volterra
namespace CLRT.ABC

/-- The contribution evaluated at the boundary minus the reference
value, before multiplying by the test difference. -/
def rightKernel (n : ℕ) (α : ℝ) (s L ω : ℂ) (w : ℕ → ℝ → ℂ) (v D q d : ℝ) :=
  let c := knownCritical n α q
  mixedJ s L ω w v D q (Y c q d) d - mixedJ s L ω w v D q c 0

/-- The right side of `eq:ABC`. -/
def right (n : ℕ) (α : ℝ) (ψ φ : Test (Columns (n+2))) (s L ω : ℂ)
    (w : ℕ → ℝ → ℂ) (v D : ℝ) :=
  ∫ p, (↑(ψ.reject p - φ.reject p):ℂ) *
    rightKernel n α s L ω w v D (colSq p.2) (dStat p) ∂columnsLaw 0 0

variable {α v D p a S K r β M T : ℝ} {n : ℕ}
  {V : Set ℂ} {s F : ℂ → ℂ} {w : ℂ → ℕ → ℝ → ℂ} {c L ν ε : ℝ}

private theorem right_measurable (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    {s z ω : ℂ} {w : ℕ → ℝ → ℂ}
    (hm : Continuous (fun x : ℝ × ℝ × ℝ => mixedJ s z ω w v D x.1 x.2.1 x.2.2)) :
    Measurable (fun x : ℝ × ℝ × ℝ => rightKernel n α s z ω w v D x.1 x.2.2) := by
  have hc := knownCritical_measurable n hα
  let q : ℝ × ℝ × ℝ → ℝ := Prod.fst
  let d : ℝ × ℝ × ℝ → ℝ := fun x => x.2.2
  have hq : Measurable q := measurable_fst
  have hd : Measurable d := measurable_snd.comp measurable_snd
  have hc' := hc.comp hq
  have hy : Measurable (fun x => Y (knownCritical n α (q x)) (q x) (d x)) :=
    measurable_const.sup (hc'.mul (measurable_const.sub (hd.div (hq.add hc'))))
  have h₁ := hm.measurable.comp (hq.prodMk (hy.prodMk hd))
  have h₂ := hm.measurable.comp (hq.prodMk (hc'.prodMk (measurable_const (a := (0:ℝ)))))
  exact h₁.sub h₂

private theorem right_bound (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    {s z ω : ℂ} {w : ℕ → ℝ → ℂ}
    (h : Control s z ω w v D p a S K) (hm : Margin D v r β)
    (hr : z.re ≤ r) (hM : 0 < M)
    (hb : ∀ q ≥ T, ∀ U ∈ Icc (0:ℝ) q,
      ‖boundaryWeight s z (knownCritical n α q) ω w v D q U‖ ≤
        M * Real.exp (-min (D*q) (v*U*z.re)/2 + M*Real.sqrt q))
    (q y d : ℝ) (hq : 0 ≤ q) (hy : 0 ≤ y) (hd : 0 ≤ d) :
    ‖rightKernel n α s z ω w v D q d‖ ≤
      (2*major S K v p a T (knownCritical n α 0) r M β) *
      (1+(q+y+d))^1 * Real.exp (((1+β)/2)*(q+y+d)/2) := by
  have hc : knownCritical n α q ∈ Ioc (0:ℝ) (knownCritical n α 0) :=
    ⟨critical_positive n hα _,FirstOrder.cutoff_upper (n+1) hα q⟩
  have h₁ := envelope h hm hr hq hd hc hM (hb q)
  have h₂ := envelope h hm hr hq (le_refl (0:ℝ)) hc hM (hb q)
  rw [Y,zero_div,sub_zero,mul_one,max_eq_right hc.1.le,add_zero] at h₂
  have hp := hm.lower
  have hh := major_pos (S := S) (K := K) (v := v) (p := p) (a := a) (T := T)
    (B := knownCritical n α 0) (r := r) (M := M) (β := β)
  rw [pow_one,mul_assoc (2:ℝ),mul_assoc (2:ℝ),two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h₁.trans (by gcongr <;> linarith))
    (h₂.trans (by gcongr <;> linarith)))


/-- `eq:ABC`. The right side is holomorphic throughout the common
neighborhood, even at scales exceeding one. -/
theorem right_analytic (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (h : Branch V s c L) (hw : Solution V F s w c D ν ε)
    (hv : 0 < v) (he : v * (1 + Real.exp ε) < 1) (hd : 0 < D)
    (ho : ∀ z ∈ V, 0 < (exponent ν z).re)
    (hm : Margin D v r β) (hr : ∀ z ∈ V, z.re ≤ r)
    (hu : ∀ z ∈ V, Control (s z) z (exponent ν z) (w z) v D p a S K)
    (hM : 0 < M)
    (hb : ∀ q ≥ T, ∀ z ∈ V, ∀ U ∈ Icc (0:ℝ) q,
      ‖boundaryWeight (s z) z (knownCritical n α q) (exponent ν z) (w z) v D q U‖ ≤
        M * Real.exp (-min (D*q) (v*U*z.re)/2 + M*Real.sqrt q))
    (ψ φ : Test (Columns (n+2))) :
    AnalyticOnNhd ℂ (fun z => right n α ψ φ (s z) z (exponent ν z) (w z) v D) V := by
  refine analytic_cols_poly ψ φ h.opened
    (F := fun z q _ d => rightKernel n α (s z) z (exponent ν z) (w z) v D q d)
    (H := 2*major S K v p a T (knownCritical n α 0) r M β)
    (a := (1+β)/2) (by linarith [hm.upper]) 1 ?_ ?_ ?_
  · exact fun z hz => right_measurable n hα (mixedJ_continuous h hw hv he hd ho hz)
  · intro q y d _ _ _
    exact (mixedJ_analytic h hw hv he hd ho q (Y (knownCritical n α q) q d) d).sub
      (mixedJ_analytic h hw hv he hd ho q (knownCritical n α q) 0)
  · intro z hz
    exact right_bound n hα (hu z hz) hm (hr z hz) hM (fun q hq => hb q hq z hz)

end CLRT.ABC
