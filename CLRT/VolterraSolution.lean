module

public import CLRT.VolterraHigherDomain
public import CLRT.VolterraParameter
public import CLRT.VolterraInitial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Solution of all Volterra rows from a single zeroth row

The exponent and first angular parameter are kept tied to the
mixture scale. Each bound is independent of the index and time.
-/

@[expose] public section
noncomputable section
open Set Metric CLRT.Kummer
namespace CLRT.Volterra

/-- Exponent of the mixing density in `lem:flat`. -/
def exponent (ν : ℝ) (z : ℂ) := z*ν/2

/-- The scalar equation with the singularity removed in `eq:volterra`. -/
structure Seed (U : Set ℂ) (F s : ℂ → ℂ) (g : ℂ → ℝ → ℂ)
    (c d ν a H : ℝ) : Prop where
  apos : 0 < a
  hpos : 0 < H
  omega : ∀ z ∈ U, a ≤ (exponent ν z).re
  diagonal : ∀ z ∈ U, ∀ y ∈ Icc (0:ℝ) d, D (s z) z c y ≠ 0
  cont : ∀ z ∈ U, Continuous (g z)
  one : ∀ z ∈ U, g z 0 = 1
  bound : ∀ z ∈ U, ∀ x ∈ Icc 0 d, ‖g z x‖ ≤ H
  analytic : ∀ x ∈ Icc 0 d, AnalyticOnNhd ℂ (fun z => g z x) U
  real : ∀ t : ℝ, (t:ℂ) ∈ U → ∀ x ∈ Icc 0 d, (g t x).im = 0
  eqn : ∀ z ∈ U, ∀ x ∈ Icc 0 d,
    g z x = ∫ t in (0:ℝ)..1, (t:ℂ)^(exponent ν z-1) *
      initial F (s z) z c x t * g z (t*x)

/-- `eq:volterra` and all weight requirements in `lem:flat`. -/
structure Solution (U : Set ℂ) (F s : ℂ → ℂ) (w : ℂ → ℕ → ℝ → ℂ)
    (c d ν ε : ℝ) : Prop where
  cont : ∀ z ∈ U, ∀ n, ContinuousOn (w z n) (Icc 0 d)
  analytic : ∀ n, ∀ x ∈ Icc 0 d, AnalyticOnNhd ℂ (fun z => w z n x) U
  real : ∀ t : ℝ, (t:ℂ) ∈ U → ∀ n, ∀ x ∈ Icc 0 d, (w t n x).im = 0
  initial : ∀ z ∈ U, ∀ n, w z n 0 = if n = 0 then 1 else 0
  growth : ∃ B : ℝ, 0 < B ∧ ∀ z ∈ U, ∀ n, ∀ x ∈ Icc 0 d,
    ‖w z n x‖ ≤ B * Real.exp (ε*n)
  equation : ∀ z ∈ U, ∀ n, ∀ x ∈ Icc 0 d, Equation F (s z) z c (exponent ν z) (w z) n x

variable {U : Set ℂ} {s F : ℂ → ℂ} {g : ℂ → ℝ → ℂ} {c d L ε C J R A a H ν : ℝ}

theorem analytic_exponent (ν : ℝ) (U : Set ℂ) : AnalyticOnNhd ℂ (exponent ν) U :=
  fun _ _ => (analyticAt_id.mul analyticAt_const).div analyticAt_const two_ne_zero

theorem Seed.family (h : Seed U F s g c d ν a H) (hs : Branch U s c L)
    (hp : Higher U F s c d ε C J) (he : 0 < ε)
    (hR : d < R) (hA : 0 ≤ A) (hf : AnalyticOnNhd ℂ F (ball (0:ℂ) R))
    (hF : ∀ z ∈ ball (0:ℂ) R, ‖F z‖ ≤ A) :
    Family U (fun z => movingRows F (s z) z c) (exponent ν) g d C (ε/2) a H where
  opened := hs.opened
  apos := h.apos
  exponent := analytic_exponent _ _
  seed := h.analytic
  point z hz := ⟨hp.cp,by positivity,h.apos,h.omega z hz,h.hpos.le,(h.cont z hz).continuousOn,
    h.bound z hz,movingRows_continuous hA hf hF hR (hp.left z hz) (hp.nonzero hz),hp.rows z hz⟩
  kernel _ _ _ _ _ hx _ ht z hz :=
    movingRows_curve hA hf hF (L := id) hR (hp.left z hz) (hp.nonzero hz)
      hx ht _ _ (hs.analytic z hz) analyticAt_id

private theorem diag_nonzero (hp : Higher U F s c d ε C J)
    {z : ℂ} (hz : z ∈ U) {x : ℝ} (hx : x ∈ Icc 0 d) (n : ℕ) :
    diag (s z) (z-x) c n ≠ 0 := by
  rw [diag]
  split
  · exact one_ne_zero
  · exact hp.nonzero hz x hx n (Nat.pos_of_ne_zero ‹_›)

private theorem weight_continuous (hp : Higher U F s c d ε C J)
    {z : ℂ} (hz : z ∈ U)
    (h : Controlled (movingRows F (s z) z c) (exponent ν z) (g z) d C (ε/2) a H) (n : ℕ) :
    ContinuousOn (weights F (s z) z c (exponent ν z) (g z) n) (Icc 0 d) := by
  have hc : Continuous (fun x : ℝ => diag (s z) (z-x) c n) := by
    rw [continuous_iff_continuousAt]
    intro x
    exact (diag_joint n (s z,z-x,c)).continuousAt.comp
      (f := fun y : ℝ => (s z,z-y,(c:ℂ))) (by fun_prop)
  exact (h.continuous_solve n).div hc.continuousOn (fun _ hx => diag_nonzero hp hz hx n)

private theorem weight_analytic (hs : Branch U s c L) (hp : Higher U F s c d ε C J)
    (h : Family U (fun z => movingRows F (s z) z c) (exponent ν) g d C (ε/2) a H)
    (n : ℕ) {x : ℝ} (hx : x ∈ Icc 0 d) :
    AnalyticOnNhd ℂ (fun z => weights F (s z) z c (exponent ν z) (g z) n x) U := by
  intro z hz
  have ha : AnalyticAt ℂ (fun w => diag (s w) (w-x) c n) z :=
    (diag_joint n (s z,z-x,c)).comp (f := fun w => (s w,w-x,(c:ℂ)))
      ((hs.analytic z hz).prod ((analyticAt_id.sub analyticAt_const).prod analyticAt_const))
  exact (h.analytic_solve n hx z hz).div ha (diag_nonzero hp hz hx n)

theorem exponent_real (ν t : ℝ) : (exponent ν t).im = 0 := by
  rw [exponent,← Complex.ofReal_mul,← Complex.ofReal_ofNat 2,
    ← Complex.ofReal_div,Complex.ofReal_im]

/-- Recover all entries for `eq:volterra` from a single normalized
seed. This includes the coefficient equations for n = 0 and η = 0. -/
theorem Seed.solution (h : Seed U F s g c d ν a H) (hs : Branch U s c L)
    (hp : Higher U F s c d ε C J) (he : 0 < ε) (hd : d ∈ Icc (0:ℝ) 1)
    (hR : d < R) (hA : 0 ≤ A) (hf : AnalyticOnNhd ℂ F (ball (0:ℂ) R))
    (hF : ∀ z ∈ ball (0:ℂ) R, ‖F z‖ ≤ A)
    (hr : ∀ x ∈ Icc (0:ℝ) d, (F x).im = 0) :
    Solution U F s (fun z => weights F (s z) z c (exponent ν z) (g z)) c d ν ε := by
  have hh := h.family hs hp he hR hA hf hF
  refine ⟨fun z hz => weight_continuous hp hz (hh.point z hz),
    fun n _ hx => weight_analytic hs hp hh n hx,?_,?_,?_,?_⟩
  · intro t ht n x hx
    have hh' := weights_real hr (s t).re t c (hp.left t ht)
      (exponent_real ν t) (h.real _ ht) n hx
    rw [hs.real_value ht] at hh'
    exact hh'
  · intro z hz n
    by_cases hn : n = 0
    · subst n
      exact (weights_seed (hh.point z hz) ⟨le_rfl,hd.1⟩).trans (h.one z hz)
    · simpa only [ite_eq_right hn] using
        weights_initial (hh.point z hz) hd.1 (Nat.pos_of_ne_zero hn)
  · have hj := zero_lt_one.trans_le hp.jp
    have hH := h.hpos
    refine ⟨J * H * 2 * Real.exp ((speed C a*d)^2/(2*ε)),by positivity,?_⟩
    exact fun z hz n x hx => weights_bound (hh.point z hz) hp.jp hx
      (hp.lower z hz x hx n) he (mul_le_of_le_one_right (by positivity) hd.2)
  · intro z hz n x hx
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · exact equation_initial (hs.zero z hz) (h.diagonal z hz) (hh.point z hz)
        hx (h.eqn z hz x hx)
    · exact weights_equation (hh.point z hz) hn hx (hp.nonzero hz x hx n hn)

end CLRT.Volterra
