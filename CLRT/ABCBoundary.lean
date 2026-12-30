module

public import CLRT.ABCPhaseDefs
public import CLRT.AngularFlatError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The reference and boundary kernels in `eq:ABC`

A single angular kernel covers the curved part of the boundary and
the reference point. The case above the boundary intercept has y = 0
and requires its own estimate.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory CLRT.Kummer CLRT.Volterra
namespace CLRT.ABC

/-- The outer integral of the finite part as in `eq:ABC`. -/
def mixedJ (s L ω : ℂ) (w : ℕ → ℝ → ℂ) (v D q y d : ℝ) :=
  ∫ ξ in (0:ℝ)..D, (ξ:ℂ)^(ω-1) *
    finitePart s v (fun x => amplitude s (fun m => w m ξ) x * J (L-ξ) q y d x)

theorem J_factor {q y d c U : ℝ} (h₁ : y+d = q+c-U) (h₂ : q*y = c*U)
    (l : ℂ) (x : ℝ) :
    J l q y d x = Complex.exp (l*q/2) * AngularMixture.KC l x c U := by
  rw [J,AngularMixture.KC,h₁,mul_assoc (x*(1-x)) q y,h₂,mul_comm (x*(1-x)),← mul_assoc,
    ← mul_assoc,← Complex.exp_add]
  push_cast
  ring_nf


/-- `eq:ABC`. The exact factor multiplying the expression bounded
in the flatness lemma, including the finite-part correction. -/
theorem mixedJ_factor {q y d c U v : ℝ} (h₁ : y+d = q+c-U) (h₂ : q*y = c*U)
    (hc : 0 ≤ c) (hU : 0 ≤ U) (hv : v ∈ Icc (0:ℝ) 1)
    (s L ω : ℂ) (w : ℕ → ℝ → ℂ) (D : ℝ) :
    mixedJ s L ω w v D q y d =
      Complex.exp (L*q/2) * boundaryWeight s L c ω w v D q U := by
  rw [mixedJ,boundaryWeight_real s L ω w hc hU hv,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro ξ _
  have he : Complex.exp ((L-ξ)*q/2) =
      Complex.exp (L*q/2) * (Real.exp (-q*ξ/2):ℂ) := by
    rw [Complex.ofReal_exp,← Complex.exp_add]
    push_cast
    ring_nf
  simp_rw [J_factor h₁ h₂,mul_left_comm (amplitude _ _ _) (Complex.exp _),
    finitePart_const_mul,he]
  ring

/-- `eq:ABC`. The reference point corresponds to U = q. -/
theorem mixedJ_reference {q c v : ℝ} (hc : 0 ≤ c) (hq : 0 ≤ q) (hv : v ∈ Icc (0:ℝ) 1)
    (s L ω : ℂ) (w : ℕ → ℝ → ℂ) (D : ℝ) :
    mixedJ s L ω w v D q c 0 =
      Complex.exp (L*q/2) * boundaryWeight s L c ω w v D q q :=
  mixedJ_factor (by ring) (mul_comm _ _) hc hq hv s L ω w D


def Y (c q d : ℝ) := max 0 (c*(1-d/(q+c)))

def boundaryU (c q d : ℝ) := q*(1-d/(q+c))

theorem boundaryU_mem {q c d : ℝ} (hc : 0 < c) (hq : 0 ≤ q) (hd : d ∈ Icc 0 (q+c)) :
    boundaryU c q d ∈ Icc 0 q ∧ q-boundaryU c q d ≤ d := by
  have hh := add_pos_of_nonneg_of_pos hq hc
  have hp := div_nonneg hd.1 hh.le
  have hu := (div_le_one hh).mpr hd.2
  unfold boundaryU
  refine ⟨⟨mul_nonneg hq (sub_nonneg.mpr hu),mul_le_of_le_one_right hq
    (sub_le_self _ hp)⟩,?_⟩
  rw [mul_sub,mul_one,sub_sub_cancel,← mul_div_assoc,div_le_iff₀ hh]
  nlinarith only [mul_nonneg hd.1 hc.le]

/-- `eq:ABC`. The curved part of the boundary corresponds to
U = q(1−d/(q+c)), including either endpoint. -/
theorem mixedJ_boundary {q c v d : ℝ} (hc : 0 < c) (hq : 0 ≤ q) (hd : d ∈ Icc 0 (q+c))
    (hv : v ∈ Icc (0:ℝ) 1) (s L ω : ℂ) (w : ℕ → ℝ → ℂ) (D : ℝ) :
    mixedJ s L ω w v D q (Y c q d) d =
      Complex.exp (L*q/2) * boundaryWeight s L c ω w v D q (boundaryU c q d) := by
  have hh := add_pos_of_nonneg_of_pos hq hc
  rw [Y,max_eq_right (mul_nonneg hc.le (sub_nonneg.mpr ((div_le_one hh).mpr hd.2)))]
  refine mixedJ_factor ?_ ?_ hc.le (boundaryU_mem hc hq hd).1.1 hv s L ω w D
  · unfold boundaryU
    field_simp
    ring
  · unfold boundaryU
    ring

end CLRT.ABC
