module

public import CLRT.ABCMargin
public import CLRT.AngularFlat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# A single Gaussian envelope on both parts of the CLRT boundary

The flatness lemma supplies the estimate at large q. Only bounded
data remain below the intercept at bounded q. Above the intercept
the segment starts at y = 0, allowing the axis estimate.
-/

@[expose] public section
noncomputable section
open Set Filter Topology CLRT.Volterra
namespace CLRT.ABC

variable {s L ω : ℂ} {w : ℕ → ℝ → ℂ} {v D p a S K q y d r β c M T B : ℝ}

private theorem large_bound (h : Margin D v r β) (hl : L.re ≤ r)
    (hv : v ∈ Icc (0:ℝ) 1) (hM : 0 < M)
    (hb : ∀ U ∈ Icc (0:ℝ) q, ‖boundaryWeight s L c ω w v D q U‖ ≤
      M * Real.exp (-min (D*q) (v*U*L.re)/2 + M*Real.sqrt q))
    {U : ℝ} (hU : U ∈ Icc (0:ℝ) q) (hd : q-U ≤ d) :
    ‖Complex.exp (L*q/2) * boundaryWeight s L c ω w v D q U‖ ≤
      M*Real.exp (M^2/(1-β))*Real.exp (((1+β)/2)*(q+d)/2) := by
  rw [norm_mul,Complex.norm_exp,Complex.div_ofNat_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero]
  refine (mul_le_mul_of_nonneg_left (hb U hU) (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm,← Real.exp_add,mul_assoc M,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (h.boundary hl hv hU hd M)) hM.le

def compactBound (S K v p a T B r : ℝ) :=
  K*(((S+1+T*(S+1)^2)*B + (S+1)*(T+(T+B)))/2+1+v⁻¹)*
    Real.exp (r*(T+B+(T+B))/2)/p/a

private theorem compact_bound (h : Control s L ω w v D p a S K)
    (hr : L.re ≤ r) (hq : q ∈ Icc 0 T) (hy : y ∈ Icc 0 B) (hd : d ∈ Icc 0 (T+B)) :
    ‖mixedJ s L ω w v D q y d‖ ≤ compactBound S K v p a T B r := by
  have hS := (norm_nonneg _).trans h.scale
  have h₁ := h.length.1.trans_le (h.region.trans hr)
  have h₂ := h.coef
  have h₃ := h.pos
  have h₄ := h.weight
  have h₅ := h.angle.1
  obtain ⟨hq,hq'⟩ := hq
  obtain ⟨hy,hy'⟩ := hy
  obtain ⟨hd,hd'⟩ := hd
  have hT := hq.trans hq'
  have hb := hy.trans hy'
  refine (h.general hq hy hd hr).trans ?_
  unfold compactBound
  gcongr


def axisBound (S K v p a : ℝ) := K*((S+1)/2+1+v⁻¹)/p/a

private theorem axis_bound (h : Control s L ω w v D p a S K)
    (hm : Margin D v r β) (hr : L.re ≤ r) (hq : 0 ≤ q) (hd : q ≤ d) :
    ‖mixedJ s L ω w v D q 0 d‖ ≤ axisBound S K v p a * (1+(q+d)) *
      Real.exp (((1+β)/2)*(q+d)/2) := by
  have hS := (norm_nonneg _).trans h.scale
  have h₂ := h.coef
  have h₃ := h.pos
  have h₄ := h.weight
  have h₅ := h.angle.1
  have h₆ := hq.trans hd
  refine (h.axis hq hd hr).trans ?_
  have he : r*((1-v)*q+v*d) ≤ ((1+β)/2)*(q+d) :=
    (hm.axis_bound hq h₆).trans (mul_le_mul_of_nonneg_right
      (by linarith [hm.upper]) (by positivity))
  have hh : (S+1)*(q+d)/2+1+v⁻¹ ≤ ((S+1)/2+1+v⁻¹)*(1+(q+d)) := by
    linarith only [hS,hq,h₆,mul_nonneg (inv_nonneg.mpr h₅.le) (add_nonneg hq h₆)]
  unfold axisBound
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,
    mul_assoc K _ (1+(q+d))]
  gcongr


/-- A common constant for the two regions. -/
def major (S K v p a T B r M β : ℝ) :=
  max 1 (max (axisBound S K v p a)
    (max (compactBound S K v p a T B r) (M*Real.exp (M^2/(1-β)))))

theorem major_pos : 0 < major S K v p a T B r M β :=
  zero_lt_one.trans_le (le_max_left _ _)

/-- `eq:ABC`. Uniform domination of the boundary term at all q and
all residual energies. Setting d = 0 gives the reference bound. -/
theorem envelope (h : Control s L ω w v D p a S K)
    (hm : Margin D v r β) (hr : L.re ≤ r) (hq : 0 ≤ q) (hd : 0 ≤ d)
    (hc : c ∈ Ioc (0:ℝ) B) (hM : 0 < M)
    (hb : T ≤ q → ∀ U ∈ Icc (0:ℝ) q, ‖boundaryWeight s L c ω w v D q U‖ ≤
      M * Real.exp (-min (D*q) (v*U*L.re)/2 + M*Real.sqrt q)) :
    ‖mixedJ s L ω w v D q (Y c q d) d‖ ≤ major S K v p a T B r M β * (1+(q+d)) *
      Real.exp (((1+β)/2)*(q+d)/2) := by
  let H := major S K v p a T B r M β
  have hH : 0 < H := major_pos
  have h₀ : 1 ≤ 1+(q+d) := le_add_of_nonneg_right (by positivity)
  have hu : H ≤ H*(1+(q+d)) := le_mul_of_one_le_right hH.le h₀
  rcases le_total d (q+c) with hl|hl
  · have he : max (compactBound S K v p a T B r) (M*Real.exp (M^2/(1-β))) ≤ H :=
      (le_max_right _ _).trans (le_max_right _ _)
    rcases le_total T q with ht|ht
    · rw [mixedJ_boundary hc.1 hq ⟨hd,hl⟩ (Ioc_subset_Icc_self h.angle)]
      obtain ⟨hU,hUd⟩ := boundaryU_mem hc.1 hq ⟨hd,hl⟩
      exact (large_bound hm hr (Ioc_subset_Icc_self h.angle) hM (hb ht) hU hUd).trans
        (mul_le_mul_of_nonneg_right (((le_max_right _ _).trans he).trans hu)
          (Real.exp_pos _).le)
    · have hy : Y c q d ∈ Icc 0 B := by
        have hh := add_pos_of_nonneg_of_pos hq hc.1
        exact ⟨le_max_left _ _,max_le (hc.1.le.trans hc.2)
          ((mul_le_of_le_one_right hc.1.le (sub_le_self _ (div_nonneg hd hh.le))).trans hc.2)⟩
      have he' := compact_bound h hr ⟨hq,ht⟩ hy ⟨hd,hl.trans (add_le_add ht hc.2)⟩
      have hp := hm.lower
      exact (he'.trans (((le_max_left _ _).trans he).trans hu)).trans
        (le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr (by positivity)))
  · have hh := add_pos_of_nonneg_of_pos hq hc.1
    rw [Y,max_eq_left (mul_nonpos_of_nonneg_of_nonpos hc.1.le
      (sub_nonpos.mpr ((one_le_div hh).mpr hl)))]
    refine (axis_bound h hm hr hq ((le_add_of_nonneg_right hc.1.le).trans hl)).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)) (Real.exp_pos _).le

end CLRT.ABC
