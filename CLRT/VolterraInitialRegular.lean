module

public import CLRT.VolterraInitial
public import CLRT.VolterraDiagonal
import Mathlib.Tactic.FunProp

/-! Continuity and holomorphic parameter dependence of the initial kernel
in `eq:volterra`. -/

@[expose] public section
noncomputable section
open Set Metric
namespace CLRT.Volterra

variable {F s : ℂ → ℂ} {R C : ℝ} {U V : Set ℂ} {c : ℂ}

private theorem initial_geometry {y z : ℂ} {t : ℝ}
    (hy : ‖y‖ < R) (hz : ‖y‖ < z.re) (ht : t ∈ Icc (0:ℝ) 1) :
    (1-(t:ℂ))*y ∈ ball (0:ℂ) R ∧ 0 < (z-y).re ∧ 0 < (z-t*y).re := by
  have he : ‖(t:ℂ)*y‖ ≤ ‖y‖ := by
    rw [norm_mul,Complex.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  refine ⟨?_,?_,?_⟩
  · rw [mem_ball,dist_zero_right,norm_mul,show 1-(t:ℂ) = ↑(1-t:ℝ) by simp,
      Complex.norm_of_nonneg (sub_nonneg.mpr ht.2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ ht.1)).trans_lt hy
  · rw [Complex.sub_re]
    exact sub_pos.mpr ((Complex.re_le_norm _).trans_lt hz)
  · rw [Complex.sub_re]
    exact sub_pos.mpr ((Complex.re_le_norm _).trans_lt (he.trans_lt hz))

private theorem initial_comp (hC : 0 ≤ C) (hf : AnalyticOnNhd ℂ F (ball (0:ℂ) R))
    (hF : ∀ w ∈ ball (0:ℂ) R, ‖F w‖ ≤ C) {z y : ℂ → ℂ} {p : ℂ} {t : ℝ}
    (hs : AnalyticAt ℂ s p) (hz : AnalyticAt ℂ z p) (hy : AnalyticAt ℂ y p)
    (ht : t ∈ Icc (0:ℝ) 1)
    (hdom : ‖y p‖ < R ∧ ‖y p‖ < (z p).re ∧ D (s p) (z p) c (y p) ≠ 0) :
    AnalyticAt ℂ (fun w => initial F (s w) (z w) c (y w) t) p := by
  obtain ⟨hr,hl,hu⟩ := initial_geometry hdom.1 hdom.2.1 ht
  exact (rawEntry_curve hC hf hF c 0 0 hs hz hy analyticAt_const hr hl hu).div
    (D_comp hs hz analyticAt_const hy) hdom.2.2

/-- `eq:volterra`. Joint continuity of the divided initial kernel on the
product domain, with separate analyticity in the scale and lag. The real
integration variable may equal either endpoint. -/
theorem initial_regular (hC : 0 ≤ C) (hf : AnalyticOnNhd ℂ F (ball (0:ℂ) R))
    (hF : ∀ w ∈ ball (0:ℂ) R, ‖F w‖ ≤ C)
    (hU : IsOpen U) (hV : IsOpen V) (hs : AnalyticOnNhd ℂ s U)
    (hdom : ∀ z ∈ U, ∀ y ∈ V, ‖y‖ < R ∧ ‖y‖ < z.re ∧ D (s z) z c y ≠ 0) :
    ContinuousOn (fun p : ℂ × ℂ × ℝ => initial F (s p.1) p.1 c p.2.1 p.2.2)
      (U ×ˢ V ×ˢ Icc (0:ℝ) 1) ∧
    (∀ z ∈ U, ∀ t ∈ Icc (0:ℝ) 1, AnalyticOnNhd ℂ (fun y => initial F (s z) z c y t) V) ∧
    (∀ y ∈ V, ∀ t ∈ Icc (0:ℝ) 1, AnalyticOnNhd ℂ (fun z => initial F (s z) z c y t) U) := by
  refine ⟨?_,?_,?_⟩
  · intro p hp
    obtain ⟨hy,hz,hn⟩ := hdom p.1 hp.1 p.2.1 hp.2.1
    obtain ⟨hr,hl,hu⟩ := initial_geometry hy hz hp.2.2
    have hs' : ContinuousAt (fun q : ℂ × ℂ × ℝ => s q.1) p :=
      (hs p.1 hp.1).continuousAt.comp continuousAt_fst
    have hq : ContinuousAt (fun q : ℂ × ℂ × ℝ => (q.1,c,q.2.1)) p := by fun_prop
    have hp' : ContinuousAt (fun q : ℂ × ℂ × ℝ => (s q.1,q.1,c,q.2.1)) p :=
      hs'.prodMk_nhds hq
    have hd : ContinuousAt (fun q : ℂ × ℂ × ℝ => D (s q.1) q.1 c q.2.1) p :=
      (D_joint (s p.1,p.1,c,p.2.1)).continuousAt.comp
        (f := fun q : ℂ × ℂ × ℝ => (s q.1,q.1,c,q.2.1)) hp'
    have hraw := rawEntry_joint hC hf hF 0 0 hs' continuousAt_fst
      (c := fun _ => c) (x := fun q => q.2.1) (t := fun q => (q.2.2:ℂ))
      continuousAt_const (by fun_prop) (by fun_prop) hr hl hu
    exact (hraw.div hd hn).continuousWithinAt
  · intro z hz t ht
    apply DifferentiableOn.analyticOnNhd _ hV
    intro y hy
    exact (initial_comp hC hf hF (s := fun _ => s z) (z := fun _ => z) (y := id)
      (p := y) analyticAt_const analyticAt_const analyticAt_id ht
      (hdom z hz y hy)).differentiableAt.differentiableWithinAt
  · intro y hy t ht
    apply DifferentiableOn.analyticOnNhd _ hU
    intro z hz
    exact (initial_comp hC hf hF (z := id) (y := fun _ => y)
      (hs z hz) analyticAt_id analyticAt_const ht (hdom z hz y hy)).differentiableAt.differentiableWithinAt

end CLRT.Volterra
