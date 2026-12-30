module

public import CLRT.DirectionUpperCircle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Transferring integrated gain estimates to pointwise bounds in `sec:fisher`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
namespace CLRT.DirectionUpper

/-- A near maximizer on the sphere gives an entire cap of high values.
The first term is the minimum peak height required for the strip bound. -/
theorem transfer (ν : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ D : ℝ in atTop, ∀ H L K : ℝ,
      0 < H → 1 ≤ D*H → 0 ≤ L → 0 ≤ K →
      ∀ g : (Fin (ν+1) → ℝ) → ℝ, Integrable g (directions (ν+1)) →
      (∀ u, colSq u = 1 → g u ∈ Icc (0:ℝ) 1) →
      CircleControl g H (L*Real.exp (D*H)) →
      (∀ v, colSq v = 1 →
        (∫ u in cap v (aperture/D^2), g u ∂directions (ν+1)) ≤ K) →
      ∀ u, colSq u = 1 → g u ≤ L + C*D^ν*K := by
  obtain ⟨c,hc,ha⟩ := cap_lower ν aperture_range.1
  refine ⟨2/c,by positivity,?_⟩
  filter_upwards [ha,eventually_ge_atTop (1:ℝ)] with D hd hD
  intro H L K hH hs hl hk g hi hg hb hc' u hu
  have hpos := zero_lt_one.trans_le hD
  let A := g '' {u | colSq u = 1}
  let M := sSup A
  have hA : BddAbove A := by
    refine ⟨1,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact (hg _ hx).2
  have hm (x) (hx : colSq x = 1) : g x ∈ Icc (0:ℝ) M :=
    ⟨(hg _ hx).1,le_csSup hA ⟨x,hx,rfl⟩⟩
  apply (hm u hu).2.trans
  rcases le_or_gt M L with h|h
  · exact le_add_of_le_of_nonneg h (by positivity)
  have hM := hl.trans_lt h
  obtain ⟨_,⟨v,hv,rfl⟩,hvg⟩ := exists_lt_of_lt_csSup
    (show A.Nonempty from ⟨g u,u,hu,rfl⟩) (show 3*M/4 < sSup A by change _ < M; linarith)
  have hh : CircleControl g H (M*Real.exp (D*H)) := by
    intro x y hx hy hxy
    obtain ⟨f,hf,hr,hb'⟩ := hb _ _ hx hy hxy
    exact ⟨f,hf,hr,fun z hz => (hb' z hz).trans
      (mul_le_mul_of_nonneg_right h.le (Real.exp_pos _).le)⟩
  let S := cap v (aperture/D^2)
  have hw : (directions (ν+1)).real S * (M/2) ≤ K := by
    rw [← smul_eq_mul,← setIntegral_const]
    apply le_trans _ (hc' v hv)
    exact integral_mono_ae (integrable_const _) hi.integrableOn
      (((ae_restrict_of_ae (directions_unit 0)).and (ae_restrict_mem (cap_meas v _))).mono
        fun _ hx => cap_high hH hD hs hM.le hm hh hv hvg.le hx.1 hx.2)
  have he := (mul_le_mul_of_nonneg_right (hd v hv) (half_pos hM).le).trans
    (le_trans (le_of_eq (mul_assoc _ _ _)) (mul_le_mul_of_nonneg_left hw (by positivity)))
  apply le_add_of_nonneg_of_le hl
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hc]
  linarith only [he]

end CLRT.DirectionUpper
