module

public import CLRT.PlugVolume
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
namespace CLRT.Plug
open Real Conditional Estimated
variable {k m n : ℕ} {A B K R S : Mat} {x z y a b u v : ℝ}

variable {d : ℝ} {E : Mat}

def sqF (E : Mat) := E.1^2 + 2*E.2.1^2 + E.2.2^2

def ball (d : ℝ) := {E | sqF E ≤ d^2}

def noise (d : ℝ) : Measure Mat := volume.restrict (ball d)

theorem ball_closed (d : ℝ) : IsClosed (ball d) :=
  isClosed_le (show Continuous sqF by unfold sqF; fun_prop) continuous_const

theorem norm_ball (hd : 0 ≤ d) (he : E ∈ ball d) : ‖E‖ ≤ d := by
  change E.1^2+2*E.2.1^2+E.2.2^2 ≤ d^2 at he
  simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff]
  refine ⟨?_,?_,?_⟩ <;> rw [← sq_le_sq₀ (abs_nonneg _) hd,sq_abs] <;>
    linarith only [he,sq_nonneg E.1,sq_nonneg E.2.1,sq_nonneg E.2.2]

theorem ball_compact (d : ℝ) : IsCompact (ball d) := by
  refine (isCompact_closedBall (0:Mat) |d|).of_isClosed_subset (ball_closed d) ?_
  intro E he
  rw [Metric.mem_closedBall,dist_zero_right]
  exact norm_ball (abs_nonneg d) (by simpa [ball] using he)

instance (d : ℝ) : IsFiniteMeasure (noise d) := by
  rw [noise]
  exact ⟨by rw [Measure.restrict_apply_univ]; exact (ball_compact d).measure_lt_top⟩

theorem noise_ne (hd : 0 < d) : (noise d) ≠ 0 := by
  have ho : IsOpen {E | sqF E < d^2} :=
    isOpen_lt (show Continuous sqF by unfold sqF; fun_prop) continuous_const
  have hp := ho.measure_pos volume ⟨0,by simpa [sqF] using sq_pos_of_pos hd⟩
  have h : 0 < volume (ball d) := hp.trans_le (measure_mono (show {E | sqF E < d^2} ⊆ ball d from fun E h => (show sqF E < d^2 from h).le))
  exact fun hz => by rw [← Measure.restrict_apply_univ,show volume.restrict (ball d) = 0 from hz] at h; simp at h

theorem noise_mem (d : ℝ) : ∀ᵐ E ∂noise d, E ∈ ball d :=
  ae_restrict_mem (ball_closed d).measurableSet

def spin (u v : ℝ) (E : Mat) : Mat :=
  (quad E u v, -u*v*E.1+(u^2-v^2)*E.2.1+u*v*E.2.2, quad E (-v) u)

theorem spin_sq (h : u^2+v^2 = 1) (E : Mat) : sqF (spin u v E) = sqF E := by
  calc
    _ = (u^2+v^2)^2 * sqF E := by unfold sqF spin quad; ring
    _ = _ := by rw [h,one_pow,one_mul]

theorem spin_volume (h : u^2+v^2 = 1) : Measure.map (spin u v) volume = volume := by
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    !![u^2,2*u*v,v^2;-u*v,u^2-v^2,u*v;v^2,-2*u*v,u^2]
  have hd : M.det = 1 := by
    rw [show M.det = (u^2+v^2)^3 by simp [M,Matrix.det_fin_three]; ring,h,one_pow]
  have he : spin u v = fun E => triple (M.mulVec (triple.symm E)) := by
    funext E
    simp [triple,spin,quad,M]
    constructor <;> [ring; constructor <;> ring]
  rw [he,triple_volume M (hd.symm ▸ one_ne_zero),hd]
  simp

theorem spin_measurable (u v : ℝ) : Measurable (spin u v) := by
  unfold spin quad; fun_prop

theorem spin_noise (h : u^2+v^2 = 1) (d : ℝ) : Measure.map (spin u v) (noise d) = noise d := by
  have he : spin u v ⁻¹' ball d = ball d := by ext E; simp [ball,spin_sq h]
  unfold noise
  conv => lhs; rw [← he,←Measure.restrict_map (spin_measurable _ _) (ball_closed d).measurableSet,
    spin_volume h]

end CLRT.Plug
