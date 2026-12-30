module

public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Group.Integral

@[expose] public section
noncomputable section
open MeasureTheory Set Metric
namespace CLRT.Upper

/-- `sec:logproof`. Local coordinates for the mixed mean and angle,
equipped with the product maximum norm. -/
abbrev E (k : ℕ) := (Fin k → ℝ) × ℝ

variable {k : ℕ}

/-- `sec:logproof`. The local integral is taken over a fixed unit ball,
without dividing by its volume. -/
def localAvg (g : E k → ℝ) (p : E k) (t : ℝ) :=
  ∫ x in closedBall (0 : E k) 1, g (p + t • x)

/-- `sec:logproof`. The normalization is strictly positive. -/
theorem unit_volume_pos (k : ℕ) : 0 < volume.real (closedBall (0 : E k) 1) :=
  ENNReal.toReal_pos (measure_closedBall_pos _ _ zero_lt_one).ne' measure_closedBall_lt_top.ne

/-- `sec:logproof`. At zero scale the integral is point evaluation
multiplied by the volume of the unit ball. -/
theorem local_zero (g : E k → ℝ) (p : E k) :
    localAvg g p 0 = volume.real (closedBall (0 : E k) 1) * g p := by
  simp only [localAvg,zero_smul,add_zero,setIntegral_const,smul_eq_mul]

/-- `sec:logproof`. Rewriting the local integral at a positive scale as an
ordinary integral over the corresponding ball in parameter space. -/
theorem local_scaled (g : E k → ℝ) (p : E k) {t : ℝ} (ht : 0 < t) :
    t^(k+1) * localAvg g p t = ∫ x in closedBall p t, g x := by
  let : (volume : Measure (E k)).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure (Fin k → ℝ)).prod volume).IsAddHaarMeasure
  let F := (closedBall p t).indicator g
  have hmem (x : E k) : p + t • x ∈ closedBall p t ↔ x ∈ closedBall (0 : E k) 1 := by
    rw [mem_closedBall, mem_closedBall, add_comm p, dist_add_self_left, dist_zero_right,
      norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    exact mul_le_iff_le_one_right ht
  have he : localAvg g p t = ∫ x : E k, F (p + t • x) := by
    rw [localAvg, ← integral_indicator measurableSet_closedBall]
    exact integral_congr_ae (ae_of_all _ fun x => by simp [F, Set.indicator, hmem x])
  have hd : Module.finrank ℝ (E k) = k+1 := by
    unfold E
    rw [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin, Module.finrank_self]
  have hscale := Measure.integral_comp_smul_of_nonneg volume (fun x : E k => F (p+x)) t (hR := ht.le)
  rw [he, hscale, hd, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ht.ne'),
    one_mul, integral_add_left_eq_self]
  exact integral_indicator measurableSet_closedBall

/-- `sec:logproof`. A nonnegative local integral is bounded after rescaling
by the integral over any measurable set containing the ball. -/
theorem local_le (g : E k → ℝ) (p : E k) {t : ℝ} (ht : 0 < t) {A : Set (E k)}
    (hA : MeasurableSet A) (hs : closedBall p t ⊆ A) (hi : IntegrableOn g A)
    (hg : ∀ x ∈ A, 0 ≤ g x) :
    t^(k+1) * localAvg g p t ≤ ∫ x in A, g x := by
  rw [local_scaled g p ht]
  apply setIntegral_mono_set hi
  · filter_upwards [ae_restrict_mem hA] with x hx
    exact hg x hx
  · exact ae_of_all _ (fun _ hx => hs hx)

end CLRT.Upper
