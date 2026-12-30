module

public import CLRT.UpperAveragePath
public import CLRT.UpperAverageDisk
public import CLRT.UpperComplex

/-!
# Analytic continuation of local averages by rescaling the neighborhood

The scale variable is complex. A factor of degree k+1 absorbs the
Jacobian in the real-variable bound. Maximum modulus then recovers the
value at the center without paying a fixed fraction of the exponent.
-/

@[expose] public section
noncomputable section
open MeasureTheory Metric Set Filter Topology
namespace CLRT.Upper

variable {k : ℕ} {R : ℝ} {ψ φ : Test (Columns k)}

def envelope (k : ℕ) (M : ℝ) :=
  Real.exp (k * ((2*M+M^2)^2+M^2) / 2)

private theorem local_entire (p : E k) (hp : colSq p.1 ≤ R^2) (hr : |p.2| ≤ 1)
    (hR : 1 ≤ R) (g : (Fin k → ℂ) → (Fin k → ℂ) → ℂ)
    (hm : Measurable (Function.uncurry g))
    (hd : ∀ {s t : ℂ → Fin k → ℂ}, Differentiable ℂ s → Differentiable ℂ t →
      Differentiable ℂ (fun z => g (s z) (t z)))
    (hb : ∀ s t, ‖g s t‖ ≤ Real.exp ((colSq (fun i => (s i).im) +
      colSq (fun i => (t i).im))/2)) :
    Differentiable ℂ (fun z => ∫ x in closedBall (0 : E k) 1,
      g (first R p x z) (second R p x z)) := by
  let μ : Measure (E k) := volume.restrict (closedBall (0 : E k) 1)
  let F := fun z x => g (first R p x z) (second R p x z)
  have hf (z : ℂ) : Measurable (F z) := by
    refine hm.comp (f := fun x => (first R p x z,second R p x z)) ?_
    unfold first second
    fun_prop
  have he (x : E k) : Differentiable ℂ (fun z => F z x) := by
    apply hd (s := first R p x) (t := second R p x)
    · unfold first second; fun_prop
    · unfold second; fun_prop
  have hu : AnalyticOnNhd ℂ (fun z => ∫ x, F z x ∂μ) univ := by
    refine analytic_integral_on isOpen_univ (fun z => (hf z).aestronglyMeasurable)
      (fun x => (he x).differentiableOn) ?_
    intro z _
    have hi : IsFiniteMeasure μ :=
      ⟨by simp only [μ,Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
    refine ⟨fun _ => envelope k (‖z‖+1),integrable_const _,
      ball z 1,ball_mem_nhds _ zero_lt_one,?_⟩
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
    intro w hw
    have hw' : ‖w‖ ≤ ‖z‖+1 := by
      have hh := dist_triangle w z 0
      rw [dist_zero_right,dist_zero_right] at hh
      linarith only [hh,mem_ball.mp hw]
    exact (hb _ _).trans (Real.exp_le_exp.mpr (imaginary_bounds p x hp hr hR hx hw'))
  exact fun z => (hu z (mem_univ _)).differentiableAt


def averageBound (k : ℕ) := envelope k 1 * volume.real (closedBall (0 : E k) 1)

theorem averageBound_pos (k : ℕ) : 0 < averageBound k :=
  mul_pos (Real.exp_pos _) (unit_volume_pos _)

private theorem local_extension (p : E k) (hp : colSq p.1 ≤ R^2) (hr : |p.2| ≤ 1)
    (hR : 1 ≤ R) (g : (Fin k → ℂ) → (Fin k → ℂ) → ℂ)
    (hm : Measurable (Function.uncurry g))
    (hd : ∀ {s t : ℂ → Fin k → ℂ}, Differentiable ℂ s → Differentiable ℂ t →
      Differentiable ℂ (fun z => g (s z) (t z)))
    (hb : ∀ s t, ‖g s t‖ ≤ Real.exp ((colSq (fun i => (s i).im) +
      colSq (fun i => (t i).im))/2))
    (hg : ∀ s t : Fin k → ℝ, g (fun i => (s i:ℂ)) (fun i => (t i:ℂ)) =
      ↑(Rates.gain (columnsLaw s t) ψ φ)) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      (∀ z ∈ closedBall (0:ℂ) 1, ‖f z‖ ≤ averageBound k) ∧
      ∀ t : ℝ, f t = ↑(localAvg (profileGain ψ φ) p (t/R)) := by
  refine ⟨_,local_entire p hp hr hR g hm hd hb,?_,?_⟩
  · intro z hz
    rw [mem_closedBall,dist_zero_right] at hz
    exact norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top
      (fun x hx => (hb _ _).trans (Real.exp_le_exp.mpr (imaginary_bounds p x hp hr hR hx hz)))
  · intro t
    rw [localAvg,← integral_complex_ofReal]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    let y := p + (t/R) • x
    have h₁ : first R p x t = fun i => ((y.2 • y.1) i : ℂ) := by
      ext i : 1
      simp [first,second,y]
    have h₂ : second R p x t = fun i => (y.1 i : ℂ) := by
      ext i : 1
      simp [second,y]
    dsimp only
    rw [h₁,h₂,hg]
    rfl



/-- `sec:logproof`. The real local averages of the gain are the
restriction of an entire function with a dimension-only disk bound. -/
theorem average_extension (ψ φ : Test (Columns k)) (p : E k)
    (hp : colSq p.1 ≤ R^2) (hr : |p.2| ≤ 1) (hR : 1 ≤ R) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      (∀ z ∈ closedBall (0:ℂ) 1, ‖f z‖ ≤ averageBound k) ∧
      ∀ t : ℝ, f t = ↑(localAvg (profileGain ψ φ) p (t/R)) :=
  local_extension p hp hr hR (complexGain ψ φ) (complexGain_measurable ψ φ)
    (fun hs ht => complexGain_entire ψ φ hs ht) (complexGain_bound ψ φ) (complexGain_real ψ φ)

end CLRT.Upper
