module

public import CLRT.RateClasses
public import CLRT.AnalyticAverage
public import CLRT.UpperStripMoment

/-!
# Complex Gaussian gains

For arbitrary tests of both columns, extend each location parameter
complex analytically. The norm depends only on the imaginary parts of
the two means. A local Gaussian envelope justifies integration along
every entire one-dimensional curve of means.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
namespace CLRT.Upper

variable {k : ℕ}

/-- Holomorphic log likelihood of a single column in `sec:logproof`. -/
def columnLog (s : Fin k → ℂ) (x : Fin k → ℝ) : ℂ :=
  (∑ i, s i * (x i : ℂ)) - (∑ i, s i ^ 2)/2

/-- Signed contribution of one observation in `sec:logproof`. -/
def gainKernel (ψ φ : Test (Columns k)) (s t : Fin k → ℂ) (p : Columns k) : ℂ :=
  (↑(ψ.reject p - φ.reject p) : ℂ) * Complex.exp (columnLog s p.1 + columnLog t p.2)

/-- `sec:logproof`. Analytic continuation of the unnormalized power gain
in the two Gaussian column means. -/
def complexGain (ψ φ : Test (Columns k)) (s t : Fin k → ℂ) : ℂ :=
  ∫ p, gainKernel ψ φ s t p ∂columnsLaw 0 0

private theorem columnLog_real (s x : Fin k → ℝ) :
    columnLog (fun i => (s i:ℂ)) x = ↑(colDot s x - colSq s/2) := by
  unfold columnLog colDot colSq
  push_cast
  rfl

/-- `sec:logproof`. Restriction to real means recovers the exact
unconditional difference in rejection probabilities. -/
theorem complexGain_real (ψ φ : Test (Columns k)) (s t : Fin k → ℝ) :
    complexGain ψ φ (fun i => (s i:ℂ)) (fun i => (t i:ℂ)) =
      ↑(Rates.gain (columnsLaw s t) ψ φ) := by
  rw [complexGain,Rates.gain,pair_tilt s t ψ,pair_tilt s t φ,← mul_sub,
    ← integral_sub (ψ.mul_integrable (pair_integrable s t)) (φ.mul_integrable (pair_integrable s t)),
    ← integral_const_mul,← integral_complex_ofReal]
  apply integral_congr_ae
  refine ae_of_all _ fun p => ?_
  simp only [gainKernel,columnLog_real,← Complex.ofReal_add,← Complex.ofReal_exp,
    ← Complex.ofReal_mul,expPair]
  rw [show colDot s p.1 - colSq s/2 + (colDot t p.2 - colSq t/2) =
    -((colSq s + colSq t)/2) + (colDot s p.1 + colDot t p.2) by ring,Real.exp_add]
  congr 1
  ring

private theorem kernel_joint (ψ φ : Test (Columns k)) :
    Measurable (fun p : ((Fin k → ℂ) × (Fin k → ℂ)) × Columns k =>
      gainKernel ψ φ p.1.1 p.1.2 p.2) := by
  have hψ := ψ.measurable
  have hφ := φ.measurable
  unfold gainKernel columnLog
  fun_prop

/-- `sec:logproof`. The extended gain is jointly measurable in both
complex mean vectors. -/
theorem complexGain_measurable (ψ φ : Test (Columns k)) :
    Measurable (Function.uncurry (complexGain ψ φ)) :=
  (kernel_joint ψ φ).stronglyMeasurable.integral_prod_right'.measurable

private theorem columnLog_re (s : Fin k → ℂ) (x : Fin k → ℝ) :
    (columnLog s x).re = colDot (fun i => (s i).re) x -
      (colSq (fun i => (s i).re) - colSq (fun i => (s i).im))/2 := by
  simp only [columnLog,colDot,colSq,Complex.sub_re,Complex.div_ofNat_re,Complex.re_sum,
    pow_two,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
    Finset.sum_sub_distrib]

private theorem norm_kernel (ψ φ : Test (Columns k)) (s t : Fin k → ℂ) (p : Columns k) :
    ‖gainKernel ψ φ s t p‖ ≤ Real.exp ((columnLog s p.1).re + (columnLog t p.2).re) := by
  have hψ := ψ.bounds p
  have hφ := φ.bounds p
  rw [gainKernel,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_exp,Complex.add_re]
  exact mul_le_of_le_one_left (Real.exp_pos _).le
    (abs_le.mpr ⟨by linarith [hψ.1,hφ.2],by linarith [hψ.2,hφ.1]⟩)

private theorem pair_normalize (s t : Fin k → ℝ) :
    Real.exp (-((colSq s + colSq t)/2)) * (∫ p, expPair s t p ∂columnsLaw 0 0) = 1 := by
  let one : Test (Columns k) :=
    ⟨fun _ => 1,measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩
  simpa only [one,one_mul,integral_const,probReal_univ,one_smul] using (pair_tilt s t one).symm

/-- `sec:logproof`. The norm bound costs only the squared lengths of
the imaginary shifts. The real shifts can be arbitrarily large. -/
theorem complexGain_bound (ψ φ : Test (Columns k)) (s t : Fin k → ℂ) :
    ‖complexGain ψ φ s t‖ ≤
      Real.exp ((colSq (fun i => (s i).im) + colSq (fun i => (t i).im))/2) := by
  let sr := fun i => (s i).re
  let tr := fun i => (t i).re
  let M := (colSq (fun i => (s i).im) + colSq (fun i => (t i).im))/2
  let N := -((colSq sr + colSq tr)/2)
  have hi := ((pair_integrable sr tr).const_mul (Real.exp N)).const_mul (Real.exp M)
  refine (norm_integral_le_of_norm_le hi ?_).trans_eq ?_
  · refine ae_of_all _ fun p => (norm_kernel ψ φ s t p).trans_eq ?_
    simp only [columnLog_re,expPair,← Real.exp_add]
    apply congrArg Real.exp
    unfold M N sr tr
    ring
  · rw [integral_const_mul,integral_const_mul,pair_normalize,mul_one]

private def energy (s : Fin k → ℂ) : ℝ :=
  (colSq (fun i => (s i).re) + colSq (fun i => (s i).im))/2

private theorem energy_continuous :
    Continuous (energy (k := k)) := by
  unfold energy colSq
  fun_prop

private theorem columnLog_le (s : Fin k → ℂ) (x : Fin k → ℝ) :
    (columnLog s x).re ≤ energy s + (1/2) * colSq x / 2 := by
  have h : colDot (fun i => (s i).re) x ≤ colSq (fun i => (s i).re) + colSq x / 4 := by
    unfold colDot colSq
    rw [Finset.sum_div,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (2*(s i).re - x i)]
  rw [columnLog_re,energy]
  linarith

private theorem local_bound (ψ φ : Test (Columns k)) {s t : ℂ → Fin k → ℂ}
    (hs : Continuous s) (ht : Continuous t) (x : ℂ) :
    ∃ b : Columns k → ℝ, Integrable b (columnsLaw 0 0) ∧
      ∃ U ∈ 𝓝 x, ∀ᵐ p ∂columnsLaw 0 0, ∀ z ∈ U, ‖gainKernel ψ φ (s z) (t z) p‖ ≤ b p := by
  let M := energy (s x) + energy (t x) + 1
  have hM : ∀ᶠ z in 𝓝 x, energy (s z) + energy (t z) < M :=
    ((energy_continuous.comp hs).add (energy_continuous.comp ht)).continuousAt.eventually
      (gt_mem_nhds (lt_add_one _))
  have hi := central_integrable k (by norm_num : (1/2:ℝ) < 1)
  refine ⟨_,(hi.mul_prod hi).const_mul (Real.exp M),_,hM,ae_of_all _ fun p z hz => ?_⟩
  change energy (s z) + energy (t z) < M at hz
  refine (norm_kernel ψ φ (s z) (t z) p).trans ?_
  simp only [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith [columnLog_le (s z) p.1,columnLog_le (t z) p.2])

private theorem columnLog_entire {s : ℂ → Fin k → ℂ} (hs : Differentiable ℂ s)
    (p : Fin k → ℝ) : Differentiable ℂ (fun z => columnLog (s z) p) := by
  have h := differentiable_pi.mp hs
  have h₁ : Differentiable ℂ (fun z => ∑ i, s z i * (p i:ℂ)) :=
    Differentiable.fun_sum (fun i _ => (h i).mul_const _)
  have h₂ : Differentiable ℂ (fun z => ∑ i, s z i ^ 2) :=
    Differentiable.fun_sum (fun i _ => (h i).pow 2)
  exact h₁.sub (h₂.div_const 2)

/-- `sec:logproof`. Composition with an entire curve of column means
is entire, by Gaussian domination on a neighborhood of each point. -/
theorem complexGain_entire (ψ φ : Test (Columns k)) {s t : ℂ → Fin k → ℂ}
    (hs : Differentiable ℂ s) (ht : Differentiable ℂ t) :
    Differentiable ℂ (fun z => complexGain ψ φ (s z) (t z)) := by
  let F := fun z => gainKernel ψ φ (s z) (t z)
  have hm (z) : Measurable (F z) :=
    (kernel_joint ψ φ).comp ((measurable_const (a := (s z,t z))).prodMk measurable_id)
  have hd (p : Columns k) : Differentiable ℂ (fun z => F z p) :=
    ((columnLog_entire hs p.1).add (columnLog_entire ht p.2)).cexp.const_mul _
  have h := analytic_integral_on (μ := columnsLaw 0 0) (F := F) isOpen_univ
    (fun z => (hm z).aestronglyMeasurable) (fun p => (hd p).differentiableOn)
    (fun x _ => local_bound ψ φ hs.continuous ht.continuous x)
  exact fun z => (h z (mem_univ _)).differentiableAt

end CLRT.Upper
