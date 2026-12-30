module

public import CLRT.Sphere

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
namespace CLRT
open Conditional (gaussian)

variable {k : ℕ}

def meanPower (ψ : Test Data) (a b : ℝ) (u : Fin k → ℝ) : ℝ :=
  ∫ p, (asTest ψ k).reject p ∂columnsLaw (a • u) (b • u)

theorem meanPower_independent (ψ : Test Data) (a b : ℝ) {u v : Fin k → ℝ}
    (hu : colSq u = 1) (hv : colSq v = 1) :
    meanPower ψ a b u = meanPower ψ a b v := by
  obtain ⟨H, he⟩ := rotate_exists v u (hv.trans hu.symm)
  simpa only [meanPower, rotate_smul, he] using power_rotation ψ H (a • v) (b • v)

private theorem neg_gaussian (m : Fin k → ℝ) :
    (gaussian m).map Neg.neg = gaussian (-m) :=
  rotate_shift (LinearIsometryEquiv.neg ℝ (E := Vec k)) m

theorem meanPower_neg (ψ : Test Data) (a b : ℝ) (u : Fin k → ℝ) :
    meanPower ψ (-a) b u = meanPower ψ a b u := by
  let R := Prod.map (Neg.neg : (Fin k → ℝ) → _) (id : (Fin k → ℝ) → _)
  have hR : Measurable R := measurable_neg.prodMap measurable_id
  have he : (columnsLaw (a • u) (b • u)).map R = columnsLaw ((-a) • u) (b • u) := by
    unfold columnsLaw R
    rw [← Measure.map_prod_map _ _ measurable_neg measurable_id,
      neg_gaussian, Measure.map_id, neg_smul]
  unfold meanPower
  rw [← he, integral_map hR.aemeasurable (asTest ψ k).measurable.aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ fun p => (separate_signs ψ p.1 p.2).1)

theorem meanPower_abs (ψ : Test Data) (a b : ℝ) {u : Fin k → ℝ} (hu : colSq u = 1) :
    meanPower ψ |a| |b| u = meanPower ψ a b u := by
  have he (x : ℝ) : meanPower ψ x (-b) u = meanPower ψ x b u := by
    have hneg : colSq (-u) = 1 := by simpa [colSq] using hu
    have hh := meanPower_independent ψ (-x) b hneg hu
    simp only [meanPower_neg] at hh
    have h₀ : meanPower ψ (-x) b (-u) = meanPower ψ x (-b) u := by
      simp [meanPower, smul_neg, neg_smul]
    rw [← h₀, meanPower_neg]
    exact hh
  rcases le_total 0 a with ha|ha <;> rcases le_total 0 b with hb|hb <;>
    simp [abs_of_nonneg, abs_of_nonpos, ha, hb, meanPower_neg, he]

private theorem exp_moment (m n : Fin k → ℝ) :
    (∫ p, expPair m n p ∂columnsLaw 0 0) = Real.exp ((colSq m + colSq n) / 2) := by
  let one : Test (Columns k) := ⟨fun _ => 1, measurable_const, fun _ => ⟨zero_le_one, le_rfl⟩⟩
  have h := pair_tilt m n one
  simp only [one, one_mul, Real.exp_neg, integral_const, probReal_univ, one_smul] at h
  have hh := congrArg (fun z => Real.exp ((colSq m + colSq n) / 2) * z) h
  simpa only [mul_one, ← mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', one_mul] using hh.symm

def directionalK (j : Fin k) (a b : ℝ) (p : Columns k) : ℝ :=
  sphereF j (colSq (fitColumn p.1 p.2 a b))

private theorem integral_direction (j : Fin k) (a b : ℝ) (p : Columns k) :
    (∫ u, expPair (a • u) (b • u) p ∂directions k) = directionalK j a b p := by
  unfold directionalK
  rw [← direction_average]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [expPair, colDot, fitColumn, Pi.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem joint_exp_integrable (j : Fin k) (a b : ℝ) :
    Integrable (fun z : (Fin k → ℝ) × Columns k => expPair (a • z.1) (b • z.1) z.2)
      ((directions k).prod (columnsLaw 0 0)) := by
  have hm : Measurable (fun z : (Fin k → ℝ) × Columns k =>
      expPair (a • z.1) (b • z.1) z.2) := by
    unfold expPair colDot
    fun_prop
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨ae_of_all _ (fun u => pair_integrable (a • u) (b • u)), ?_⟩
  refine (integrable_const (Real.exp ((a ^ 2 + b ^ 2) / 2))).congr ?_
  filter_upwards [directions_unit j] with u hu
  change Real.exp ((a ^ 2 + b ^ 2) / 2) =
    ∫ p, ‖expPair (a • u) (b • u) p‖ ∂columnsLaw 0 0
  simp only [Real.norm_eq_abs, show ∀ p, |expPair (a • u) (b • u) p| =
    expPair (a • u) (b • u) p from fun p => abs_of_pos (Real.exp_pos _),
    exp_moment, colSq_smul, hu, mul_one]

theorem directionalK_integrable (j : Fin k) (a b : ℝ) :
    Integrable (directionalK j a b) (columnsLaw 0 0) := by
  apply (joint_exp_integrable j a b).integral_prod_right.congr
  exact ae_of_all _ (integral_direction j a b)

/-- `sec:dual`. Averaging over directions preserves power for every
statistic-based test, with integrability established by the Gaussian moment. -/
theorem average_tilt (j : Fin k) (a b : ℝ) {u : Fin k → ℝ} (hu : colSq u = 1)
    (ψ : Test Data) :
    meanPower ψ a b u = Real.exp (-((a ^ 2 + b ^ 2) / 2)) *
      ∫ p, (asTest ψ k).reject p * directionalK j a b p ∂columnsLaw 0 0 := by
  let f (v : Fin k → ℝ) (p : Columns k) :=
    (asTest ψ k).reject p * expPair (a • v) (b • v) p
  let C := Real.exp (-((a ^ 2 + b ^ 2) / 2))
  have hi : Integrable (Function.uncurry f) ((directions k).prod (columnsLaw 0 0)) := by
    let test : Test ((Fin k → ℝ) × Columns k) :=
      ⟨(asTest ψ k).reject ∘ Prod.snd, (asTest ψ k).measurable.comp measurable_snd,
        fun z => (asTest ψ k).bounds _⟩
    exact test.mul_integrable (joint_exp_integrable j a b)
  have he : (fun _ => meanPower ψ a b u) =ᵐ[directions k]
      fun v => C * ∫ p, f v p ∂columnsLaw 0 0 := by
    filter_upwards [directions_unit j] with v hv
    refine (meanPower_independent ψ a b hu hv).trans ?_
    simpa only [C, f, meanPower, colSq_smul, hv, mul_one] using
      pair_tilt (a • v) (b • v) (asTest ψ k)
  have hi' := integral_congr_ae he
  rw [integral_const, probReal_univ, one_smul, integral_const_mul, integral_integral_swap hi] at hi'
  refine hi'.trans ?_
  apply congrArg (C * ·)
  apply integral_congr_ae
  refine ae_of_all _ fun p => ?_
  simp only [f, integral_const_mul, integral_direction j]

private theorem kernel_pointwise (j : Fin k) (i : Alt) (p : Columns k) :
    K (sphereF j) i (statistic p) =
      (directionalK j i.a i.b p + directionalK j (-i.a) i.b p) / 2 := by
  have he (a b : ℝ) : colSq (fitColumn p.1 p.2 a b) =
      a ^ 2 * colSq p.1 + b ^ 2 * colSq p.2 + 2 * a * b * colDot p.1 p.2 := by
    rw [fitColumn_sq]
    ring
  simp only [K, kernel, statistic, sq_abs, sub_add_cancel, directionalK, he, neg_sq,
    mul_neg, neg_mul, ← sub_eq_add_neg]
  rcases le_total 0 (colDot p.1 p.2) with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h]
    simp only [mul_neg, ← sub_eq_add_neg, sub_neg_eq_add]
    rw [add_comm]

private theorem kernel_measurable (j : Fin k) (i : Alt) : Measurable (K (sphereF j) i) := by
  have hm := sphereF_measurable j
  unfold K kernel
  fun_prop

/-- `sec:dual`. All likelihood inputs to the construction for the actual
distribution of the sufficient statistics. -/
theorem kernel_conditions (j : Fin k) : KernelConditions (centralData k) (sphereF j) := by
  refine ⟨sphereF_measurable j, (sphereF_monotone j).monotoneOn _, ?_, ?_⟩
  · intro i
    apply (integrable_map_measure (kernel_measurable j i).aestronglyMeasurable
      statistic_measurable.aemeasurable).mpr
    apply (((directionalK_integrable j i.a i.b).add
      (directionalK_integrable j (-i.a) i.b)).div_const 2).congr
    exact ae_of_all _ fun p => (kernel_pointwise j i p).symm
  · intro i
    have hm : Measurable (nullK (sphereF j) i ∘ coordQ) :=
      ((sphereF_measurable j).comp (measurable_const.mul measurable_id)).comp coordQ_measurable
    apply (integrable_map_measure hm.aestronglyMeasurable statistic_measurable.aemeasurable).mpr
    apply (directionalK_integrable j 0 i.b).congr
    exact ae_of_all _ fun p => by
      simp [directionalK, fitColumn_sq, nullK, coordQ, statistic]

/-- `sec:dual`. The two sign alternatives give identical power. The
unconditional rejection probability equals its value under the mixture. -/
theorem mixture_power (j : Fin k) (i : Alt) {u : Fin k → ℝ} (hu : colSq u = 1)
    (ψ : Test Data) :
    meanPower ψ i.a i.b u = Real.exp (-((i.a ^ 2 + i.b ^ 2) / 2)) *
      ∫ p, ψ.reject p * K (sphereF j) i p ∂centralData k := by
  have hplus := average_tilt j i.a i.b hu ψ
  have hminus := average_tilt j (-i.a) i.b hu ψ
  rw [meanPower_neg, neg_sq] at hminus
  have hm : Measurable (fun p => ψ.reject p * K (sphereF j) i p) :=
    ψ.measurable.mul (kernel_measurable j i)
  unfold centralData
  rw [integral_map statistic_measurable.aemeasurable hm.aestronglyMeasurable]
  have he (p : Columns k) :
      ψ.reject (statistic p) * K (sphereF j) i (statistic p) =
      ((asTest ψ k).reject p * directionalK j i.a i.b p +
      (asTest ψ k).reject p * directionalK j (-i.a) i.b p) / 2 := by
    rw [kernel_pointwise]
    simp only [asTest, Function.comp_apply]
    ring
  simp only [he, integral_div, integral_add
    ((asTest ψ k).mul_integrable (directionalK_integrable j i.a i.b))
    ((asTest ψ k).mul_integrable (directionalK_integrable j (-i.a) i.b))]
  linarith only [hplus, hminus]

/-- `eq:objective`. The gain in statistic space equals the ordinary
unconditional gain at the original Gaussian means. -/
theorem mixture_gain (j : Fin k) (i : Alt) {u : Fin k → ℝ} (hu : colSq u = 1)
    (φ ψ : Test Data) :
    kernelGain (centralData k) (sphereF j) φ.reject ψ.reject i =
      meanPower ψ i.a i.b u - meanPower φ i.a i.b u := by
  rw [mixture_power j i hu ψ, mixture_power j i hu φ, ← mul_sub]
  unfold kernelGain
  simp only [sub_mul, integral_sub (ψ.mul_integrable ((kernel_conditions j).shifted i))
    (φ.mul_integrable ((kernel_conditions j).shifted i))]

end CLRT
