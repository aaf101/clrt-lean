module

public import CLRT.Reduction
public import CLRT.Independence
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniformly rare disagreement

The rotation in `cor:small` acts on the column index. It leaves the centered
Gaussian law unchanged and moves the full signal into the first column.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology WithLp

namespace CLRT
open Conditional (gaussian)

variable {k : ℕ}

/-- Corollary `cor:small`. Rotate the columns to (W,V) using a unit pair. -/
def mixColumns (v w : ℝ) (p : Columns k) : Columns k :=
  (fitColumn p.1 p.2 v w, fitColumn p.1 p.2 w (-v))

private abbrev Rows (k : ℕ) := EuclideanSpace ℝ (Fin k ⊕ Fin k)

private def mixRows (v w : ℝ) (p : Rows k) : Rows k :=
  toLp 2 (fun i => match i with
    | .inl j => v*p.ofLp (.inl j) + w*p.ofLp (.inr j)
    | .inr j => w*p.ofLp (.inl j) + (-v)*p.ofLp (.inr j))

private theorem mixRows_involution {v w : ℝ} (hu : v^2+w^2 = 1) (p : Rows k) :
    mixRows v w (mixRows v w p) = p := by
  ext i
  cases i with
  | inl j =>
    change v * (v * p.ofLp (.inl j) + w * p.ofLp (.inr j)) +
      w * (w * p.ofLp (.inl j) + (-v) * p.ofLp (.inr j)) = p.ofLp (.inl j)
    linarith only [congrArg (fun t : ℝ => t * p.ofLp (.inl j)) hu]
  | inr j =>
    change w * (v * p.ofLp (.inl j) + w * p.ofLp (.inr j)) +
      (-v) * (w * p.ofLp (.inl j) + (-v) * p.ofLp (.inr j)) = p.ofLp (.inr j)
    linarith only [congrArg (fun t : ℝ => t * p.ofLp (.inr j)) hu]

private theorem mixRows_norm {v w : ℝ} (hu : v^2+w^2 = 1) (p : Rows k) :
    ‖mixRows v w p‖ = ‖p‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (mixRows v w p)), ← Real.sqrt_sq (norm_nonneg p),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type,
    Fintype.sum_sum_type, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [mixRows, ofLp_toLp, Real.norm_eq_abs, sq_abs]
  linarith only [congrArg (fun t : ℝ =>
    t * (p.ofLp (.inl i) ^ 2 + p.ofLp (.inr i) ^ 2)) hu]

private def mixIsometry (k : ℕ) {v w : ℝ} (hu : v^2+w^2 = 1) : Rows k ≃ₗᵢ[ℝ] Rows k where
  toFun := mixRows v w
  invFun := mixRows v w
  left_inv := mixRows_involution hu
  right_inv := mixRows_involution hu
  map_add' := by
    intro p q
    ext i
    cases i <;> simp [mixRows] <;> ring
  map_smul' := by
    intro a p
    ext i
    cases i <;> simp [mixRows] <;> ring
  norm_map' := mixRows_norm hu

private theorem mixRows_preserves (k : ℕ) {v w : ℝ} (hu : v^2+w^2 = 1) :
    let γ := Measure.pi (fun _ : Fin k ⊕ Fin k => gaussianReal 0 1)
    MeasurePreserving (ofLp ∘ (mixRows v w ∘ toLp 2)) γ γ := by
  intro γ
  have hm : Measurable (toLp 2 : (Fin k ⊕ Fin k → ℝ) → Rows k) :=
    (PiLp.continuous_toLp 2 _).measurable
  have hn : Measurable (ofLp : Rows k → (Fin k ⊕ Fin k → ℝ)) :=
    (PiLp.continuous_ofLp 2 _).measurable
  have hi : Measurable (mixRows v w : Rows k → Rows k) :=
    (mixIsometry k hu).continuous.measurable
  refine ⟨hn.comp (hi.comp hm), ?_⟩
  have he : γ.map (toLp 2) = stdGaussian (Rows k) := map_pi_eq_stdGaussian
  have hs : (stdGaussian (Rows k)).map (mixRows v w) = stdGaussian (Rows k) :=
    stdGaussian_map (mixIsometry k hu)
  rw [← Measure.map_map hn (hi.comp hm), ← Measure.map_map hi hm, he, hs, ← he,
    Measure.map_map hn hm]
  exact Measure.map_id

/-- Corollary `cor:small`. For independent standard normal columns, the
two transformed columns are again independent and standard normal. -/
theorem mixColumns_centered (k : ℕ) {v w : ℝ} (hu : v^2 + w^2 = 1) :
    MeasurePreserving (mixColumns v w) (columnsLaw (k := k) 0 0) (columnsLaw 0 0) := by
  let γ := fun _ : Fin k ⊕ Fin k => gaussianReal 0 1
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin k => ℝ)
  have he : MeasurePreserving e (Measure.pi γ) (columnsLaw (k := k) 0 0) :=
    measurePreserving_sumPiEquivProdPi (X := fun _ => ℝ) γ
  have he' : MeasurePreserving e.symm (columnsLaw (k := k) 0 0) (Measure.pi γ) :=
    measurePreserving_sumPiEquivProdPi_symm (X := fun _ => ℝ) γ
  exact he.comp ((mixRows_preserves k hu).comp he')

private theorem shiftColumns (m n : Fin k → ℝ) :
    MeasurePreserving (fun p : Columns k => (m+p.1,n+p.2))
      (columnsLaw 0 0) (columnsLaw m n) := by
  have h (u : Fin k → ℝ) : MeasurePreserving (fun x => u+x) (gaussian 0) (gaussian u) :=
    ⟨measurable_const.add measurable_id, shifted_gaussian u⟩
  exact (h m).prod (h n)

private theorem aligning_pair (a b : ℝ) :
    ∃ v w : ℝ, v^2+w^2 = 1 ∧ w*a = v*b := by
  let R := Real.sqrt (a^2+b^2)
  have h : R^2 = a^2+b^2 := Real.sq_sqrt (by positivity)
  by_cases hR : R = 0
  · rw [hR] at h
    have ha : a = 0 := sq_eq_zero_iff.mp (by linarith only [h, sq_nonneg b, sq_nonneg a])
    exact ⟨0, 1, by norm_num, by simp [ha]⟩
  · refine ⟨a/R, b/R, ?_, ?_⟩
    · rw [div_pow, div_pow, ← add_div, ← h, div_self (pow_ne_zero 2 hR)]
    · ring

/-- Corollary `cor:small`. For arbitrary means au, bu the column rotation
can place the entire signal in W and leave V independent and central. -/
theorem mixColumns_signal (u : Fin k → ℝ) (a b : ℝ) :
    ∃ (v w : ℝ) (m : Fin k → ℝ), v^2+w^2 = 1 ∧
      MeasurePreserving (mixColumns v w) (columnsLaw (a • u) (b • u)) (columnsLaw m 0) := by
  obtain ⟨v, w, hu, hab⟩ := aligning_pair a b
  let m := (v*a+w*b) • u
  have he : mixColumns v w ∘ (fun p : Columns k => (a • u + p.1, b • u + p.2)) =
      (fun p : Columns k => (m + p.1, 0 + p.2)) ∘ (mixColumns v w) := by
    funext p
    apply Prod.ext
    · funext i
      simp only [Function.comp_apply, mixColumns, fitColumn, m, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      ring
    · funext i
      simp only [Function.comp_apply, mixColumns, fitColumn, zero_add, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      linarith only [congrArg (fun s : ℝ => s * u i) hab]
  have hrot := mixColumns_centered k hu
  have hshift := shiftColumns (a • u) (b • u)
  refine ⟨v, w, m, hu, hrot.measurable, ?_⟩
  rw [← hshift.map_eq, Measure.map_map hrot.measurable hshift.measurable, he]
  exact ((shiftColumns m 0).comp hrot).map_eq

/-- Corollary `cor:small`. The squared residual from projecting V on W.
Here p.1 is W and p.2 is V. -/
def projectionResidual (p : Columns k) : ℝ := (statistic (p.2, p.1)).2

private theorem projectionResidual_measurable :
    Measurable (projectionResidual (k := k)) :=
  measurable_snd.comp (statistic_measurable.comp measurable_swap)

private theorem ae_nonzero_length {n : ℕ} (m : Fin (n+1) → ℝ) :
    ∀ᵐ t ∂gaussian m, 0 < colSq t := by
  have hn : ∀ᵐ t ∂gaussian (0 : Fin (n+1) → ℝ), colSq t ≠ 0 := by
    simpa [Conditional.quadratic, colSq, Function.eval] using
      (Conditional.boundary_null (fun _ : Fin (n+1) => 1) rfl 0)
  filter_upwards [(Conditional.gaussian_ac m 0).ae_le hn] with t ht
  exact lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) ht.symm

/-- Corollary `cor:small`. For each fixed nonzero W the residual has
the χ²ₖ₋₁ law when V is an independent standard normal column. -/
theorem projectionResidual_fixed {n : ℕ} (W : Fin (n+1) → ℝ) (h : 0 < colSq W)
    {A : Set ℝ} (hA : MeasurableSet A) :
    gaussian 0 ((fun V => projectionResidual (W,V)) ⁻¹' A) = chiSqLaw n A := by
  let B : Set Data := Prod.snd ⁻¹' A
  have hB : MeasurableSet B := measurable_snd hA
  have hslice : ∀ y : ℝ × ℝ, Prod.mk y ⁻¹' B = A := fun _ => rfl
  change gaussian 0 ((fun V => statistic (V,W)) ⁻¹' B) = chiSqLaw n A
  rw [statistic_slice W h hB]
  simp [hslice]

/-- Corollary `cor:small`. Averaging over an arbitrary first-column mean
does not change the χ²ₖ₋₁ distribution of the residual. -/
theorem projectionResidual_law {n : ℕ} (m : Fin (n+1) → ℝ) :
    (columnsLaw m 0).map projectionResidual = chiSqLaw n := by
  ext A hA
  unfold columnsLaw
  rw [Measure.map_apply projectionResidual_measurable hA,
    Measure.prod_apply (projectionResidual_measurable hA)]
  have he : (fun W => gaussian 0 (Prod.mk W ⁻¹' (projectionResidual ⁻¹' A))) =ᵐ[gaussian m]
      (fun _ => chiSqLaw n A) := by
    filter_upwards [ae_nonzero_length m] with W hW
    exact projectionResidual_fixed W hW hA
  rw [lintegral_congr_ae he]
  simp

private theorem residual_bound (p : Columns k) :
    gramMinus (colSq p.1) (colSq p.2) (colDot p.1 p.2) ≤ projectionResidual p := by
  have h := gramMinus_projection_le p.1 p.2
  have hd : colDot p.1 p.2 = colDot p.2 p.1 := by simp [colDot, mul_comm]
  unfold projectionResidual statistic
  rw [hd] at h ⊢
  have hn : 0 ≤ colSq p.1 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hn.eq_or_lt with hz | hp
  · simpa [hz.symm] using h
  · rwa [projection_sq p.2 p.1 hp] at h

/-- Corollary `cor:small`. The disagreement probability is uniformly
bounded by the χ²ₖ₋₁ upper tail at the specified agreement threshold. -/
theorem Improvement.disagreement_le {n : ℕ} {α ξ δ : ℝ} {φ ψ : Test Data}
    (imp : Improvement (n+1) α ξ φ ψ δ) (a b : ℝ) (u : Fin (n+1) → ℝ) :
    (columnsLaw (a • u) (b • u)).real
      {p | (asTest ψ (n+1)).reject p ≠ (asTest φ (n+1)).reject p} ≤
      Rearrange.tail (chiSqLaw n) ξ := by
  obtain ⟨v, w, m, hu, hm⟩ := mixColumns_signal u a b
  have hres : MeasurePreserving (projectionResidual ∘ mixColumns v w)
      (columnsLaw (a • u) (b • u)) (chiSqLaw n) :=
    MeasurePreserving.comp
      (show MeasurePreserving projectionResidual (columnsLaw m 0) (chiSqLaw n) from
        ⟨projectionResidual_measurable, projectionResidual_law m⟩) hm
  rw [Rearrange.tail_eq, ← hres.map_eq, measureReal_def (Measure.map _ _),
    Measure.map_apply hres.measurable measurableSet_Ioi]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro p hp
  have hne : ξ < gramMinus (colSq p.1) (colSq p.2) (colDot p.1 p.2) :=
    lt_of_not_ge (fun h => hp (imp.agree p.1 p.2 h))
  have hle := residual_bound (mixColumns v w p)
  unfold mixColumns at hle
  simp only [gramMinus_reflection p.1 p.2 v w hu] at hle
  exact hne.trans_le hle

/-- Corollary `cor:small`. If the improvement is available for every finite
agreement cutoff, a single improving test can be chosen with supremum
disagreement probability strictly below any prescribed positive ε. -/
theorem uniformly_rare_disagreement {n : ℕ} {α : ℝ} {φ : Test Data}
    (havail : ∀ ξ : ℝ, 0 ≤ ξ → ∃ ψ : Test Data, ∃ δ : ℝ, Improvement (n+2) α ξ φ ψ δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ξ : ℝ, 0 ≤ ξ ∧ ∃ ψ : Test Data, ∃ δ : ℝ, Improvement (n+2) α ξ φ ψ δ ∧
      sSup {p : ℝ | ∃ (a b : ℝ) (u : Fin (n+2) → ℝ), colSq u = 1 ∧
        (columnsLaw (a • u) (b • u)).real
          {x | (asTest ψ (n+2)).reject x ≠ (asTest φ (n+2)).reject x} = p} < ε := by
  have ht : Tendsto (Rearrange.tail (chiSqLaw (n+1))) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero (μ := chiSqLaw (n+1)) (f := fun _ => (1:ℝ)) tendsto_id
  obtain ⟨ξ, hξ, he⟩ := ((eventually_ge_atTop (0:ℝ)).and (ht.eventually_lt_const hε)).exists
  obtain ⟨ψ, δ, imp⟩ := havail ξ hξ
  refine ⟨ξ, hξ, ψ, δ, imp, lt_of_le_of_lt (csSup_le ?_ ?_) he⟩
  · let e : Fin (n+2) → ℝ := Pi.single 0 1
    have he' : colSq e = 1 := by simp [colSq, e, Pi.single_apply, ite_pow]
    exact ⟨_, 0, 0, e, he', rfl⟩
  · rintro _ ⟨a, b, u, _, rfl⟩
    exact imp.disagreement_le a b u

end CLRT
