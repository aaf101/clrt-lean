module

public import CLRT.InversionLaw
public import CLRT.InversionFloor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inverting the same test over all finite coefficients

C fixes a whitening frame once for the entire data matrix. Its reference
coefficient need not be the true coefficient or any particular candidate.
Only the direction of the mean in that frame changes with the candidate.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace CLRT.Inversion

variable {k : ℕ}

/-- `sec:setproof`. Length of the whitened coefficient vector. -/
def axisNorm (C : Coordinates) (β : ℝ) :=
  Real.sqrt ((C.a β 1)^2 + (C.b β 1)^2)

/-- `cor:inversion`. The candidate line in a fixed orthonormal basis. -/
def coefficient (C : Coordinates) (β : ℝ) : ℝ × ℝ :=
  (C.a β 1 / axisNorm C β, C.b β 1 / axisNorm C β)

theorem axisNorm_pos (C : Coordinates) (β : ℝ) : 0 < axisNorm C β := by
  apply Real.sqrt_pos.mpr
  by_cases hh : β = C.β₀
  · subst β
    simpa [Coordinates.a,Coordinates.b] using sq_pos_of_ne_zero C.hr₂
  · exact add_pos_of_pos_of_nonneg
      (sq_pos_of_ne_zero ((C.identified_iff _ _).mpr ⟨one_ne_zero,hh⟩)) (sq_nonneg _)

theorem coefficient_unit (C : Coordinates) (β : ℝ) :
    (coefficient C β).1^2 + (coefficient C β).2^2 = 1 := by
  have hh := pow_ne_zero 2 (axisNorm_pos C β).ne'
  simp only [coefficient,div_pow,← add_div]
  apply (div_eq_iff hh).mpr
  rw [one_mul,axisNorm,Real.sq_sqrt (by positivity)]

theorem coefficient_continuous (C : Coordinates) : Continuous (coefficient C) := by
  have h : Continuous (axisNorm C) := by unfold axisNorm Coordinates.a Coordinates.b; fun_prop
  unfold coefficient Coordinates.a Coordinates.b
  fun_prop (disch := exact fun t => (axisNorm_pos C t).ne')

/-- `cor:inversion`. Distinct finite coefficients always give noncollinear
lines, by nonsingularity of the fixed whitening transformation. -/
theorem coefficient_identified (C : Coordinates) {β b R : ℝ} (hR : 0 < R) (hb : b ≠ β) :
    transverse R (coefficient C β) (coefficient C b) ≠ 0 := by
  have h₁ := axisNorm_pos C β
  have h₂ := axisNorm_pos C b
  have h : transverse R (coefficient C β) (coefficient C b) =
      R*C.r₁*C.r₂*(b-β) / (axisNorm C β * axisNorm C b) := by
    simp only [transverse,coefficient,Coordinates.a,Coordinates.b]
    field_simp
    ring
  rw [h]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hR.ne' C.hr₁) C.hr₂)
    (sub_ne_zero.mpr hb)) (mul_pos h₁ h₂).ne'

/-- `sec:setproof`. The true signal length is fixed before any candidate
is tested. At a zero first stage any unit direction represents the law. -/
theorem structural_signal (j : Fin k) (C : Coordinates) (β : ℝ) (w : Fin k → ℝ) :
    ∃ u : Fin k → ℝ, colSq u = 1 ∧
      structuralLaw C k (β,w) = signalLaw (strength w * axisNorm C β) u (coefficient C β) := by
  by_cases hw : w = 0
  · subst w
    have h := (strength_zero_iff (0 : Fin k → ℝ)).mpr rfl
    refine ⟨Pi.single j 1,by simp [colSq,Pi.single_apply,ite_pow],?_⟩
    simp [structuralLaw,signalLaw,h]
  have hr := mt (strength_zero_iff w).mp hw
  have ht := (axisNorm_pos C β).ne'
  have he (s : ℝ) : (strength w * axisNorm C β * (s/axisNorm C β)) • direction w = s • w := by
    change _ • ((strength w)⁻¹ • w) = _
    rw [smul_smul,show strength w * axisNorm C β * (s / axisNorm C β) * (strength w)⁻¹ = s
      by field_simp]
  refine ⟨direction w,direction_unit hw,?_⟩
  simp only [structuralLaw,signalLaw,coefficient,he,Coordinates.a,Coordinates.b,one_mul]

variable {φ ψ : Test Data} {α ξ δ : ℝ} {u : Fin k → ℝ} {v : ℝ × ℝ}

/-- `cor:inversion`. A common positive inclusion bound implies infinite
expected length on the full coefficient line at every signal strength. -/
theorem full_length (hα : α < 1) (hb : φ.Binary) (hs : CondSimilar α (asTest φ k))
    (R : ℝ) (hu : colSq u = 1) (hv : v.1^2+v.2^2 = 1) (C : Coordinates) :
    expected (signalLaw R u v) volume (confidence φ (coefficient C)) = ∞ := by
  have he := measurable_confidence (k := k) φ (coefficient_continuous C)
  apply infinite_expected he
    (mul_pos (sq_pos_of_pos (sub_pos.mpr hα)) (Real.exp_pos (-(R^2))))
  intro t
  have ht := coefficient_unit C t
  have h := acceptance_floor hs (transverse R v (coefficient C t)) (axial R v (coefficient C t)) u hu
  rw [signal_square R hv ht, ← exclusion hb R u v ht] at h
  have ht' : MeasurableSet (accepted (confidence (k := k) φ (coefficient C)) t) :=
    measurable_prodMk_right he
  rw [measureReal_compl ht',probReal_univ,sub_sub_cancel] at h
  exact h

private theorem zero_length (hb : φ.Binary) (hs : CondSimilar α (asTest φ k))
    (u : Fin k → ℝ) (v : ℝ × ℝ) (C : Coordinates) {I : Set ℝ} (hI : volume I < ∞) :
    length (signalLaw 0 u v) (volume.restrict I) (confidence φ (coefficient C)) =
      volume.real I * (1-α) := by
  have : IsFiniteMeasure (volume.restrict I) :=
    ⟨by rwa [Measure.restrict_apply_univ]⟩
  have h := constant_length (μ := signalLaw 0 u v) (ν := volume.restrict I)
    (measurable_confidence φ (coefficient_continuous C))
    (fun b => exclusion_null hb hs (coefficient_unit C b) (by simp [transverse]) u)
  rwa [Measure.real_def,Measure.restrict_apply_univ] at h

/-- `cor:inversion`. The same two Borel acceptance relations are used at
all true parameter values, on every interval and on the full line. -/
structure CoefficientConclusions (k : ℕ) (α : ℝ) (φ ψ : Test Data)
    (C : Coordinates) (β : ℝ) (w : Fin k → ℝ) : Prop where
  measurable : MeasurableSet (confidence (k := k) φ (coefficient C)) ∧
    MeasurableSet (confidence (k := k) ψ (coefficient C))
  cover : ∀ χ ∈ ({φ,ψ} : Set (Test Data)), (structuralLaw C k (β,w)).real
    {D | β ∈ candidates (confidence χ (coefficient C)) D} = 1-α
  excludes : w ≠ 0 → ∀ t : ℝ, t ≠ β →
    inclusion (structuralLaw C k (β,w)) (confidence ψ (coefficient C)) t <
    inclusion (structuralLaw C k (β,w)) (confidence φ (coefficient C)) t
  strict : w ≠ 0 → ∀ I : Set ℝ, 0 < volume I → volume I < ∞ →
    length (structuralLaw C k (β,w)) (volume.restrict I) (confidence ψ (coefficient C)) <
    length (structuralLaw C k (β,w)) (volume.restrict I) (confidence φ (coefficient C))
  zero : w = 0 → ∀ I : Set ℝ, volume I < ∞ → ∀ χ ∈ ({φ,ψ} : Set (Test Data)),
    length (structuralLaw C k (β,w)) (volume.restrict I) (confidence χ (coefficient C)) =
      volume.real I * (1-α)
  infinite : ∀ χ ∈ ({φ,ψ} : Set (Test Data)),
    expected (structuralLaw C k (β,w)) volume (confidence χ (coefficient C)) = ∞

/-- `cor:inversion`. Strictly smaller inclusion of every false coefficient
gives strictly shorter expected sets on every finite positive-length set,
whether or not it contains β. -/
theorem coefficient_conclusions (j : Fin k) (hα : α < 1)
    (imp : Improvement k α ξ φ ψ δ) (hb : φ.Binary) (hs : CondSimilar α (asTest φ k))
    (C : Coordinates) (β : ℝ) (w : Fin k → ℝ) :
    CoefficientConclusions k α φ ψ C β w := by
  obtain ⟨u,hu,hL⟩ := structural_signal j C β w
  let R := strength w * axisNorm C β
  let P := signalLaw R u (coefficient C β)
  have hp := coefficient_continuous C
  have he := measurable_confidence (k := k) φ hp
  have hf := measurable_confidence (k := k) ψ hp
  have hv := coefficient_unit C β
  have tests (χ : Test Data) (hχ : χ ∈ ({φ,ψ} : Set (Test Data))) :
      χ.Binary ∧ CondSimilar α (asTest χ k) := by
    simp only [mem_insert_iff,mem_singleton_iff] at hχ
    rcases hχ with rfl|rfl
    · exact ⟨hb,hs⟩
    · exact ⟨imp.binary,imp.size⟩
  have hpow (hw : w ≠ 0) (t : ℝ) (ht : t ≠ β) :
      P.real (accepted (confidence φ (coefficient C)) t)ᶜ <
      P.real (accepted (confidence ψ (coefficient C)) t)ᶜ := by
    have hR : 0 < R := mul_pos
      (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm (mt (strength_zero_iff w).mp hw)))
      (axisNorm_pos C β)
    have hn := coefficient_identified C hR ht
    exact sub_pos.mp ((mul_pos (mul_pos imp.positive (sq_pos_of_ne_zero hn))
      (Real.exp_pos _)).trans_le (exclusion_gain imp hb hs R hu hv (coefficient_unit C t)))
  refine ⟨⟨he,hf⟩,?_,?_,?_,?_,?_⟩
  · intro χ hχ
    rw [hL]
    exact true_coverage (tests χ hχ).1 (tests χ hχ).2 R u hp hv
  · intro hw t ht
    have h := hpow hw t ht
    have he' : MeasurableSet (accepted (confidence (k := k) φ (coefficient C)) t) :=
      measurable_prodMk_right he
    have hf' : MeasurableSet (accepted (confidence (k := k) ψ (coefficient C)) t) :=
      measurable_prodMk_right hf
    rw [measureReal_compl he',measureReal_compl hf'] at h
    rw [hL]
    exact (sub_lt_sub_iff_left _).mp h
  · intro hw I hI hfin
    rw [hL]
    exact strict_interval I hI hfin he hf β (hpow hw)
  · intro hw I hI χ hχ
    rw [hL,(strength_zero_iff w).mpr hw,zero_mul]
    exact zero_length (tests χ hχ).1 (tests χ hχ).2 u _ C hI
  · intro χ hχ
    rw [hL]
    exact full_length hα (tests χ hχ).1 (tests χ hχ).2 R hu hv C

end CLRT.Inversion
