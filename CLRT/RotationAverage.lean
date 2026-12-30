module

public import CLRT.RotationAverageGroup
public import CLRT.FirstAverage

/-!
# Rotation averaging of arbitrary tests

Section `sec:rates` averages over a common rotation of both data
columns. The average preserves every structural risk inequality
relative to the CLRT. Its power at each unit direction equals the
original test's average power over the sphere, and hence the two
tests agree in weighted average power at each radius.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace CLRT.RotationAverage
open FirstOrder

variable {k : ℕ}

private def pull {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ψ : Test Y) (f : X → Y) (hf : Measurable f) : Test X :=
  ⟨fun x => ψ.reject (f x),ψ.measurable.comp hf,fun _ => ψ.bounds _⟩

/-- Section `sec:rates`. The randomized test averages the original
rejection probability over a common orthogonal transformation. -/
def average (ψ : Test (Columns k)) : Test (Columns k) where
  reject p := ∫ H, ψ.reject (joint H p) ∂uniform k
  measurable :=
    (ψ.measurable.comp joint_measurable).stronglyMeasurable.integral_prod_right'.measurable
  bounds p := by
    refine ⟨integral_nonneg (fun _ => (ψ.bounds _).1),?_⟩
    have h : Measurable (fun H => joint H p) :=
      joint_measurable.comp (measurable_const.prodMk measurable_id)
    have ht := power_mem (fun _ : Unit => uniform k) (pull ψ _ h) ()
    exact ht.2

/-- Section `sec:rates`. The average is invariant under every joint
orthogonal transformation. No separate sign symmetry is imposed. -/
theorem invariant (ψ : Test (Columns k)) (H : Vec k ≃ₗᵢ[ℝ] Vec k)
    (S T : Fin k → ℝ) :
    (average ψ).reject (rotate H S,rotate H T) = (average ψ).reject (S,T) := by
  have h := integral_mul_right_eq_self (μ := uniform k)
    (fun G => ψ.reject (joint G (S,T))) (Unitary.linearIsometryEquiv.symm H)
  simpa only [average,joint,Prod.map_apply,act_trans] using h

private def powerAt (ψ : Test (Columns k)) (a b : ℝ) : Test (Fin k → ℝ) where
  reject u := ∫ p, ψ.reject p ∂columnsLaw (a • u) (b • u)
  measurable := by
    have hm : Measurable (missAt ψ (a,b)) :=
      (missAt_meas ψ).of_uncurry_left
    have ht : Measurable (fun u => 1 - missAt ψ (a,b) u) := measurable_const.sub hm
    simpa only [missAt,sub_sub_cancel] using ht
  bounds u := power_mem (fun _ : Unit => columnsLaw (a • u) (b • u)) ψ ()

private theorem average_shift (ψ : Test (Columns k)) (a b : ℝ) (u : Fin k → ℝ) :
    (powerAt (average ψ) a b).reject u =
      ∫ H, (powerAt ψ a b).reject (act H u) ∂uniform k := by
  let μ := columnsLaw (a • u) (b • u)
  let F := fun p H => ψ.reject (joint H p)
  have hi : Integrable (Function.uncurry F) (μ.prod (uniform k)) :=
    (pull ψ _ joint_measurable).integrable _
  change (∫ p, ∫ H, F p H ∂uniform k ∂μ) = _
  rw [integral_integral_swap hi]
  refine integral_congr_ae (ae_of_all _ fun H => ?_)
  have hp := joint_preserves H u a b
  exact (integral_map_of_stronglyMeasurable (μ := μ) hp.measurable
    ψ.measurable.stronglyMeasurable).symm.trans (by rw [show μ.map (joint H) = _ from hp.map_eq]; rfl)

/-- Section `sec:rates`. Rotation averaging preserves power averaged
over the uniform direction for every signed pair of coordinates. -/
theorem spherical_power (ψ : Test (Columns k)) (a b : ℝ) :
    (∫ u, (∫ p, (average ψ).reject p ∂columnsLaw (a • u) (b • u)) ∂directions k) =
      ∫ u, (∫ p, ψ.reject p ∂columnsLaw (a • u) (b • u)) ∂directions k := by
  let P := powerAt ψ a b
  let F := fun u H => P.reject (act H u)
  have hm : Measurable (fun p : (Fin k → ℝ) × Orthogonal k => act p.2 p.1) :=
    act_continuous.measurable.comp measurable_swap
  have hi : Integrable (Function.uncurry F) ((directions k).prod (uniform k)) :=
    (pull P _ hm).integrable _
  have he (H : Orthogonal k) :
      (∫ u, F u H ∂directions k) = ∫ u, P.reject u ∂directions k := by
    have hv : Measurable (act H) := rotate_measurable _
    unfold F
    rw [← integral_map_of_stronglyMeasurable hv P.measurable.stronglyMeasurable]
    unfold act
    rw [directions_rotate]
  change (∫ u, (powerAt (average ψ) a b).reject u ∂directions k) = _
  simp_rw [average_shift]
  change (∫ u, ∫ H, F u H ∂uniform k ∂directions k) = _
  rw [integral_integral_swap hi]
  simp only [he,integral_const,probReal_univ,one_smul]
  rfl

/-- Section `sec:rates`. A jointly invariant test has constant power
over directions of a given length, without any sign restrictions. -/
theorem invariant_power (ψ : Test (Columns k))
    (hψ : ∀ (H : Vec k ≃ₗᵢ[ℝ] Vec k) (S T : Fin k → ℝ),
      ψ.reject (rotate H S,rotate H T) = ψ.reject (S,T))
    (a b : ℝ) (u v : Fin k → ℝ) (hu : colSq u = colSq v) :
    (∫ p, ψ.reject p ∂columnsLaw (a • u) (b • u)) =
      ∫ p, ψ.reject p ∂columnsLaw (a • v) (b • v) := by
  obtain ⟨H,hH⟩ := rotate_exists u v hu
  let G : Orthogonal k := Unitary.linearIsometryEquiv.symm H
  have hv : act G u = v := by rw [act,show G = _ from rfl,MulEquiv.apply_symm_apply]; exact hH
  have hp := joint_preserves G u a b
  rw [hv] at hp
  rw [← hp.map_eq,integral_map_of_stronglyMeasurable hp.measurable ψ.measurable.stronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ fun p =>
    (hψ (Unitary.linearIsometryEquiv G) p.1 p.2).symm)

/-- Section `sec:rates`. At any unit direction the power of the
invariant average is the original power averaged over all directions. -/
theorem average_power (ψ : Test (Columns k)) (a b : ℝ) (u : Fin k → ℝ) (hu : colSq u = 1) :
    (∫ p, (average ψ).reject p ∂columnsLaw (a • u) (b • u)) =
      ∫ v, (∫ p, ψ.reject p ∂columnsLaw (a • v) (b • v)) ∂directions k := by
  have hk : 0 < k := by
    cases k with
    | zero => simp [colSq] at hu
    | succ n => exact Nat.succ_pos _
  rw [← spherical_power ψ a b]
  let P := powerAt (average ψ) a b
  have he : P.reject =ᵐ[directions k] fun _ => P.reject u := by
    filter_upwards [directions_unit ⟨0,hk⟩] with v hv
    exact invariant_power _ (invariant ψ) a b v u (hv.trans hu.symm)
  change P.reject u = ∫ v, P.reject v ∂directions k
  rw [integral_congr_ae he,integral_const,probReal_univ,one_smul]

/-- Section `sec:rates`. For every fixed-length weighting with independent
uniform directions, the two tests attain the same weighted average power. -/
theorem average_WAP (ψ : Test (Columns k)) (C : Coordinates) (w : ℝ → ℝ) (R : ℝ) :
    fixedWAP C w (average ψ) R = fixedWAP C w ψ R := by
  unfold fixedWAP
  simp_rw [spherical_power]

private theorem averaged_mono (ψ φ : Test (Columns k)) (a b : ℝ)
    (h : ∀ v, (powerAt ψ a b).reject v ≤ (powerAt φ a b).reject v) (u : Fin k → ℝ) :
    (powerAt (average ψ) a b).reject u ≤ (powerAt (average φ) a b).reject u := by
  have hm : Measurable (fun H : Orthogonal k => act H u) :=
    act_continuous.measurable.comp (measurable_id.prodMk measurable_const)
  rw [average_shift,average_shift]
  exact integral_mono ((pull (powerAt ψ a b) _ hm).integrable _)
    ((pull (powerAt φ a b) _ hm).integrable _) (fun _ => h _)

/-- Section `sec:rates`. The CLRT and every rule depending only on
the reduced statistics are fixed by rotation averaging. -/
theorem average_fixed (φ : Test Data) (k : ℕ) :
    average (asTest φ k) = asTest φ k := by
  have h : (average (asTest φ k)).reject = (asTest φ k).reject := by
    funext p
    have he (H : Orthogonal k) :
        (asTest φ k).reject (joint H p) = (asTest φ k).reject p :=
      simultaneous_rotation φ p.1 p.2 _ (rotate_dot (Unitary.linearIsometryEquiv H))
    simp only [average,he,integral_const,probReal_univ,one_smul]
  cases h₁ : average (asTest φ k) with
  | mk _ _ _ =>
    cases h₂ : asTest φ k with
    | mk _ _ _ =>
      rw [h₁,h₂] at h
      congr

/-- Section `sec:rates`. The same averaging preserves all structural
risk inequalities, including the size comparisons at the null. -/
theorem weaklyImproves (C : Coordinates) (ψ : Test (Columns k)) (φ : Test Data)
    (hw : WeaklyImproves (structuralLaw C k) (fun θ => θ.1 = C.β₀) ψ (asTest φ k)) :
    WeaklyImproves (structuralLaw C k) (fun θ => θ.1 = C.β₀) (average ψ) (asTest φ k) := by
  rw [weaklyImproves_iff] at hw ⊢
  rw [← average_fixed φ k]
  constructor
  · rintro ⟨β,u⟩ hβ
    exact averaged_mono ψ (asTest φ k) (C.r₁ * (β-C.β₀)) (C.r₂+C.r₃*(β-C.β₀))
      (fun v => hw.1 (β,v) hβ) u
  · rintro ⟨β,u⟩ hβ
    exact averaged_mono (asTest φ k) ψ (C.r₁ * (β-C.β₀)) (C.r₂+C.r₃*(β-C.β₀))
      (fun v => hw.2 (β,v) hβ) u

/-- Section `sec:rates`. The power gain at each direction is the
spherical average of the original gains relative to the CLRT. -/
theorem average_gain (ψ : Test (Columns k)) (φ : Test Data)
    (a b : ℝ) (u : Fin k → ℝ) (hu : colSq u = 1) :
    (∫ p, (average ψ).reject p - (asTest φ k).reject p ∂columnsLaw (a • u) (b • u)) =
      ∫ v, (∫ p, ψ.reject p - (asTest φ k).reject p ∂columnsLaw (a • v) (b • v))
        ∂directions k := by
  have h := average_power (asTest φ k) a b u hu
  rw [average_fixed] at h
  simp_rw [integral_sub ((average ψ).integrable _) ((asTest φ k).integrable _),
    integral_sub (ψ.integrable _) ((asTest φ k).integrable _),average_power ψ a b u hu,h]
  exact (integral_sub ((powerAt ψ a b).integrable (directions k))
    ((powerAt (asTest φ k) a b).integrable (directions k))).symm

end CLRT.RotationAverage
