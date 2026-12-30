module

public import CLRT.FirstDensityDef
public import CLRT.Main

/-!
# Average type II error under a fixed coefficient density

The test can depend on R and may randomize. The law of directions is
independent of the draw of the coefficient, and the rotation is common
to the two Gaussian means, as in `prop:firstorder`.
-/

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace CLRT.FirstOrder
open Inversion
variable {k : ℕ}

/-- All measurable randomized tests of level α in `prop:firstorder`. -/
abbrev LevelTest (k : ℕ) (α : ℝ) :=
  {ψ : Test (Columns k) // ∀ m, (∫ y, ψ.reject y ∂columnsLaw 0 m) ≤ α}

/-- The restriction to all null values of the second mean coincides
with the level condition on the original structural parameter space. -/
theorem level_iff (C : Coordinates) (α : ℝ) (ψ : Test (Columns k)) :
    Level (structuralLaw C k) (fun θ => θ.1 = C.β₀) α ψ ↔
      ∀ m, (∫ y, ψ.reject y ∂columnsLaw 0 m) ≤ α := by
  constructor
  · intro h m
    have hh := h (C.β₀,C.r₂⁻¹ • m) rfl
    simpa [power,structuralLaw,smul_inv_smul₀ C.hr₂] using hh
  · rintro h ⟨β,v⟩ (rfl : β = C.β₀)
    simpa [power,structuralLaw] using h (C.r₂ • v)

def missAt (ψ : Test (Columns k)) (x : ℝ × ℝ) (u : Fin k → ℝ) :=
  1 - ∫ y, ψ.reject y ∂columnsLaw (x.1 • u) (x.2 • u)

def avgMiss (ψ : Test (Columns k)) (x : ℝ × ℝ) :=
  ∫ u, missAt ψ x u ∂directions k

theorem missAt_mem (ψ : Test (Columns k)) (x : ℝ × ℝ) (u : Fin k → ℝ) :
    missAt ψ x u ∈ Icc (0:ℝ) 1 := by
  have h := power_mem (fun _ : Unit => columnsLaw (x.1 • u) (x.2 • u)) ψ ()
  unfold missAt
  exact ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩

theorem missAt_meas (ψ : Test (Columns k)) : Measurable (Function.uncurry (missAt ψ)) := by
  let shift (θ : (ℝ × ℝ) × (Fin k → ℝ)) (p : Columns k) : Columns k :=
    (θ.1.1 • θ.2 + p.1, θ.1.2 • θ.2 + p.2)
  have hm : Measurable (Function.uncurry shift) := by unfold Function.uncurry shift; fun_prop
  have he (θ : (ℝ × ℝ) × (Fin k → ℝ)) : columnsLaw (θ.1.1 • θ.2) (θ.1.2 • θ.2) =
      (columnsLaw 0 0).map (shift θ) := by
    unfold columnsLaw
    rw [← shifted_gaussian (θ.1.1 • θ.2),← shifted_gaussian (θ.1.2 • θ.2)]
    exact Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)
  have hp : Function.uncurry (missAt ψ) =
      fun θ => 1 - ∫ p, ψ.reject (shift θ p) ∂columnsLaw 0 0 := by
    funext θ
    have hh : Measurable (shift θ) := hm.comp (measurable_const.prodMk measurable_id)
    unfold Function.uncurry missAt
    rw [he θ,integral_map hh.aemeasurable ψ.measurable.aestronglyMeasurable]
  rw [hp]
  exact measurable_const.sub (ψ.measurable.comp hm).stronglyMeasurable.integral_prod_right'.measurable


theorem missAt_int (ψ : Test (Columns k)) (x : ℝ × ℝ) :
    Integrable (missAt ψ x) (directions k) := by
  refine Integrable.of_bound
    ((missAt_meas ψ).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    1 (ae_of_all _ fun u => ?_)
  change ‖missAt ψ x u‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_nonneg (missAt_mem ψ x u).1]
  exact (missAt_mem ψ x u).2

theorem avgMiss_meas (ψ : Test (Columns k)) : Measurable (avgMiss ψ) :=
  (missAt_meas ψ).stronglyMeasurable.integral_prod_right'.measurable

theorem avgMiss_mem (ψ : Test (Columns k)) (x : ℝ × ℝ) : avgMiss ψ x ∈ Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg (fun u => (missAt_mem ψ x u).1),?_⟩
  simpa [avgMiss] using integral_mono (missAt_int ψ x) (integrable_const (1:ℝ))
    (fun u => (missAt_mem ψ x u).2)

/-- Average acceptance at fixed length, parameterized by the angular pair. -/
def profile (ψ : Test (Columns k)) (R : ℝ) (x : ℝ × ℝ) :=
  avgMiss ψ (R*x.1,R*x.2)

theorem profile_meas (ψ : Test (Columns k)) (R : ℝ) : Measurable (profile ψ R) :=
  (avgMiss_meas ψ).comp ((measurable_const.mul measurable_fst).prodMk
    (measurable_const.mul measurable_snd))

/-- M_R in `prop:firstorder`. The integration uses the coefficient
density on the full real line. -/
def averageError (C : Coordinates) (w : ℝ → ℝ) (ψ : Test (Columns k)) (R : ℝ) :=
  ∫ β, profile ψ R (coefficient C β) * w β

def localMiss (C : Coordinates) (ψ : Test (Columns k)) (R h : ℝ) :=
  avgMiss ψ (h,R*branch C (h/R))

theorem localMiss_meas (C : Coordinates) (ψ : Test (Columns k)) (R : ℝ) :
    Measurable (localMiss C ψ R) :=
  (avgMiss_meas ψ).comp (measurable_id.prodMk
    (measurable_const.mul ((branch_continuous C).measurable.comp (measurable_id.div_const R))))

theorem localMiss_scaled (C : Coordinates) (ψ : Test (Columns k)) {R : ℝ} (hr : 0 < R) (s : ℝ) :
    localMiss C ψ R (R*s) = profile ψ R (s,branch C s) := by
  simp only [localMiss,profile,mul_div_cancel_left₀ _ hr.ne']


def fixedWAP (C : Coordinates) (w : ℝ → ℝ) (ψ : Test (Columns k)) (R : ℝ) :=
  ∫ β, (∫ u, (∫ y, ψ.reject y ∂columnsLaw
    ((R*(coefficient C β).1) • u) ((R*(coefficient C β).2) • u)) ∂directions k) * w β

/-- The fixed-length integral of the acceptance probability equals
one minus the WAP, even if the rule randomizes. -/
theorem error_eq (C : Coordinates) {w : ℝ → ℝ} (hi : (∫ β, w β) = 1)
    (ψ : Test (Columns k)) (R : ℝ) :
    averageError C w ψ R = 1 - fixedWAP C w ψ R := by
  have hw : Integrable w volume := by
    by_contra h
    exact zero_ne_one ((integral_undef h).symm.trans hi)
  let A := fun β => profile ψ R (coefficient C β)
  have hm : Measurable A := (profile_meas ψ R).comp (coefficient_continuous C).measurable
  have ha : Integrable (fun β => A β * w β) volume := by
    refine hw.bdd_mul (c := 1) hm.aestronglyMeasurable (ae_of_all _ fun β => ?_)
    have ht : A β ∈ Icc (0:ℝ) 1 := avgMiss_mem _ _
    rw [Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact ht.2
  suffices fixedWAP C w ψ R = 1 - averageError C w ψ R by linarith
  conv_rhs => rw [← hi, averageError,← integral_sub hw ha]
  unfold fixedWAP
  apply integral_congr_ae
  refine ae_of_all _ fun β => ?_
  let x := (R*(coefficient C β).1,R*(coefficient C β).2)
  have hd : (∫ u, (1 - missAt ψ x u) ∂directions k) = 1 - A β := by
    rw [integral_sub (integrable_const _) (missAt_int ψ x),integral_const]
    simp [A,profile,avgMiss,x]
  simp only [missAt,sub_sub_cancel] at hd
  change _ = w β - A β * w β
  rw [← one_sub_mul]
  exact congrArg (· * w β) hd

theorem branch_abs_atTop (C : Coordinates) (h : ℝ) :
    Tendsto (fun R : ℝ => |R * branch C (h/R)|) atTop atTop := by
  have hb : |branch C 0| = 1 := by
    simp [branch,abs_div,div_self (abs_ne_zero.mpr C.hr₂)]
  have ht : Tendsto (fun R : ℝ => |branch C (h/R)|) atTop (𝓝 1) := by
    rw [← hb]
    exact (((branch_continuous C).tendsto _).comp
      (tendsto_const_nhds.div_atTop tendsto_id)).abs
  simp only [abs_mul]
  exact (tendsto_atTop_mono (fun x : ℝ => le_abs_self x) tendsto_id).atTop_mul_pos (by norm_num) ht

end CLRT.FirstOrder
