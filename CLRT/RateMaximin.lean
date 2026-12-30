module

public import CLRT.RateComparison

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace CLRT.Rates
open FirstOrder

variable {α : ℝ} {hα : α ∈ Ioo (0:ℝ) 1} {n : ℕ}

def directionValues (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns (n+2))) (a b : ℝ) :=
  {x | ∃ u : Fin (n+2) → ℝ, colSq u = 1 ∧
    x = gain (columnsLaw (a • u) (b • u)) ψ (clrtLevel n hα).1}

/-- The direction is chosen after both the test and the signed pair
in the second characterization of I_R in `sec:rates`. -/
def maximin (C : Coordinates) (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (R : ℝ) :=
  sSup {x | ∃ ψ, feasible C n hα ψ ∧ ∃ a b : ℝ, a^2+b^2 = R^2 ∧
    x = sInf (directionValues n hα ψ a b)}

theorem worst_le (ψ : Test (Columns (n+2))) (a b : ℝ) (u : Fin (n+2) → ℝ) (hu : colSq u = 1) :
    sInf (directionValues n hα ψ a b) ≤
      gain (columnsLaw (a • u) (b • u)) ψ (clrtLevel n hα).1 := by
  refine csInf_le ⟨-1,?_⟩ ⟨u,hu,rfl⟩
  rintro _ ⟨v,_,rfl⟩
  exact (gain_mem _ _ _).1

theorem worst_eq {ψ : Test (Columns (n+2))} (hi : invariant ψ)
    (a b : ℝ) (u : Fin (n+2) → ℝ) (hu : colSq u = 1) :
    sInf (directionValues n hα ψ a b) =
      gain (columnsLaw (a • u) (b • u)) ψ (clrtLevel n hα).1 := by
  refine le_antisymm (worst_le ψ a b u hu) (le_csInf ⟨_,u,hu,rfl⟩ ?_)
  rintro _ ⟨v,hv,rfl⟩
  exact le_of_eq (congrArg₂ (· - ·) (invariant_power hi a b hu hv)
    (invariant_power (invariant_data _) a b hu hv))

theorem I_le_maximin (C : Coordinates) (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (R : ℝ) :
    I C n hα R ≤ maximin C n hα R := by
  refine csSup_le (values_nonempty 0 _ _ _ _ ⟨feasible_self C n hα,invariant_data _⟩) ?_
  rintro x ⟨ψ,⟨hw,hI⟩,a,b,hR,u,hu,rfl⟩
  refine le_csSup ⟨1,?_⟩ ⟨ψ,hw,a,b,hR,(worst_eq hI a b u hu).symm⟩
  rintro _ ⟨χ,_,c,d,_,rfl⟩
  exact (worst_le χ c d u hu).trans (gain_mem _ _ _).2


theorem worst_le_average (ψ : Test (Columns (n+2))) (a b : ℝ) :
    sInf (directionValues n hα ψ a b) ≤
      (∫ v, (∫ y, ψ.reject y ∂columnsLaw (a • v) (b • v)) ∂directions (n+2)) -
      (∫ v, (∫ y, (clrtLevel n hα).1.reject y ∂columnsLaw (a • v) (b • v)) ∂directions (n+2)) := by
  have hi (χ : Test (Columns (n+2))) :
      Integrable (fun v => ∫ y, χ.reject y ∂columnsLaw (a • v) (b • v)) (directions (n+2)) := by
    have h := (integrable_const (1:ℝ)).sub (missAt_int χ (a,b))
    simpa only [Pi.sub_def,missAt,sub_sub_cancel] using h
  have h := integral_mono_ae (integrable_const (sInf (directionValues n hα ψ a b)))
    ((hi ψ).sub (hi (clrtLevel n hα).1)) ((directions_unit 0).mono fun u hu => worst_le ψ a b u hu)
  rwa [integral_const,probReal_univ,one_smul,integral_sub' (hi ψ) (hi (clrtLevel n hα).1)] at h

/-- Taking a worst case over the entire sphere in `sec:rates` always
gives zero because the null belongs to every sphere. -/
theorem sphere_inf_zero (C : Coordinates) (R : ℝ) {ψ : Test (Columns (n+2))}
    (hw : feasible C n hα ψ) :
    sInf (values (· = ψ) (clrtLevel n hα).1 gain R) = 0 := by
  obtain ⟨u,hu⟩ := (directions_unit (0 : Fin (n+2))).exists
  have hn : 0 ∈ values (· = ψ) (clrtLevel n hα).1 gain R :=
    ⟨ψ,rfl,0,R,by simp,u,hu,by rw [zero_smul,feasible_null hw]⟩
  have hl : 0 ∈ lowerBounds (values (· = ψ) (clrtLevel n hα).1 gain R) := by
    rintro _ ⟨χ,rfl,a,b,_,v,hv,rfl⟩
    exact feasible_nonneg hw a b v hv
  exact le_antisymm (csInf_le ⟨_,hl⟩ hn) (le_csInf ⟨_,hn⟩ hl)

end CLRT.Rates
