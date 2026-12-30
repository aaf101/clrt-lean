module

public import CLRT.PolarGaussian
public import CLRT.Shift
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open MeasureTheory Set Real
namespace CLRT.Polar
open Conditional (gaussian)
variable {k n : ℕ}

/-- Lift a data test to a direction, the second column, and an independent
squared radial length. -/
def radial (ψ : Test (Columns k)) : Test (Columns k × ℝ) where
  reject p := ψ.reject (sqrt p.2 • p.1.1,p.1.2)
  measurable := ψ.measurable.comp ((measurable_snd.sqrt.smul (measurable_fst.comp
    measurable_fst)).prodMk (measurable_snd.comp measurable_fst))
  bounds _ := ψ.bounds _

def probability (ψ : Test (Columns k)) (p : Columns k) :=
  Rearrange.mass (chiSqLaw k) 0 (Rearrange.sectionTest (radial ψ) p)

theorem probability_measurable (ψ : Test (Columns k)) : Measurable (probability ψ) :=
  Rearrange.measurable_mass _ measurable_const _

/-- `sec:angular`. For fixed (direction,T), reject in the upper tail
with the same conditional null mass. The test accepts at the cutoff. -/
def ordered (ψ : Test (Columns k)) : Test (Columns k) where
  reject p := (Rearrange.upper (chiSqLaw k) 0
    (probability ψ (direction p.1,p.2))).reject (colSq p.1)
  measurable := by
    have hm : Measurable (fun p : Columns k => colSq p.1) := by unfold colSq; fun_prop
    have hu := (probability_measurable ψ).comp
      ((direction_measurable.comp measurable_fst).prodMk measurable_snd)
    exact measurable_one.indicator ((measurableSet_lt measurable_const hm).inter
      (measurableSet_lt ((Rearrange.tail_measurable _).comp hm) hu))
  bounds _ := (Rearrange.upper _ _ _).bounds _

theorem ordered_binary (ψ : Test (Columns k)) : (ordered ψ).Binary := by
  intro p
  simp only [ordered,Rearrange.upper,Set.indicator,Pi.one_apply]
  split <;> simp

theorem ordered_evenS (ψ : Test (Columns k)) (he : ∀ S T, ψ.reject (-S,T) = ψ.reject (S,T))
    (S T : Fin k → ℝ) : (ordered ψ).reject (-S,T) = (ordered ψ).reject (S,T) := by
  have h (u : Fin k → ℝ) : probability ψ (-u,T) = probability ψ (u,T) := by
    simp only [probability,Rearrange.mass_eq,Rearrange.sectionTest,radial,smul_neg,he]
  have hs : colSq (-S) = colSq S := by simp [colSq]
  have hd : direction (-S) = - direction S := by rw [direction,direction,hs,smul_neg]
  simp only [ordered,hs,hd,h]

theorem ordered_evenT (ψ : Test (Columns k)) (he : ∀ S T, ψ.reject (S,-T) = ψ.reject (S,T))
    (S T : Fin k → ℝ) : (ordered ψ).reject (S,-T) = (ordered ψ).reject (S,T) := by
  have h (u : Fin k → ℝ) : probability ψ (u,-T) = probability ψ (u,T) := by
    simp only [probability,Rearrange.mass_eq,Rearrange.sectionTest,radial,he]
  simp only [ordered,h]

theorem ordered_eval (ψ : Test (Columns k)) (u T : Fin k → ℝ) (hu : colSq u = 1)
    {q : ℝ} (hq : 0 < q) :
    (ordered ψ).reject (sqrt q • u,T) =
      (Rearrange.upper (chiSqLaw k) 0 (probability ψ (u,T))).reject q := by
  have hs : colSq (sqrt q • u) = q := by rw [colSq_smul,hu,mul_one,sq_sqrt hq.le]
  have hd : direction (sqrt q • u) = u := by
    rw [direction,hs,inv_smul_smul₀ (sqrt_pos.mpr hq).ne']
  simp only [ordered,hd,hs]

theorem chi_positive (n : ℕ) : ∀ᵐ x ∂chiSqLaw (n+1), 0 < x := by
  have hh : ∀ᵐ x ∂chiSqLaw (n+1), x ≠ 0 := by rw [ae_iff]; simp
  exact ((chiSqLaw_nonneg _).and hh).mono fun _ hx => hx.1.lt_of_ne hx.2.symm

theorem ordered_mass (ψ : Test (Columns (n+1))) (u T : Fin (n+1) → ℝ) (hu : colSq u = 1) :
    (∫ q, (ordered ψ).reject (sqrt q • u,T) ∂chiSqLaw (n+1)) =
      ∫ q, ψ.reject (sqrt q • u,T) ∂chiSqLaw (n+1) := by
  refine (integral_congr_ae ((chi_positive n).mono fun q hq =>
    ordered_eval ψ u T hu hq)).trans ?_
  rw [probability,Rearrange.upper_mass _ (chiSqLaw_tail_strict n),Rearrange.mass_eq,
    Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ q ∂chiSqLaw (n+1), q ∈ Ioi (0:ℝ)
      from chi_positive n)]
  rfl

private theorem formula (ψ : Test (Columns (n+1))) (T : Fin (n+1) → ℝ) :
    conditionalRejection ψ T =
      ∫ u, ∫ q, ψ.reject (sqrt q • u,T) ∂chiSqLaw (n+1) ∂directions (n+1) := by
  let f : Test (Fin (n+1) → ℝ) := ⟨fun S => ψ.reject (S,T),
    ψ.measurable.comp (measurable_id.prodMk measurable_const),fun _ => ψ.bounds _⟩
  let g : Test ((Fin (n+1) → ℝ) × ℝ) := ⟨fun p => f.reject (compose p),
    f.measurable.comp compose_measurable,fun _ => f.bounds _⟩
  exact (test_formula f 0).trans (integral_prod _ (g.integrable _))

theorem ordered_size (ψ : Test (Columns (n+1))) (T : Fin (n+1) → ℝ) :
    conditionalRejection (ordered ψ) T = conditionalRejection ψ T := by
  rw [formula,formula]
  exact integral_congr_ae ((directions_unit 0).mono fun u hu => ordered_mass ψ u T hu)

theorem ordered_similar {α : ℝ} {ψ : Test (Columns (n+1))} (hs : CondSimilar α ψ) :
    CondSimilar α (ordered ψ) := by
  intro m
  exact (hs m).mono fun T hT => (ordered_size ψ T).trans hT

end CLRT.Polar

