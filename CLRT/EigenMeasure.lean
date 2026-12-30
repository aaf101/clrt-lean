module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The half-interval Gaussian Hilbert space in `eq:profile`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology InnerProductSpace Module.End
open scoped ENNReal symmDiff RealInnerProductSpace
namespace CLRT.Eigen
open Real

variable {C x y a b : ℝ}

def weight (x : ℝ) := exp (-(x^2)/2)

theorem weight_pos (x : ℝ) : 0 < weight x := exp_pos _

theorem weight_cont : Continuous weight := by unfold weight; fun_prop

def law (C : ℝ) : Measure ℝ :=
  (volume.restrict (Icc 0 C)).withDensity (fun x => ENNReal.ofReal (weight x))

theorem law_le (C : ℝ) : law C ≤ volume.restrict (Icc 0 C) := by
  refine le_trans (withDensity_mono (ae_of_all _ ?_)) (le_of_eq withDensity_one)
  intro x
  exact ENNReal.ofReal_le_one.mpr (exp_le_one_iff.mpr (by nlinarith))

instance (C : ℝ) : IsFiniteMeasure (law C) := isFiniteMeasure_of_le _ (law_le C)

theorem law_ae (C : ℝ) : ∀ᵐ x ∂law C, x ∈ Icc 0 C :=
  (Measure.absolutelyContinuous_of_le (law_le C)).ae_le (ae_restrict_mem measurableSet_Icc)


theorem law_ae_iff {P : ℝ → Prop} :
    (∀ᵐ x ∂law C, P x) ↔ ∀ᵐ x ∂volume.restrict (Icc 0 C), P x := by
  rw [law,ae_withDensity_iff weight_cont.measurable.ennreal_ofReal]
  exact ⟨fun h => h.mono fun x hx => hx (ENNReal.ofReal_pos.mpr (weight_pos x)).ne',
    fun h => h.mono fun _ hx _ => hx⟩

theorem integral_law (C : ℝ) (f : ℝ → ℝ) :
    (∫ x, f x ∂law C) = ∫ x in Icc 0 C, weight x * f x := by
  rw [law,integral_withDensity_eq_integral_toReal_smul weight_cont.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun x => by
    simp only [ENNReal.toReal_ofReal (weight_pos x).le,smul_eq_mul])

abbrev H (C : ℝ) := Lp ℝ 2 (law C)

def step (C x : ℝ) : H C :=
  indicatorConstLp 2 (measurableSet_Iic (a := x)) (measure_ne_top _ _) (1:ℝ)

theorem step_inner (f : H C) (x : ℝ) :
    ⟪step C x, f⟫ = ∫ z in Iic x, f z ∂law C :=
  L2.inner_indicatorConstLp_one _ _ f


private theorem diff_Iic (x y : ℝ) : Iic y ∆ Iic x ⊆ uIoc x y := by
  intro z hz
  simp only [Set.mem_symmDiff,mem_Iic,mem_uIoc,not_le] at hz ⊢
  rcases hz with ⟨hy,hx⟩|⟨hx,hy⟩
  · exact Or.inl ⟨hx,hy⟩
  · exact Or.inr ⟨hy,hx⟩

theorem step_cont (C : ℝ) : Continuous (step C) := by
  apply continuous_indicatorConstLp_set (s := Iic) (by norm_num)
  intro x
  have ht : Tendsto (fun y => ENNReal.ofReal |y-x|) (𝓝 x) (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.comp (show Continuous (fun y => |y-x|) by fun_prop)).tendsto x
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => bot_le) ?_
  intro y
  apply ((law_le C).trans Measure.restrict_le_self _).trans
  dsimp only
  rw [← volume_uIoc]
  exact measure_mono (diff_Iic x y)


theorem integrable_H (f : H C) : Integrable (fun y => f y) (law C) :=
  (Lp.memLp f).integrable (by norm_num)

theorem step_separates (hC : 0 < C) (f : H C)
    (hf : ∀ x ∈ Icc (0:ℝ) C, ⟪step C x,f⟫ = 0) : f = 0 := by
  have h0 : (∫ z, f z ∂law C) = 0 := by
    have h := hf C ⟨hC.le,le_rfl⟩
    rwa [step_inner,Measure.restrict_eq_self_of_ae_mem
      ((law_ae C).mono (fun z hz => show z ∈ Iic C from hz.2))] at h
  have hi := integrable_H f
  apply Lp.ext
  refine (hi.ae_eq_zero_of_forall_setIntegral_eq_zero ?_).trans (Lp.coeFn_zero ℝ _ _).symm
  suffices hs : ∀ S, MeasurableSet S → (∫ z in S, f z ∂law C) = 0 from
    fun S hS _ => hs S hS
  apply MeasurableSpace.induction_on_inter (C := fun S _ => (∫ z in S, f z ∂law C) = 0)
    (borel_eq_generateFrom_Iic ℝ) isPiSystem_Iic
  · simp
  · rintro _ ⟨x,rfl⟩
    rcases lt_or_ge x 0 with hx|hx
    · exact setIntegral_eq_zero_of_ae_eq_zero ((law_ae C).mono fun _ hz h =>
        (hx.not_ge (hz.1.trans h)).elim)
    rcases le_total x C with hx'|hx'
    · exact (step_inner f x).symm.trans (hf _ ⟨hx,hx'⟩)
    · rwa [Measure.restrict_eq_self_of_ae_mem
        ((law_ae C).mono (fun z hz => show z ∈ Iic x from hz.2.trans hx'))]
  · intro S hS h
    rw [setIntegral_compl hS hi,h,h0,sub_zero]
  · intro S hd hm hh
    rw [integral_iUnion hm hd hi.integrableOn]
    simp [hh]

end CLRT.Eigen

