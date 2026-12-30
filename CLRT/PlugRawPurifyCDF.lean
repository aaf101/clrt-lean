module

public import CLRT.PlugRawPurifySphere
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Matrix
open scoped MatrixOrder
namespace CLRT.PlugRaw
open Conditional (gaussian)
variable {n k m N : ℕ} {a b x z y β₀ γ : ℝ}


open ProbabilityTheory
/-- Probability-integral transform on a compact interval. The maximal
point of a sublevel set handles possible flat portions of the cdf. -/
theorem uniform_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hs : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    μ.real {x | cdf μ x ≤ p} = p := by
  have h₀ : cdf μ 0 = 0 := by
    rw [cdf_eq_real]
    have he : Iic (0:ℝ) =ᵐ[μ] ({0} : Set ℝ) := by
      filter_upwards [hs] with x hx
      exact ⟨fun h => le_antisymm h hx.1,fun h => le_of_eq h⟩
    rw [measureReal_congr he,measureReal_eq_zero_iff]
    exact measure_singleton _
  have h₁ : cdf μ 1 = 1 := by
    rw [cdf_eq_real]
    have he : Iic (1:ℝ) =ᵐ[μ] univ := by
      filter_upwards [hs] with x hx
      exact ⟨fun _ => trivial,fun _ => hx.2⟩
    rw [measureReal_congr he,probReal_univ]
  have hc : ContinuousOn (cdf μ) (Icc (0:ℝ) 1) := by
    have ht : ContinuousOn (Rearrange.tail μ) (Ici (0:ℝ)) :=
      (integrable_const (1 : ℝ) (μ := μ)).integrableOn.continuousOn_Ici_primitive_Ioi
    refine (continuousOn_const.sub (ht.mono Icc_subset_Ici_self) :
      ContinuousOn (fun x => 1 - Rearrange.tail μ x) (Icc (0:ℝ) 1)).congr ?_
    intro x _
    simp only [Pi.sub_apply]
    rw [cdf_eq_real,Rearrange.tail_eq,← compl_Iic,measureReal_compl measurableSet_Iic,
      probReal_univ,sub_sub_cancel]
  obtain ⟨y,hy,hy'⟩ := intermediate_value_Icc zero_le_one hc
    (show p ∈ Icc (cdf μ 0) (cdf μ 1) by rwa [h₀,h₁])
  have hK : IsCompact {x | x ∈ Icc (0:ℝ) 1 ∧ cdf μ x ≤ p} :=
    isCompact_Icc.of_isClosed_subset (isClosed_Icc.isClosed_le hc continuousOn_const)
      (fun _ h => h.1)
  obtain ⟨t,ht⟩ := hK.exists_isGreatest ⟨y,hy,hy'.le⟩
  have he : {x | cdf μ x ≤ p} =ᵐ[μ] Iic t := by
    filter_upwards [hs] with x hx
    exact ⟨fun h => ht.2 ⟨hx,h⟩,
      fun h => ((cdf μ).mono h).trans ht.1.2⟩
  rw [measureReal_congr he,← cdf_eq_real]
  exact le_antisymm ht.1.2 (hy' ▸ (cdf μ).mono (ht.2 ⟨hy,hy'.le⟩))

def seed (hm : 2 ≤ m) (u : Fin m → ℝ) :=
  cdf (Plug.refLaw m) ((u ⟨0,by omega⟩)^2)

theorem seed_measurable (hm : 2 ≤ m) : Measurable (seed hm) :=
  (cdf (Plug.refLaw m)).mono.measurable.comp (by fun_prop :
    Measurable fun u : Fin m → ℝ => (u ⟨0,by omega⟩)^2)

theorem seed_uniform (hm : 2 ≤ m) {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    (directions m).real {u | seed hm u ≤ p} = p := by
  have : NullSingletonClass (Plug.refLaw m) := Plug.refLaw_atomless hm
  have he := uniform_cdf _ (Plug.refLaw_support m) hp
  have H : Plug.refLaw m = (directions m).map (fun u => (u ⟨0,by omega⟩)^2) := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hm
    rfl
  unfold Measure.real at he
  conv at he => lhs;arg 1;arg 1;rw [H]
  rw [Measure.map_apply (by fun_prop) (measurableSet_le
    (cdf (Plug.refLaw m)).mono.measurable measurable_const)] at he
  exact he

def draw (hm : 2 ≤ m) (p : ℝ) : Test (Fin m → ℝ) where
  reject := {u | seed hm u ≤ p}.indicator 1
  measurable := measurable_one.indicator (measurableSet_le (seed_measurable hm) measurable_const)
  bounds u := by simp only [indicator,Pi.one_apply]; split <;> simp

theorem draw_binary (hm : 2 ≤ m) (p : ℝ) : (draw hm p).Binary := by
  intro u
  simp only [draw,indicator,Pi.one_apply]
  split <;> simp

open RotationAverage in
theorem draw_haar (hm : 2 ≤ m) {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1)
    (u : Fin m → ℝ) (hu : colSq u = 1) :
    (∫ H, (draw hm p).reject (act H u) ∂uniform m) = p := by
  rw [Polar.haar_unit _ ⟨0,by omega⟩ u hu,draw]
  exact (integral_indicator_one (measurableSet_le (seed_measurable hm)
    measurable_const)).trans (seed_uniform hm hp)

end CLRT.PlugRaw

