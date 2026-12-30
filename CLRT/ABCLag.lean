module

public import CLRT.ABCLagRegular
import Mathlib.Tactic.Positivity

/-! The common neighborhood and bounds in `eq:ABC` for the three
amplitudes used in `lem:singularity`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter CLRT.Volterra
namespace CLRT.ABC

variable {V : Set ℂ} {s F : ℂ → ℂ} {w : ℂ → ℕ → ℝ → ℂ} {c L ν ε D v : ℝ}

/-- The gain kernel and both conditional loss kernels have bounded
holomorphic amplitudes with a common strictly positive real lower bound
for all sufficiently large arguments. -/
theorem lag_regular_lag (k : ℕ) (h : LagBranch V s c L) (hw : Solution V F s w c D ν ε)
    (hd : D ∈ Ioo (0:ℝ) 1) (hν : 0 < ν) (hv : 0 < v) (he : v*(1+Real.exp ε) < 1) :
    ∃ U : Set ℂ, IsOpen U ∧ scales L ⊆ U ∧ U ⊆ V ∧
      ∃ b M P₀ : ℝ, 0 < b ∧ 0 < M ∧ 0 < P₀ ∧ ∀ P ≥ P₀, ∀ x ∈ Icc (0:ℝ) v,
        LagRegular U (strip (fun z => 1-1/z) (fun z => H s w ν D z k P x) ν P) b M ∧
        ∀ i ∈ Icc (1:ℕ) 2, LagRegular U (strip id (fun z => Ji s w ν D z i P x) ν P) b M := by
  have ho := h.opened.inter (Lag.region_open D)
  have hi := subset_inter h.contains (Lag.scales_region hd.2)
  obtain ⟨U,ho',hi',hk,hu⟩ := shrink_scales ho hi
  have h' := h.restrict ho hi inter_subset_left
  have hw' := hw.restrict (show V ∩ Lag.region D ⊆ V from inter_subset_left)
  obtain ⟨b,M,hb,hM,h₀⟩ := (Lag.gain_profile D k).regular_lag h' hw' hd.1 hν hv he
    inter_subset_right hk hu
  obtain ⟨b₁,M₁,hb₁,hM₁,h₁⟩ := (Lag.loss_profile D 1).regular_lag h' hw' hd.1 hν hv he
    inter_subset_right hk hu
  obtain ⟨b₂,M₂,hb₂,hM₂,h₂⟩ := (Lag.loss_profile D 2).regular_lag h' hw' hd.1 hν hv he
    inter_subset_right hk hu
  obtain ⟨P₀,hP₀⟩ := eventually_atTop.1
    ((eventually_gt_atTop (0:ℝ)).and (h₀.and (h₁.and h₂)))
  refine ⟨U,ho',hi',(subset_closure.trans hu).trans inter_subset_left,
    min b (min b₁ b₂),max M (max M₁ M₂),P₀,by positivity,by positivity,(hP₀ P₀ le_rfl).1,?_⟩
  intro P hP x hx
  obtain ⟨_,hH,hJ,hJ'⟩ := hP₀ P hP
  refine ⟨(hH x hx).mono subset_closure (min_le_left _ _) (le_max_left _ _),?_⟩
  intro i hi''
  rcases show i = 1 ∨ i = 2 from by obtain ⟨_,_⟩ := hi''; omega with rfl|rfl
  · exact (hJ x hx).mono subset_closure ((min_le_right _ _).trans (min_le_left _ _))
      ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hJ' x hx).mono subset_closure ((min_le_right _ _).trans (min_le_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _))

theorem lag_regular (k : ℕ) (h : Branch V s c L) (hw : Solution V F s w c D ν ε)
    (hd : D ∈ Ioo (0:ℝ) 1) (hν : 0 < ν) (hv : 0 < v) (he : v*(1+Real.exp ε) < 1) :
    ∃ U : Set ℂ, IsOpen U ∧ scales L ⊆ U ∧ U ⊆ V ∧
      ∃ b M P₀ : ℝ, 0 < b ∧ 0 < M ∧ 0 < P₀ ∧ ∀ P ≥ P₀, ∀ x ∈ Icc (0:ℝ) v,
        LagRegular U (strip (fun z => 1-1/z) (fun z => H s w ν D z k P x) ν P) b M ∧
        ∀ i ∈ Icc (1:ℕ) 2, LagRegular U (strip id (fun z => Ji s w ν D z i P x) ν P) b M :=
  lag_regular_lag k (Or.inl h) hw hd hν hv he

end CLRT.ABC
