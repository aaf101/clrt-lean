module

public import CLRT.PlugSizeCompact
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Nominal recalibration in `sec:plugsize`. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace CLRT.PlugSize
open Real

open Conditional FirstOrder

variable {k n m : ℕ} {b c t x y α γ : ℝ}


/-- The extension outside the nominal interval is used only to state
one-sided limits and continuity on the interval. -/
def index (γ : ℝ) : Index :=
  if h : γ ∈ Ioo (0:ℝ) 1 then ⟨γ,h⟩ else ⟨1/2,by norm_num⟩

theorem index_of_mem (hγ : γ ∈ Ioo (0:ℝ) 1) : index γ = ⟨γ,hγ⟩ :=
  dite_eq_left hγ

def sizeAt (n m : ℕ) (p : Index) := sSup (range (rejection n m p.2))

/-- Supremum over all standardized null means in dimension n+1. -/
def size (n m : ℕ) (γ : ℝ) := sizeAt n m (index γ)

theorem size_eq (n m : ℕ) (hγ : γ ∈ Ioo (0:ℝ) 1) :
    size n m γ = sSup (range (rejection n m hγ)) := by
  rw [size,index_of_mem hγ]; rfl

def upper (n m : ℕ) (γ : ℝ) := Ftail (n+1) m (star (index γ)/((n:ℝ)+1))

theorem size_bound (n m : ℕ) (γ : ℝ) : size n m γ ≤ upper n m γ := by
  apply csSup_le (range_nonempty _)
  rintro _ ⟨v,rfl⟩
  exact rejection_bound _ _ _ _

theorem rejection_le_size (n m : ℕ) (hγ : γ ∈ Ioo (0:ℝ) 1) (v : Fin (n+1) → ℝ) :
    rejection n m hγ v ≤ size n m γ := by
  rw [size_eq n m hγ]
  refine le_csSup ⟨upper n m γ,?_⟩ (mem_range_self v)
  rintro _ ⟨w,rfl⟩
  rw [upper,index_of_mem hγ]
  exact rejection_bound n m ⟨γ,hγ⟩ w

theorem upper_zero (n m : ℕ) : Tendsto (upper n (m+2)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have ht : Tendsto (fun γ => (index γ:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    refine (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with γ h₀ h₁
    rw [index_of_mem ⟨h₀,h₁⟩]; rfl
  exact (Ftail_zero n (m+1)).comp
    ((star_at_zero ht).atTop_div_const (show 0 < (n:ℝ)+1 by positivity))

def profile (m : ℕ) (u : Fin (n+1) → ℝ) (γ : ℝ) (x : Length) :=
  compactify m u (index γ) x

variable {u : Fin (n+1) → ℝ}

theorem size_compact (m : ℕ) (hu : colSq u = 1) :
    size n (m+2) = Estimated.size (profile (m+2) u) := by
  ext γ
  rw [Estimated.size, image_univ]
  apply le_antisymm
  · apply csSup_le (range_nonempty _)
    rintro _ ⟨v,rfl⟩
    obtain ⟨x,hx⟩ := compact_realizes (m+2) hu (index γ) v
    refine le_csSup ⟨upper n (m+2) γ,?_⟩ ⟨x,hx⟩
    rintro _ ⟨y,rfl⟩
    exact compact_bound m hu _ _
  apply csSup_le (range_nonempty _)
  rintro _ ⟨x,rfl⟩
  have he : ∀ v, rejection n (m+2) (index γ).2 v ≤ size n (m+2) γ := by
    intro v
    refine le_csSup ⟨upper n (m+2) γ,?_⟩ (mem_range_self v)
    rintro _ ⟨w,rfl⟩
    exact rejection_bound _ _ _ _
  unfold profile compactify
  split
  · exact le_of_tendsto (strong_limit m hu (tendsto_const_nhds (x:=index γ)) tendsto_id)
      (Eventually.of_forall fun b => he (b • u))
  exact he _


theorem profile_cont (m : ℕ) (hu : colSq u = 1) :
    Continuous (fun z : Index × Length => profile (m+2) u z.1 z.2) := by
  have he : (fun z : Index × Length => profile (m+2) u z.1 z.2) =
      (fun z : Index × Length => compactify (m+2) u z.1 z.2) := by
    funext z
    rw [profile,index_of_mem z.1.2]
  rw [he]
  exact compact_cont m hu

theorem profile_strict (m : ℕ) (u : Fin (n+1) → ℝ) (x : Length) :
    StrictMonoOn (fun γ => profile (m+2) u γ x) (Ioo 0 1) := by
  intro a ha b hb hab
  dsimp only [profile]
  rw [index_of_mem ha,index_of_mem hb]
  exact compact_strict m u x (a:=⟨a,ha⟩) (b:=⟨b,hb⟩) hab

private theorem unit_exists (n : ℕ) : ∃ u : Fin (n+1) → ℝ, colSq u = 1 :=
  (directions_unit (0 : Fin (n+1))).exists

theorem size_continuous (n m : ℕ) : ContinuousOn (size n (m+2)) (Ioo 0 1) := by
  obtain ⟨u,hu⟩ := unit_exists n
  rw [size_compact m hu]
  exact Estimated.size_continuous (profile_cont m hu)

theorem size_strictMono (n m : ℕ) : StrictMonoOn (size n (m+2)) (Ioo 0 1) := by
  obtain ⟨u,hu⟩ := unit_exists n
  rw [size_compact m hu]
  exact Estimated.size_strictMono (profile_cont m hu) (profile_strict m u)

theorem size_exceeds (n m : ℕ) (hγ : γ ∈ Ioo (0:ℝ) 1) :
    γ < size n (m+2) γ := by
  obtain ⟨u,hu⟩ := unit_exists n
  obtain ⟨b,hb⟩ := (overreject m hu hγ).exists
  exact hb.trans_le (rejection_le_size n (m+2) hγ (b • u))

theorem size_tendsto_zero (n m : ℕ) : Tendsto (size n (m+2)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (upper_zero n m)
    ?_ (Eventually.of_forall (size_bound n (m+2)))
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with γ h₀ h₁
  exact (lt_trans h₀ (size_exceeds n m ⟨h₀,h₁⟩)).le

theorem recalibration_unique (n m : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) :
    ∃! γ, γ ∈ Ioo (0:ℝ) α ∧ size n (m+2) γ = α := by
  obtain ⟨u,hu⟩ := unit_exists n
  rw [size_compact m hu]
  refine Estimated.recalibration_unique (profile_cont m hu) (profile_strict m u)
    (upper_zero n m) (fun γ _ x => compact_bound m hu (index γ) x) hα ?_
  refine ⟨⟨1,by norm_num⟩,?_⟩
  rw [profile,index_of_mem hα,compactify,ite_eq_left rfl]
  exact Ftail_strict (by omega) hα

theorem size_one (m : ℕ) (hγ : γ ∈ Ioo (0:ℝ) 1) :
    size 0 m γ = Ftail 1 m (zStar hγ ^ 2) := by
  have he : rejection 0 m hγ = (fun _ => Ftail 1 m (zStar hγ ^ 2)) := by
    funext v
    exact rejection_one m ⟨γ,hγ⟩ v
  rw [size_eq 0 m hγ,he,range_const,csSup_singleton]

end CLRT.PlugSize
