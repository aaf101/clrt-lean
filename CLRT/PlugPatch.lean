module

public import CLRT.PlugPair
public import CLRT.PlugNoise
public import CLRT.PlugScatterDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
namespace CLRT.Plug
open Real Conditional Estimated
variable {k m n : ℕ} {A B K R S : Mat} {x z y a b u v : ℝ}

variable {γ d c : ℝ} {N : ℕ}

/-- Regions where an exchange is possible. The bound c applies to the
density throughout the two enlarged sets, including their boundaries. -/
structure Patch (n m : ℕ) (hγ : γ ∈ Ioo (0:ℝ) 1) (P : Pair N) (d c : ℝ) : Prop where
  radius : 0 < d
  small : d < P.low
  mass : 0 < c
  add : ∀ s ∈ Icc (0:ℝ) 1, ∀ E ∈ ball d, P.plus s + E ∈ domain ∧
    c ≤ betaWeight (n+2) m (P.plus s + E) ∧ margin (n+1) m hγ (P.plus s + E) < 0
  remove : ∀ e, ∀ E ∈ ball d, P.minus e + E ∈ domain ∧
    c ≤ betaWeight (n+2) m (P.minus e + E) ∧ 0 < margin (n+1) m hγ (P.minus e + E)

private theorem enlarge {D : Set Mat} (hc : IsCompact D) (hn : D.Nonempty)
    (hm : 2 ≤ m) (hd : D ⊆ domain) {f : Mat → ℝ} (hf : ContinuousOn f domain)
    (hp : ∀ X ∈ D, 0 < f X) :
    ∃ d c : ℝ, 0 < d ∧ 0 < c ∧ ∀ X ∈ D, ∀ E : Mat, ‖E‖ ≤ d →
      X+E ∈ domain ∧ c ≤ betaWeight (n+2) m (X+E) ∧ 0 < f (X+E) := by
  let w := betaWeight (n+2) m
  have hw : ContinuousOn w domain := betaWeight_continuous _ _
  obtain ⟨Y,hY,hy⟩ := hc.exists_isMinOn hn (hw.mono hd)
  have hpos : 0 < w Y := betaWeight_pos (by omega) hm (hd hY)
  let U := (domain ∩ w ⁻¹' Ioi (w Y / 2)) ∩ (domain ∩ f ⁻¹' Ioi 0)
  have ho : IsOpen U :=
    (hw.isOpen_inter_preimage domain_open isOpen_Ioi).inter
      (hf.isOpen_inter_preimage domain_open isOpen_Ioi)
  have ht : D ×ˢ ({0} : Set Mat) ⊆ (fun p : Mat × Mat => p.1+p.2) ⁻¹' U := by
    rintro ⟨X,E⟩ ⟨hX,hE⟩
    change E = 0 at hE
    change X+E ∈ U
    rw [hE,add_zero]
    exact ⟨⟨hd hX,(half_lt_self hpos).trans_le (hy hX)⟩,hd hX,hp X hX⟩
  obtain ⟨_,V,_,hv,h₁,h₂,h₃⟩ := generalized_tube_lemma hc isCompact_singleton
    (ho.preimage (continuous_fst.add continuous_snd)) ht
  obtain ⟨d,hδ,hV⟩ := Metric.mem_nhds_iff.mp (hv.mem_nhds (h₂ (mem_singleton (0:Mat))))
  refine ⟨d/2,w Y/2,half_pos hδ,half_pos hpos,?_⟩
  intro X hX E he
  have hE : E ∈ V := hV (by rw [Metric.mem_ball,dist_zero_right]; exact he.trans_lt (half_lt_self hδ))
  have h : X+E ∈ U := h₃ (show (X,E) ∈ _ from ⟨h₁ hX,hE⟩)
  exact ⟨h.1.1,le_of_lt (show w Y/2 < w (X+E) from h.1.2),h.2.2⟩

theorem patch_exists (n : ℕ) (hm : 2 ≤ m) (hγ : γ ∈ Ioo (0:ℝ) 1) :
    ∃ (P : Pair (n+2+m)) (d c : ℝ), Patch n m hγ P d c := by
  obtain ⟨P,hP⟩ := Pair.choose_pair (n+1) (show 0 < m by omega)
    (show 1 ≤ n+2+m by omega) hγ
  have hmarg : ContinuousOn (margin (n+1) m hγ) domain :=
    fun _ h => (margin_cont _ _ hγ h).continuousWithinAt
  have hs : IsCompact (P.plus '' Icc (0:ℝ) 1) :=
    isCompact_Icc.image (by unfold Pair.plus Pair.lin; fun_prop)
  obtain ⟨a,c₁,ha,hc₁,h₁⟩ := enlarge (n:=n) hs
    ⟨_,mem_image_of_mem _ (left_mem_Icc.mpr zero_le_one)⟩ hm
    (image_subset_iff.mpr (fun _ hs => P.plus_domain hs)) hmarg.neg
    (by rintro _ ⟨s,_,rfl⟩; exact neg_pos.mpr (P.plus_accept _ _ hγ s))
  have hr : IsCompact (range P.minus) := (finite_range _).isCompact
  obtain ⟨b,c₂,hb,hc₂,h₂⟩ := enlarge (n:=n) hr (range_nonempty _) hm
    (range_subset_iff.mpr P.minus_domain) hmarg
    (by rintro _ ⟨e,rfl⟩; exact hP e)
  let d := min (P.low/2) (min a b)
  have hd : 0 < d := lt_min (half_pos P.low_pos) (lt_min ha hb)
  refine ⟨P,d,min c₁ c₂,hd,(min_le_left _ _).trans_lt (half_lt_self P.low_pos),
    lt_min hc₁ hc₂,?_,?_⟩
  · intro s hs E he
    obtain ⟨hX,hc,hf⟩ := h₁ _ (mem_image_of_mem _ hs) E
      ((norm_ball hd.le he).trans ((min_le_right _ _).trans (min_le_left _ _)))
    exact ⟨hX,(min_le_left _ _).trans hc,neg_pos.mp hf⟩
  · intro e E he
    obtain ⟨hX,hc,hf⟩ := h₂ _ (mem_range_self e) E
      ((norm_ball hd.le he).trans ((min_le_right _ _).trans (min_le_right _ _)))
    exact ⟨hX,(min_le_right _ _).trans hc,hf⟩

end CLRT.Plug
