module

public import CLRT.ABCRight
public import CLRT.AngularFlat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A single family of weights for all tests in `eq:ABC`. -/

@[expose] public section
noncomputable section
open Set Filter Topology CLRT.Volterra
namespace CLRT.ABC

variable {α v D ε L : ℝ}

/-- `eq:ABC`. The analytic continuation of the boundary difference is
valid on one neighborhood for every pair of tests. -/
theorem right_exists (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ha : α < alphaZero)
    (hL : L ∈ Ioo (1:ℝ) 2) (hd : D ∈ Ioo (0:ℝ) 1) (hd' : L-1 < D)
    (hv : v ∈ Ioo (0:ℝ) (1/2)) (hv' : 1-1/L < v)
    (hε : 0 < ε) (he : v*(1+Real.exp ε)<1) :
    let c := zStar hα^2
    let ν := (n:ℝ)+1
    let F := Laplace.C₀ n hα
    ∃ V s w, Branch V s c L ∧ Solution V F s w c D ν ε ∧
      (∀ z ∈ V, D < z.re ∧ 0 < (exponent ν z).re) ∧
      ∀ ψ φ : Test (Columns (n+2)),
        AnalyticOnNhd ℂ (fun z => right n α ψ φ (s z) z (exponent ν z) (w z) v D) V := by
  intro c ν F
  have hν : 0 < ν := by unfold ν; positivity
  have hv₁ : v ∈ Ioo (0:ℝ) 1 := ⟨hv.1,by linarith [hv.2]⟩
  obtain ⟨r,β,hr,hm⟩ := margin_exists hL hd' hv' hv.2
  obtain ⟨V,s,w,h,hw,ho,M,hM,hb⟩ := lemma_flat n hα ha L hd hv₁ hε he
  obtain ⟨T,ht⟩ := eventually_atTop.mp hb
  obtain ⟨U,a,S,p,hU,hsub,h₁,_,hp,hu⟩ := h.flat_domain hd hν
  obtain ⟨K,hK,hk⟩ := A_bound h hw hv.1 he
  let W := U ∩ {z : ℂ | z.re < r}
  have hop : IsOpen W := hU.opened.inter (isOpen_lt Complex.continuous_re continuous_const)
  have hi : scales L ⊆ W := by
    rintro z hz
    refine ⟨hU.contains hz,?_⟩
    obtain ⟨t,ht',rfl⟩ := hz
    exact ht'.2.trans_lt hr
  have hj : W ⊆ V := fun _ hz => hsub hz.1
  have hw' := h.restrict hop hi hj
  refine ⟨W,s,w,hw',hw.restrict hj,fun z hz => ho z (hj hz),?_⟩
  apply right_analytic n hα hw' (hw.restrict hj) hv.1 he hd.1
    (fun z hz => (ho z (hj hz)).2) hm (fun _ hz => le_of_lt hz.2)
    (p := p) (a := a) (S := S) (K := K) _ hM (T := T)
    (fun q hq z hz => ht q hq z (hj hz))
  intro z hz
  obtain ⟨_,hS,hω,hlo,hhi⟩ := hu z hz.1
  exact ⟨⟨hv.1,hv₁.2.le⟩,⟨hd.1,hd.2.le⟩,hp.1,hlo,hhi,h₁,hω,(ho z (hj hz)).1.le,
    hS,hK,hk z (hj hz)⟩

end CLRT.ABC
