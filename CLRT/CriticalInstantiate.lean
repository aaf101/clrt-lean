module

public import CLRT.CriticalMake
import Mathlib.Tactic.Ring

/-! Instantiating the threshold continuation in `sec:rapid`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory CLRT.ABC CLRT.Singularity
namespace CLRT.Critical

variable {X : Type} [MeasurableSpace X] {s f : ℂ → ℂ} {ν v r b M δ P₀ N : ℝ}
  {K : ℂ → ℝ → ℝ → ℂ}

theorem term_eq (f : ℂ → ℂ) (ν : ℝ) (K : ℂ → ℝ → ℝ → ℂ)
    {P : ℝ} (hp : 0 < P) (x d : ℝ) (a m : ℂ → ℂ) (z : ℂ) :
    (term f ν K P x d a m).kernel z = m z * ((d:ℂ)^(a z) * K z P x) := by
  unfold Term.kernel term
  dsimp only
  conv_rhs => rw [← unstrip f (fun z => K z P x) ν hp z]
  ring

namespace Layout

variable (L : Layout X v)

def piece (s f : ℂ → ℂ) (ν : ℝ) (K : ℂ → ℝ → ℝ → ℂ) (hs : s 1 = -1) :
    Piece X s v where
  μ := L.μ
  finite := L.finite
  g := L.value K
  d := L.d
  B := L.B
  J := L.J
  cut := L.cut
  outside := L.outside
  measurable_d := L.measurable_d
  measurable_B := L.measurable_B
  measurable_J := L.measurable_J
  paths := L.paths
  W p := L.W p 0
  L := Function.uncurry L.W
  measurable_W := L.weight.comp (measurable_id.prodMk (measurable_const (a := (0:ℝ))))
  measurable_L := L.weight
  positive_W := L.positive_W
  positive_L := L.positive_L
  O p := term f ν K (L.P p 0) 0 (L.d p) (fun _ => 0) (fun _ => 1)
  E p := term f ν K (L.P p 0) 0 (L.d p) (fun z => s z+1) (fun _ => 1)
  I p := term f ν K (L.P p.1 p.2) p.2 p.2 s (dslope s 1)
  raw p hp z := by
    rw [term_eq _ _ _ (L.positive_P _ hp)]
    simp [value]
  edge p hp z := by
    rw [term_eq _ _ _ (L.positive_P _ hp)]
    unfold value
    ring
  inside p hp z := by
    rw [term_eq _ _ _ (L.positive_Q _ hp)]
    simp only [Function.uncurry,interiorValue,value]
    ring
  agree p hp := by
    rw [term_eq _ _ _ (L.positive_P _ hp),term_eq _ _ _ (L.positive_P _ hp),hs,neg_add_cancel]

theorem valid (hs : s 1 = -1) (hv : v < 1)
    (h : Regular s f ν v r b M δ P₀ N K) (hl : L.Large δ N)
    (he : Estimates L.μ (L.value K) s v L.d L.B) :
    (L.piece s f ν K hs).Valid r b M δ P₀ := by
  have hd (p) : L.d p ∈ Ioc (0:ℝ) 1 := ⟨(L.cut p).1,(L.cut p).2.trans hv.le⟩
  refine ⟨he,fun p hp => h.plain _ (hl.1 p hp).1 _ (hd p) (hl.1 p hp).2,
    fun p hp => h.edge _ (hl.1 p hp).1 _ (hd p) (hl.1 p hp).2,?_⟩
  intro p hp
  obtain ⟨hN,hx,hd'⟩ := hl.2 p hp
  exact h.inside _ hN _ hx hd'

end Layout
end CLRT.Critical
