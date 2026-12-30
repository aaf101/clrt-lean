module

public import CLRT.VolterraDomain
public import CLRT.VolterraDiagonal
import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section
open Set
namespace CLRT.Volterra
open Kummer

private theorem Branch.no_zero {U : Set ℂ} {s : ℂ → ℂ} {c L : ℝ}
    (h : Branch U s c L) (hc : 1 < c) {t η : ℝ} (ht : (t:ℂ) ∈ U)
    (hη : η ∈ Icc 0 t) : D (s t) t c η ≠ 0 := by
  have hs := h.strip t ht
  have hz : M ↑(s t).re ↑(t*c/2) = 0 := by
    rw [h.real_value ht]
    push_cast
    exact h.zero t ht
  have hn := D_neg hs (zero_lt_one.trans hc) hη hz
  rw [h.real_value ht] at hn
  exact fun he => hn.ne (congrArg Complex.re he)

/-- `eq:volterra`. Nonvanishing of the continued zeroth diagonal on
one complex product neighborhood of all real scales and all lags. -/
theorem Branch.diagonal {U : Set ℂ} {s : ℂ → ℂ} {c L d R : ℝ}
    (h : Branch U s c L) (hc : 1 < c) (hd : d < 1) (hR : d < R) :
    ∃ V W : Set ℂ, IsOpen V ∧ IsOpen W ∧ scales L ⊆ V ∧ V ⊆ U ∧
      Complex.ofReal '' Icc (0:ℝ) d ⊆ W ∧
      ∀ z ∈ V, ∀ y ∈ W, ‖y‖ < R ∧ ‖y‖ < z.re ∧ D (s z) z c y ≠ 0 := by
  let f := fun p : ℂ × ℂ => (s p.1,p.1,(c:ℂ),p.2)
  let A := {q : ℂ × ℂ × ℂ × ℂ | ‖q.2.2.2‖ < R ∧ ‖q.2.2.2‖ < q.2.1.re ∧
    D q.1 q.2.1 q.2.2.1 q.2.2.2 ≠ 0}
  have hf : ContinuousOn f (U ×ˢ (univ : Set ℂ)) :=
    (h.analytic.continuousOn.comp (s := U ×ˢ (univ : Set ℂ))
      continuous_fst.continuousOn (fun _ hp => hp.1)).prodMk (by fun_prop)
  have ho : IsOpen A := by
    unfold A
    simp only [ofPred_and]
    exact (isOpen_lt (by fun_prop) continuous_const).inter
      ((isOpen_lt (by fun_prop) (by fun_prop)).inter
        (isOpen_ne_fun D_continuous continuous_const))
  have hi : scales L ×ˢ (Complex.ofReal '' Icc (0:ℝ) d) ⊆
      (U ×ˢ univ) ∩ f ⁻¹' A := by
    rintro ⟨z,y⟩ ⟨hz,hy⟩
    have hu := h.contains hz
    obtain ⟨t,ht,rfl⟩ := hz
    obtain ⟨η,hη,rfl⟩ := hy
    have he := hη.2.trans_lt (hd.trans_le ht.1)
    refine ⟨⟨hu,mem_univ _⟩,?_⟩
    change ‖(η:ℂ)‖ < R ∧ ‖(η:ℂ)‖ < (t:ℂ).re ∧ D (s t) t c η ≠ 0
    rw [Complex.norm_of_nonneg hη.1, Complex.ofReal_re]
    exact ⟨hη.2.trans_lt hR,he,h.no_zero hc hu ⟨hη.1,he.le⟩⟩
  obtain ⟨V,W,hV,hW,hv,hw,hsub⟩ := generalized_tube_lemma (compact_scales L)
    (isCompact_Icc.image Complex.continuous_ofReal)
    (hf.isOpen_inter_preimage (h.opened.prod isOpen_univ) ho) hi
  exact ⟨V ∩ U,W,hV.inter h.opened,hW,subset_inter hv h.contains,inter_subset_right,hw,
    fun z hz y hy => (hsub (show (z,y) ∈ V ×ˢ W from ⟨hz.1,hy⟩)).2⟩

end CLRT.Volterra
