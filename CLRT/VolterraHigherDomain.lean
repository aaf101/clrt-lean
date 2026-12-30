module

public import CLRT.VolterraDomain
public import CLRT.VolterraEntry
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Simultaneous estimates for the higher rows of `eq:volterra`
-/

@[expose] public section
noncomputable section
open Set Metric CLRT.Kummer
namespace CLRT.Volterra

/-- Bounds uniform over z, time, and the full infinite triangular system. -/
structure Higher (U : Set ℂ) (F s : ℂ → ℂ) (c d ε C J : ℝ) : Prop where
  cp : 0 < C
  jp : 1 ≤ J
  left : ∀ z ∈ U, d < z.re
  rows : ∀ z ∈ U, RowBound (movingRows F (s z) z c) d C (ε/2)
  lower : ∀ z ∈ U, ∀ x ∈ Icc 0 d, ∀ n : ℕ, 1 ≤ n →
    1/J ≤ ‖M (s z+n) ((z-x)*c/2)‖

variable {U : Set ℂ} {s F : ℂ → ℂ} {c d L ε C J R A : ℝ}

theorem Higher.nonzero (h : Higher U F s c d ε C J)
    {z : ℂ} (hz : z ∈ U) (x : ℝ) (hx : x ∈ Icc 0 d) (n : ℕ) (hn : 1 ≤ n) :
    M (s z+n) ((z-x)*c/2) ≠ 0 := by
  have hj := zero_lt_one.trans_le h.jp
  exact norm_pos_iff.mp ((by positivity : 0 < 1/J).trans_le (h.lower z hz x hx n hn))

theorem Higher.restrict (h : Higher U F s c d ε C J) {V : Set ℂ} (hv : V ⊆ U) :
    Higher V F s c d ε C J :=
  ⟨h.cp,h.jp,fun _ hz => h.left _ (hv hz),fun _ hz => h.rows _ (hv hz),
    fun _ hz => h.lower _ (hv hz)⟩

/-- `lem:flat`. Choose the width of the complex neighborhood after
fixing the allowed exponential growth ε. -/
theorem Branch.higher (h : Branch U s c L) (hc : 1 < c) (hd : d < 1)
    (hR : d < R) (hA : 0 ≤ A) (hF : ∀ z ∈ ball (0:ℂ) R, ‖F z‖ ≤ A) (he : 0 < ε) :
    ∃ (V : Set ℂ) (C J : ℝ), Branch V s c L ∧ V ⊆ U ∧ Higher V F s c d ε C J := by
  let a := (1-d)/2
  have ha : 0 < a := by unfold a; linarith
  let δ := Real.sqrt (ε*a^3)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ^2 / (2*a^3) = ε/2 := by
    unfold δ
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  obtain ⟨T,B,J,hT,ht,hu,hB,hJ,hk⟩ := h.common hd hc hR hA hF
  let W := T ∩ {z : ℂ | a+d < z.re} ∩ {z : ℂ | |z.im| < δ}
  have hW : IsOpen W :=
    (hT.inter (isOpen_lt continuous_const Complex.continuous_re)).inter
      (isOpen_lt Complex.continuous_im.abs continuous_const)
  have hw : scales L ⊆ W := by
    intro z hz
    refine ⟨⟨ht hz,?_⟩,?_⟩
    · obtain ⟨t,ht',rfl⟩ := hz
      change a+d < t
      unfold a
      linarith [ht'.1]
    · obtain ⟨t,_,rfl⟩ := hz
      exact (show |(t:ℂ).im| < δ by simpa using hδ)
  obtain ⟨V,hV,hv,hcl,hsub⟩ := shrink_scales hW hw
  have hcu : closure V ⊆ U := fun _ hz => hu (hsub hz).1.1
  have hr (z : ℂ) (hz : z ∈ closure V) : d < z.re :=
    lt_trans (lt_add_of_pos_left _ ha) (hsub hz).1.2
  obtain ⟨P,hP,hp⟩ := prefactor_uniform hcl (h.analytic.continuousOn.mono hcu) hr
  have hVu := subset_closure.trans hcu
  refine ⟨V,P*B,J,h.restrict hV hv hVu,hVu,mul_pos (zero_lt_one.trans_le hP) hB,hJ,
    fun _ hz => hr _ (subset_closure hz),?_,?_⟩
  · intro z hz
    have hz' := hsub (subset_closure hz)
    have hscale : ScaleBound F (s z) z c d B P a δ :=
      ⟨hB,hP,ha,le_of_lt hz'.1.2,le_of_lt hz'.2,(h.small z (hVu hz)).le,
        fun x hx r hr => hp z (subset_closure hz) x hx r ⟨hr.1,hr.2.trans hx.2⟩,
        fun x hx => (hk z hz'.1.1 x hx).1⟩
    rw [← hδ']
    exact hscale.row_bound
  · exact fun z hz x hx => (hk z (hsub (subset_closure hz)).1.1 x hx).2

end CLRT.Volterra
