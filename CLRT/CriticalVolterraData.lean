module

public import CLRT.CriticalVolterraDomain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The Volterra system and normalized zeroth row at cutoff one. -/

@[expose] public section
noncomputable section
open Set Metric CLRT.Kummer
namespace CLRT.Volterra

variable {U : Set ℂ} {s F : ℂ → ℂ} {d R A ε ν : ℝ}

private theorem mem_of_scales {T : Set ℂ} (h : scales 1 ⊆ T) : (1:ℂ) ∈ T :=
  h (by rw [critical_scales];exact mem_singleton _)

/-- The row estimates use a strip in the imaginary part of the scale only.
They remain uniform when the angular parameter passes through minus one. -/
theorem CriticalBranch.higher (h : CriticalBranch U s) (hd : d < 1)
    (hR : d < R) (hA : 0 ≤ A) (hF : ∀ z ∈ ball (0:ℂ) R, ‖F z‖ ≤ A) (he : 0 < ε) :
    ∃ (V : Set ℂ) (C J : ℝ), CriticalBranch V s ∧ V ⊆ U ∧ Higher V F s 1 d ε C J := by
  let a := (1-d)/2
  have ha : 0 < a := by unfold a; linarith
  let δ := Real.sqrt (ε*a^3)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ^2 / (2*a^3) = ε/2 := by
    unfold δ
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  obtain ⟨T,B,J,hT,ht,hu,hB,hJ,hk⟩ := h.common hd hR hA hF
  let W := T ∩ {z : ℂ | a+d < z.re} ∩ {z : ℂ | |z.im| < δ}
  have hW : IsOpen W :=
    (hT.inter (isOpen_lt continuous_const Complex.continuous_re)).inter
      (isOpen_lt Complex.continuous_im.abs continuous_const)
  have hw : scales 1 ⊆ W := by
    rw [critical_scales,singleton_subset_iff]
    exact ⟨⟨mem_of_scales ht,show a+d < (1:ℂ).re by rw [Complex.one_re]; unfold a; linarith⟩,
      show |(1:ℂ).im| < δ by simpa using hδ⟩
  obtain ⟨V,hV,hv,hcl,hsub⟩ := shrink_scales hW hw
  have hcu : closure V ⊆ U := fun _ hz => hu (hsub hz).1.1
  have hr (z : ℂ) (hz : z ∈ closure V) : d < z.re :=
    lt_trans (lt_add_of_pos_left _ ha) (hsub hz).1.2
  obtain ⟨P,hP,hp⟩ := prefactor_uniform hcl (h.analytic.continuousOn.mono hcu) hr
  have hVu := subset_closure.trans hcu
  refine ⟨V,P*B,J,h.restrict hV (mem_of_scales hv) hVu,hVu,
    mul_pos (zero_lt_one.trans_le hP) hB,hJ,fun _ hz => hr _ (subset_closure hz),?_,?_⟩
  · intro z hz
    have hz' := hsub (subset_closure hz)
    have hscale : ScaleBound F (s z) z 1 d B P a δ :=
      ⟨hB,hP,ha,le_of_lt hz'.1.2,le_of_lt hz'.2,(h.small z (hVu hz)).le,
        fun x hx r hr => hp z (subset_closure hz) x hx r ⟨hr.1,hr.2.trans hx.2⟩,
        fun x hx => (hk z hz'.1.1 x hx).1⟩
    rw [← hδ']
    exact hscale.row_bound
  · exact fun z hz x hx => (hk z (hsub (subset_closure hz)).1.1 x hx).2

/-- Solve the normalized equation on a neighborhood of scale one. The
diagonal is nonzero there even though the Mellin exponent reaches its endpoint. -/
theorem CriticalBranch.seed (h : CriticalBranch U s) (hd : d ∈ Ioo (0:ℝ) 1)
    (hR : d < R) (hν : 0 < ν) (hA : 0 ≤ A)
    (hf : AnalyticOnNhd ℂ F (ball (0:ℂ) R)) (hF : ∀ z ∈ ball (0:ℂ) R, ‖F z‖ ≤ A)
    (h₀ : F 0 = (ν:ℂ)*1/2) (hr : ∀ x ∈ Icc (0:ℝ) d, (F x).im = 0) :
    ∃ V g H, CriticalBranch V s ∧ V ⊆ U ∧ Seed V F s g 1 d ν (ν/4) H := by
  obtain ⟨S,W,hS,hW,hs,hu,hw,hp⟩ := h.diagonal hd.2 hR
  obtain ⟨T,hT,ti,hts,hl,hb⟩ := exponent_domain hS hs hν
  have htu := hts.trans hu
  have hz : (0:ℂ) ∈ W := hw ⟨0,⟨le_rfl,hd.1.le⟩,Complex.ofReal_zero⟩
  have hp' := fun z hzt => hp z (hts hzt)
  obtain ⟨hcont,hy,hz'⟩ := initial_regular hA hf hF hT hW (h.analytic.mono htu) hp'
  let f := fun z y t => initial F (s z) z 1 y t
  have hi (z : ℂ) (hzt : z ∈ T) (t : ℝ) (_ : t ∈ Icc 0 1) :
      f z 0 t = exponent ν z := by
    have he := hp' z hzt 0 hz
    exact initial_zero h₀ he.2.2 (fun h' => by rw [h'] at he; simpa using he.2.1) t
  obtain ⟨V,hV,hv,ht,g,H,hH,hc',hg₀,hg,ha,hr',he⟩ :=
    scalar_raw (f := f) hT hW hz hcont hy hz' hw hd.1 ti hi
      (analytic_exponent ν T) (by positivity : 0 < ν/4) hl hb
  refine ⟨V,g,H,h.restrict hV (mem_of_scales hv) (ht.trans htu),ht.trans htu,by positivity,hH,
    fun _ h' => hl _ (ht h'),?_,hc',hg₀,hg,ha,?_,he⟩
  · intro z hv' y hy'
    exact (hp' z (ht hv') _ (hw ⟨y,hy',rfl⟩)).2.2
  · intro t h'
    refine hr' _ h' (exponent_real ν t) ?_
    intro x hx u h₁
    have hm := (hp' t (ht h') _ (hw ⟨d,⟨hd.1.le,le_rfl⟩,rfl⟩)).2.1
    rw [Complex.norm_of_nonneg hd.1.le,Complex.ofReal_re] at hm
    have hr₀ := initial_real hr (s t).re t 1 hm hx h₁
    rw [h.real_value (htu (ht h')),Complex.ofReal_one] at hr₀
    exact hr₀

end CLRT.Volterra
