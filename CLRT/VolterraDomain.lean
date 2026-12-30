module

public import CLRT.VolterraEntryAnalytic
public import CLRT.KummerParameter
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-!
# Common parameter neighborhoods in `lem:flat`

All scale choices are uniform over the entire real segment.
-/

@[expose] public section
noncomputable section
open Set Metric CLRT.Kummer
namespace CLRT.Volterra

def scales (L : ℝ) := Complex.ofReal '' Icc (1:ℝ) L

theorem compact_scales (L : ℝ) : IsCompact (scales L) :=
  isCompact_Icc.image Complex.continuous_ofReal

variable {L d c : ℝ} {U : Set ℂ} {s : ℂ → ℂ}

/-- Shrink to an open parameter neighborhood with a compact closure
inside a prescribed open set. -/
theorem shrink_scales (ho : IsOpen U) (hi : scales L ⊆ U) :
    ∃ V : Set ℂ, IsOpen V ∧ scales L ⊆ V ∧ IsCompact (closure V) ∧ closure V ⊆ U := by
  obtain ⟨r,hr,hs⟩ := (compact_scales L).exists_cthickening_subset_open ho hi
  have he := closure_minimal (thickening_subset_cthickening r (scales L)) isClosed_cthickening
  exact ⟨_,isOpen_thickening,self_subset_thickening hr _,
    (compact_scales L).cthickening.of_isClosed_subset isClosed_closure he,he.trans hs⟩

/-- The angular root properties needed to choose common neighborhoods. -/
structure Branch (U : Set ℂ) (s : ℂ → ℂ) (c L : ℝ) : Prop where
  opened : IsOpen U
  contains : scales L ⊆ U
  analytic : AnalyticOnNhd ℂ s U
  strip : ∀ z ∈ U, (s z).re ∈ Ioo (-1:ℝ) 0
  zero : ∀ z ∈ U, M (s z) (z*c/2) = 0
  small : ∀ z ∈ U, ‖s z + 1/2‖ < 1
  real : ∀ t : ℝ, (t:ℂ) ∈ U → (s t).im = 0

theorem branch_exists (hc : 1 < c) (L : ℝ) :
    ∃ U s, Branch U s c L := by
  obtain ⟨U,s,ho,hi,ha,hp,hr⟩ := angular_parameter hc L
  exact ⟨U,s,ho,hi,ha,fun z hz => (hp z hz).1,fun z hz => (hp z hz).2.1,
    fun z hz => (hp z hz).2.2,hr⟩

theorem Branch.real_value (h : Branch U s c L) {t : ℝ} (ht : (t:ℂ) ∈ U) :
    ↑(s t).re = s t :=
  Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (h.real t ht))

theorem Branch.restrict (h : Branch U s c L) {V : Set ℂ} (ho : IsOpen V)
    (hi : scales L ⊆ V) (hv : V ⊆ U) : Branch V s c L :=
  ⟨ho,hi,h.analytic.mono hv,fun z hz => h.strip z (hv hz),
    fun z hz => h.zero z (hv hz),fun z hz => h.small z (hv hz),
    fun t ht => h.real t (hv ht)⟩

/-- Pull an open neighborhood of real Kummer triples back to a
single scale neighborhood valid for every time. -/
theorem Branch.triples (h : Branch U s c L) (hd : d < 1) (hc : 1 < c)
    {W : Set (ℂ × ℂ × ℂ)} (ho : IsOpen W)
    (hw : ∀ u l v : ℝ, -1 ≤ u → 0 ≤ l → 0 ≤ v →
      |u| < 2+|L|+c → l < 2+|L|+c → v < 2+|L|+c →
      (1-d)*c/4 < l*v/2 → ((u:ℂ),(l:ℂ),(v:ℂ)) ∈ W) :
    ∃ V : Set ℂ, IsOpen V ∧ scales L ⊆ V ∧ V ⊆ U ∧
      ∀ z ∈ V, ∀ x ∈ Icc 0 d, (s z,z-x,(c:ℂ)) ∈ W := by
  let f (p : ℂ × ℝ) := (s p.1, p.1-(p.2:ℂ), (c:ℂ))
  have hf : ContinuousOn f (U ×ˢ (univ : Set ℝ)) :=
    (h.analytic.continuousOn.comp (s := U ×ˢ (univ : Set ℝ)) continuous_fst.continuousOn (fun _ hp => hp.1)).prodMk
      ((continuous_fst.sub (Complex.continuous_ofReal.comp continuous_snd)).continuousOn.prodMk
        continuousOn_const)
  have he : scales L ×ˢ Icc 0 d ⊆ (U ×ˢ univ) ∩ f ⁻¹' W := by
    rintro ⟨z,x⟩ ⟨hz,hx⟩
    have hu := h.contains hz
    obtain ⟨t,ht,rfl⟩ := hz
    refine ⟨⟨hu,mem_univ _⟩,?_⟩
    have hs := h.strip t hu
    have hx₀ : 0 ≤ x := hx.1
    have hx₁ : x ≤ d := hx.2
    have ht₀ := ht.1
    have ht₁ := ht.2.trans (le_abs_self L)
    have h₁ : (1-d)*c/4 < (t-x)*c/2 := by
      nlinarith [mul_pos (sub_pos.mpr hd) (show 0 < c by linarith),
        mul_le_mul_of_nonneg_right (show 1-d ≤ t-x by linarith) (show 0 ≤ c by linarith)]
    have hh := hw (s t).re (t-x) c hs.1.le (by linarith) (by linarith)
      (by rw [abs_of_neg hs.2]; linarith [abs_nonneg L,hs.1]) (by linarith)
      (by linarith [abs_nonneg L]) h₁
    rw [h.real_value hu,Complex.ofReal_sub] at hh
    exact hh
  obtain ⟨V,T,hV,_,hv,ht,hsub⟩ := generalized_tube_lemma (compact_scales L)
    isCompact_Icc (hf.isOpen_inter_preimage (h.opened.prod isOpen_univ) ho) he
  exact ⟨V ∩ U,hV.inter h.opened,subset_inter hv h.contains,inter_subset_right,
    fun z hz x hx => (hsub (show (z,x) ∈ V ×ˢ T from ⟨hz.1,ht hx⟩)).2⟩

/-- Simultaneous control of the kernel and of the nonzero diagonal,
at all positive indices and all intermediate scales. -/
theorem Branch.common {F : ℂ → ℂ} {R A : ℝ} (h : Branch U s c L)
    (hd : d < 1) (hc : 1 < c) (hR : d < R) (hA : 0 ≤ A)
    (hF : ∀ z ∈ ball (0:ℂ) R, ‖F z‖ ≤ A) :
    ∃ (V : Set ℂ) (B J : ℝ), IsOpen V ∧ scales L ⊆ V ∧ V ⊆ U ∧ 0 < B ∧ 1 ≤ J ∧
      ∀ z ∈ V, ∀ x ∈ Icc 0 d,
        (∀ r ∈ Icc 0 d, KernelBound F (s z) (z-x) c B r) ∧
        ∀ n : ℕ, 1 ≤ n → 1/J ≤ ‖M (s z+n) ((z-x)*c/2)‖ := by
  have h₁ : 0 ≤ 2 + |L| + c := by linarith [abs_nonneg L]
  have h₂ : 0 < (1-d)*c/4 :=
    div_pos (mul_pos (sub_pos.mpr hd) (zero_lt_one.trans hc)) (by norm_num)
  obtain ⟨V,hV,hv,J,hJ,hj⟩ := growth_uniform _ h₁ h₂
  obtain ⟨W,hW,hw,B,hB,hb⟩ := kernel_M_uniform hA hF _ h₁ h₂
  obtain ⟨T,hT,hi,hs,ht⟩ := h.triples hd hc (hV.inter hW)
    (fun u l v hu hl hv' h₃ h₄ h₅ h₆ =>
      ⟨hv u l v hu hl hv' h₃ h₄ h₅ h₆,hw u l v hu hl hv' h₃ h₄ h₅ h₆⟩)
  refine ⟨T,B,J,hT,hi,hs,hB,hJ,?_⟩
  intro z hz x hx
  constructor
  · intro r hr
    exact hb _ _ _ (ht z hz x hx).2 r
      (by rw [mem_ball,dist_zero_right,Complex.norm_of_nonneg hr.1]; exact hr.2.trans_lt hR)
  · intro n hn
    have hpos : 0 ≤ (Complex.sqrt ((z-x)*c/2)).re := by
      rw [Complex.sqrt,Complex.cpow_inv_two_re]
      exact Real.sqrt_nonneg _
    exact le_trans (div_le_div_of_nonneg_right (Real.one_le_exp_iff.mpr (by positivity))
      (zero_le_one.trans hJ)) (hj _ _ _ (ht z hz x hx).1 n hn).1

/-- A compact positive-scale set bounds the prefactor in
the row-sum inequality following `eq:volterra`. -/
theorem prefactor_uniform {T : Set ℂ} (hT : IsCompact T) (hs : ContinuousOn s T)
    (hd : ∀ z ∈ T, d < z.re) :
    ∃ P : ℝ, 1 ≤ P ∧ ∀ z ∈ T, ∀ x ∈ Icc 0 d, ∀ r ∈ Icc 0 d,
      ‖((z-x)/(z-x+r))^(s z)‖ ≤ P := by
  let f (p : ℂ × ℝ × ℝ) := (s p.1, p.1-(p.2.1:ℂ),(p.2.2:ℂ))
  let A := T ×ˢ Icc 0 d ×ˢ Icc 0 d
  have hf : ContinuousOn f A :=
    (hs.comp (s := A) continuous_fst.continuousOn (fun _ hp => hp.1)).prodMk
      (by unfold A; fun_prop)
  have hg : ContinuousOn (fun p => transport (f p).1 (f p).2.1 (f p).2.2 0 0) A := by
    intro p hp
    have h₀ := hd _ hp.1
    have h₁ : 0 < (f p).2.1.re := by
      simp only [f,Complex.sub_re,Complex.ofReal_re]
      exact sub_pos.mpr (hp.2.1.2.trans_lt h₀)
    have h₂ : 0 < ((f p).2.1+(f p).2.2).re := by
      rw [Complex.add_re]
      exact add_pos_of_pos_of_nonneg h₁ hp.2.2.1
    exact (transport_joint 0 0 h₁ h₂).continuousAt.comp_continuousWithinAt (hf _ hp)
  obtain ⟨P,hP⟩ := (hT.prod (isCompact_Icc.prod isCompact_Icc)).exists_bound_of_continuousOn hg
  refine ⟨max 1 P, le_max_left _ _,?_⟩
  intro z hz x hx r hr
  have he := hP (z,x,r) ⟨hz,hx,hr⟩
  simpa [transport,binom,f] using he.trans (le_max_right 1 P)

end CLRT.Volterra
