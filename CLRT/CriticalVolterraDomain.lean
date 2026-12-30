module

public import CLRT.CriticalBranch
public import CLRT.VolterraMain
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Local simultaneous control of the Volterra diagonals at cutoff one. -/

@[expose] public section
noncomputable section
open Set Metric CLRT.Kummer
namespace CLRT.Volterra

variable {U : Set ℂ} {s F : ℂ → ℂ} {d R A ε ν : ℝ}

theorem critical_scales : scales 1 = {(1:ℂ)} := by simp [scales]

theorem CriticalBranch.includes (h : CriticalBranch U s) : scales 1 ⊆ U := by
  rw [critical_scales]
  exact singleton_subset_iff.mpr h.contains

private theorem critical_diagonal (y : ℂ) : D (-1) 1 1 y = -1 := by
  have he : (fun u : ℂ => M (-1) ((1-u)*1/2)) = id := by
    funext u
    rw [minus_one,id_eq]
    ring
  rw [D,he]
  by_cases hy : y = 0
  · simp [hy]
  · simp [dslope_of_ne _ hy,slope_def_field,hy]

theorem CriticalBranch.diagonal (h : CriticalBranch U s) (hd : d < 1) (hR : d < R) :
    ∃ V W : Set ℂ, IsOpen V ∧ IsOpen W ∧ scales 1 ⊆ V ∧ V ⊆ U ∧
      Complex.ofReal '' Icc (0:ℝ) d ⊆ W ∧
      ∀ z ∈ V, ∀ y ∈ W, ‖y‖ < R ∧ ‖y‖ < z.re ∧ D (s z) z 1 y ≠ 0 := by
  let f (p : ℂ × ℂ) := (s p.1,p.1,(1:ℂ),p.2)
  let T := {q : ℂ × ℂ × ℂ × ℂ | ‖q.2.2.2‖ < R ∧ ‖q.2.2.2‖ < q.2.1.re ∧
    D q.1 q.2.1 q.2.2.1 q.2.2.2 ≠ 0}
  have hf : ContinuousOn f (U ×ˢ (univ : Set ℂ)) :=
    (h.analytic.continuousOn.comp (s := U ×ˢ (univ : Set ℂ))
      continuous_fst.continuousOn (fun _ hp => hp.1)).prodMk (by fun_prop)
  have ho : IsOpen T := by
    unfold T
    simp only [ofPred_and]
    exact (isOpen_lt (by fun_prop) continuous_const).inter
      ((isOpen_lt (by fun_prop) (by fun_prop)).inter
        (isOpen_ne_fun D_continuous continuous_const))
  have hi : scales 1 ×ˢ (Complex.ofReal '' Icc (0:ℝ) d) ⊆ (U ×ˢ univ) ∩ f ⁻¹' T := by
    rw [critical_scales]
    rintro ⟨z,y⟩ ⟨hz,hy⟩
    change z = 1 at hz
    subst z
    obtain ⟨η,hη,rfl⟩ := hy
    refine ⟨⟨h.contains,mem_univ _⟩,?_⟩
    change ‖(η:ℂ)‖ < R ∧ ‖(η:ℂ)‖ < (1:ℂ).re ∧ D (s 1) 1 1 η ≠ 0
    rw [Complex.norm_of_nonneg hη.1,Complex.one_re,h.base,critical_diagonal]
    exact ⟨hη.2.trans_lt hR,hη.2.trans_lt hd,by norm_num⟩
  obtain ⟨V,W,hV,hW,hv,hw,hsub⟩ := generalized_tube_lemma (compact_scales 1)
    (isCompact_Icc.image Complex.continuous_ofReal)
    (hf.isOpen_inter_preimage (h.opened.prod isOpen_univ) ho) hi
  exact ⟨V ∩ U,W,hV.inter h.opened,hW,subset_inter hv h.includes,inter_subset_right,hw,
    fun z hz y hy => (hsub (show (z,y) ∈ V ×ˢ W from ⟨hz.1,hy⟩)).2⟩

/-- At each positive index the parameter s+m is nonnegative at the
center. The open bounds from `eq:Kummerbound` cover both sides at once. -/
theorem CriticalBranch.common (h : CriticalBranch U s)
    (hd : d < 1) (hR : d < R) (hA : 0 ≤ A)
    (hF : ∀ z ∈ ball (0:ℂ) R, ‖F z‖ ≤ A) :
    ∃ (V : Set ℂ) (B J : ℝ), IsOpen V ∧ scales 1 ⊆ V ∧ V ⊆ U ∧ 0 < B ∧ 1 ≤ J ∧
      ∀ z ∈ V, ∀ x ∈ Icc 0 d,
        (∀ r ∈ Icc 0 d, KernelBound F (s z) (z-x) 1 B r) ∧
        ∀ n : ℕ, 1 ≤ n → 1/J ≤ ‖M (s z+n) ((z-x)*1/2)‖ := by
  have hp : 0 < (1-d)/4 := by linarith
  obtain ⟨V,hV,hv,J,hJ,hj⟩ := growth_uniform _ (by norm_num : (0:ℝ) ≤ 2) hp
  obtain ⟨W,hW,hw,B,hB,hb⟩ := kernel_M_uniform hA hF _ (by norm_num : (0:ℝ) ≤ 2) hp
  let f (p : ℂ × ℝ) := (s p.1, p.1-(p.2:ℂ), (1:ℂ))
  have hf : ContinuousOn f (U ×ˢ (univ : Set ℝ)) :=
    (h.analytic.continuousOn.comp (s := U ×ˢ (univ : Set ℝ))
      continuous_fst.continuousOn (fun _ hp => hp.1)).prodMk
      ((continuous_fst.sub (Complex.continuous_ofReal.comp continuous_snd)).continuousOn.prodMk
        continuousOn_const)
  have he : scales 1 ×ˢ Icc 0 d ⊆ (U ×ˢ univ) ∩ f ⁻¹' (V ∩ W) := by
    rw [critical_scales]
    rintro ⟨z,x⟩ ⟨hz,hx⟩
    change z = 1 at hz
    subst z
    refine ⟨⟨h.contains,mem_univ _⟩,?_⟩
    have h₁ := hx.1
    have h₂ := hx.2
    have hi : ((↑(-1:ℝ):ℂ),(↑(1-x):ℂ),(↑(1:ℝ):ℂ)) ∈ V ∩ W :=
      ⟨hv _ _ _ le_rfl (by linarith) zero_le_one (by norm_num)
        (by linarith) one_lt_two (by linarith),
       hw _ _ _ le_rfl (by linarith) zero_le_one (by norm_num)
        (by linarith) one_lt_two (by linarith)⟩
    simpa only [mem_preimage,f,h.base,Complex.ofReal_neg,Complex.ofReal_sub,
      Complex.ofReal_one] using hi
  obtain ⟨T,X,hT,_,ht,hx,hsub⟩ := generalized_tube_lemma (compact_scales 1)
    isCompact_Icc (hf.isOpen_inter_preimage (h.opened.prod isOpen_univ) (hV.inter hW)) he
  refine ⟨T ∩ U,B,J,hT.inter h.opened,subset_inter ht h.includes,inter_subset_right,hB,hJ,?_⟩
  intro z hz x hx'
  have hu := (hsub (show (z,x) ∈ T ×ˢ X from ⟨hz.1,hx hx'⟩)).2
  constructor
  · intro r hr
    exact hb _ _ _ hu.2 r
      (by rw [mem_ball,dist_zero_right,Complex.norm_of_nonneg hr.1]; exact hr.2.trans_lt hR)
  · intro n hn
    have hpos : 0 ≤ (Complex.sqrt ((z-x)*1/2)).re := by
      rw [Complex.sqrt,Complex.cpow_inv_two_re]
      exact Real.sqrt_nonneg _
    exact le_trans (div_le_div_of_nonneg_right (Real.one_le_exp_iff.mpr (by positivity))
      (zero_le_one.trans hJ)) (hj _ _ _ hu.1 n hn).1

end CLRT.Volterra
