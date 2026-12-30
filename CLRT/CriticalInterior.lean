module

public import CLRT.CriticalPiece
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Integrability after the angular split in `sec:rapid`

The large-angle integral has a positive real kernel near the endpoint.
Its iterated integral can be bounded using the centered integral and
the adjusted boundary term. This also gives absolute integrability in
the product space, without interchanging conditionally convergent terms.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Metric CLRT.ABC CLRT.Singularity
namespace CLRT.Critical.Piece

variable {X : Type} [MeasurableSpace X] {s : ℂ → ℂ} {v : ℝ}
  {A : Piece X s v} {z : ℂ} {t : ℝ}

def sect (A : Piece X s v) (z : ℂ) (p : X) :=
  ∫ x in Ioc (A.d p) v, interiorValue s A.g (p,x) z

private theorem inner {p : X}
    (hi : IntegrableOn (A.centered z p) (Ioc 0 v)) :
    IntegrableOn (fun x => interiorValue s A.g (p,x) z) (Ioc (A.d p) v) := by
  have hd := A.cut p
  have hn : (0:ℝ) ∉ uIcc (A.d p) v := by rw [uIcc_of_le hd.2];exact fun h => hd.1.not_ge h.1
  have hp := (intervalIntegral.intervalIntegrable_cpow (μ := volume) (r := s z) (Or.inr hn)).1
  have h₁ := hi.mono_set (Ioc_subset_Ioc_left hd.1.le)
  have h₂ := h₁.add (hp.mul_const (A.g p z 0))
  simp only [Pi.add_def,centered,mul_sub,sub_add_cancel] at h₂
  exact h₂.const_mul _

private theorem inner_eq (hs : s 1 = -1) {p : X}
    (hi : IntegrableOn (A.centered z p) (Ioc 0 v)) :
    renorm (s z) v (A.g p z) = A.adjusted.F p z + (z-1) * A.sect z p +
      (s z+1) * (∫ x in Ioc (0:ℝ) (A.d p), A.centered z p x) := by
  have he := sub_smul_dslope s 1 z
  rw [smul_eq_mul,hs,sub_neg_eq_add] at he
  rw [renorm_split (A.cut p) hi,sect]
  simp only [interiorValue,integral_const_mul,← mul_assoc (z-1),he]
  rfl

theorem Left.renorm (hi : A.Left z) :
    Integrable (fun p => ABC.renorm (s z) v (A.g p z)) A.μ :=
  (hi.2.1.const_mul _).add (hi.2.2.integral_prod_left.const_mul _)

private theorem sect_int (hs : s 1 = -1) (hz : z ≠ 1)
    (hi : A.Left z) (he : Integrable (fun p => A.adjusted.F p z) A.μ) :
    Integrable (A.sect z) A.μ := by
  refine (((hi.renorm.sub he).sub (hi.small.const_mul (s z+1))).div_const (z-1)).congr ?_
  filter_upwards [hi.2.2.prod_right_ae] with p hp
  dsimp only [Pi.sub_apply]
  rw [inner_eq (A := A) (p := p) (z := z) hs hp]
  exact (div_eq_iff (sub_ne_zero.mpr hz)).mpr (by ring)

def kept (A : Piece X s v) (z : ℂ) :=
  A.J.indicator (fun p => interiorValue s A.g p z)

private theorem kept_eq (A : Piece X s v) (z : ℂ) :
    ∀ᵐ p ∂A.μ, (fun x => A.kept z (p,x)) =
      (Ioc (A.d p) v).indicator (fun x => interiorValue s A.g (p,x) z) := by
  filter_upwards [A.paths] with p hp
  funext x
  simp [kept,indicator,hp x]

private theorem kept_section (A : Piece X s v) (z : ℂ) :
    ∀ᵐ p ∂A.μ, (∫ x, A.kept z (p,x)) = A.sect z p := by
  filter_upwards [A.kept_eq z] with p hp
  rw [hp,integral_indicator measurableSet_Ioc]
  rfl

private theorem kept_pos
    (h : ∀ p ∈ A.J, ((A.I p).kernel z).im = 0 ∧ 0 < ((A.I p).kernel z).re)
    (p : X × ℝ) : ‖A.kept z p‖ = (A.kept z p).re := by
  by_cases hp : p ∈ A.J
  · obtain ⟨hi,hr⟩ := h p hp
    have he : (((A.I p).kernel z).re:ℂ) = (A.I p).kernel z :=
      Complex.ext rfl (by simp [hi])
    rw [kept,indicator_of_mem hp,A.inside p hp,norm_mul,Complex.norm_of_nonneg
      (A.positive_L _ hp),← he,Complex.norm_of_nonneg hr.le]
    simp [Complex.mul_re]
  · simp [kept,hp]

private theorem kept_integrable (hs : s 1 = -1) (hz : z ≠ 1)
    (hi : A.Left z) (he : Integrable (fun p => A.adjusted.F p z) A.μ)
    (h : ∀ p ∈ A.J, ((A.I p).kernel z).im = 0 ∧ 0 < ((A.I p).kernel z).re) :
    Integrable (A.kept z) (A.μ.prod volume) := by
  have hm : Measurable (A.kept z) := by
    apply Measurable.indicator _ A.measurable_J
    exact measurable_const.mul (Measurable.mul (by fun_prop) hi.1)
  have ha : ∀ᵐ p ∂A.μ, Integrable (fun x => A.kept z (p,x)) := by
    filter_upwards [hi.2.2.prod_right_ae,A.kept_eq z] with p hp hp'
    rw [hp']
    exact (inner (A := A) (p := p) (z := z) hp).integrable_indicator measurableSet_Ioc
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨ha,
    (sect_int hs hz hi he).re.congr ?_⟩
  filter_upwards [ha,A.kept_section z] with p hp hp'
  change (A.sect z p).re = ∫ x, ‖A.kept z (p,x)‖
  simp_rw [kept_pos h,← hp']
  exact (integral_re hp).symm

/-- The equality is arranged to take a secant in the retained edge term.
The discarded pieces have already been integrated into the analytic tail. -/
theorem split (hs : s 1 = -1) (hz : z ≠ 1)
    (hi : A.Left z) (he : Integrable (fun p => A.adjusted.F p z) A.μ)
    (h : ∀ p ∈ A.J, ((A.I p).kernel z).im = 0 ∧ 0 < ((A.I p).kernel z).re) :
    Integrable (fun p => (A.interior.retained p).kernel z) A.interior.weighted ∧
    (∫ p, (A.adjusted.retained p).kernel z ∂A.adjusted.weighted) +
      (z-1)*(∫ p, (A.interior.retained p).kernel z ∂A.interior.weighted) +
      A.tail z = A.total z := by
  have hk := kept_integrable hs hz hi he h
  have hi' : IntegrableOn (fun p => A.interior.F p z) A.interior.keep A.interior.μ :=
    (integrable_indicator_iff A.measurable_J).mp hk
  refine ⟨(A.interior.retained_iff z).mpr hi',?_⟩
  have he' : (∫ p, (A.interior.retained p).kernel z ∂A.interior.weighted) =
      ∫ p, A.sect z p ∂A.μ := by
    rw [part_integral,← integral_indicator A.interior.measurable]
    exact (integral_prod _ hk).trans (integral_congr_ae (A.kept_section z))
  have hj := sect_int hs hz hi he
  have hf : A.total z = (∫ p, A.adjusted.F p z ∂A.μ) + (z-1)*(∫ p, A.sect z p ∂A.μ) +
      (s z+1)*(∫ p, ∫ x in Ioc (0:ℝ) (A.d p), A.centered z p x ∂volume ∂A.μ) := by
    erw [← integral_const_mul,← integral_add he (hj.const_mul _),← integral_const_mul,
      ← integral_add (he.add (hj.const_mul _)) (hi.small.const_mul _)]
    apply integral_congr_ae
    filter_upwards [hi.2.2.prod_right_ae] with p hp
    exact inner_eq (A := A) (z := z) (p := p) hs hp
  erw [he',hf,← A.adjusted.split he,tail]
  ring

variable {r b M δ P₀ : ℝ}

private theorem forward (h : Cutoffs 1 r b M δ P₀)
    (ha : A.Valid r b M δ P₀) :
    ∀ᶠ t : ℝ in 𝓝[<] 1,
      (∀ p ∈ A.B, ‖(A.E p).kernel t‖ ≤ ‖(A.E p).kernel 1‖) ∧
      (∀ p ∈ A.J, ((A.I p).kernel t).im = 0 ∧ 0 < ((A.I p).kernel t).re) := by
  obtain ⟨d,β,H,hd,hβ,hc⟩ := h.control
  filter_upwards [Ioo_mem_nhdsLT (sub_lt_self (1:ℝ) hd)] with t ht
  constructor
  · intro p hp
    obtain ⟨_,_,hu⟩ := hc _ (ha.2.2.1 p hp)
    simpa only [Complex.ofReal_one] using (kernel_growth hu hβ ht).2
  · intro p hp
    obtain ⟨_,_,hu⟩ := hc _ (ha.2.2.2 p hp)
    apply hu.real_pos
    rw [mem_closedBall,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr ht.2.le)]
    linarith [ht.1]

private theorem adjusted_integrable (hi : A.Left z)
    (h₀ : Integrable (fun p => (A.plain.retained p).kernel 1) A.plain.weighted)
    (hq : ∀ p ∈ A.B, ‖(A.E p).kernel z‖ ≤ ‖(A.E p).kernel 1‖) :
    Integrable (fun p => A.adjusted.F p z) A.μ := by
  have hm : Measurable (fun p => A.adjusted.F p z) := by
    have hd := A.measurable_d
    exact Measurable.mul (by fun_prop)
      (hi.1.comp (measurable_id.prodMk (measurable_const (a := (0:ℝ)))))
  have h₁ : IntegrableOn (fun p => A.adjusted.F p z) A.B A.μ := by
    have hh : Integrable (fun p => A.g p 1 0) (A.μ.restrict A.B) :=
      (A.plain.retained_iff 1).mp h₀
    refine hh.mono hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem A.measurable_B] with p hp
    change ‖(A.d p:ℂ)^(s z+1) * A.g p z 0‖ ≤ ‖A.g p 1 0‖
    rw [A.edge p hp,A.raw p hp,A.agree p hp,norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left (hq p hp) (norm_nonneg _)
  have h₂ : IntegrableOn (fun p => A.adjusted.F p z) A.Bᶜ A.μ := by
    refine (hi.2.1.const_mul ((v:ℂ)^(s z+1))).integrableOn.congr_fun ?_ A.measurable_B.compl
    intro p hp
    change _ = (A.d p:ℂ)^(s z+1) * A.g p z 0
    rw [A.outside p hp]
  have h := integrableOn_union.mpr ⟨h₁,h₂⟩
  rwa [union_compl_self,integrableOn_univ] at h

/-- Integrable representation to the left of scale one. -/
theorem split_left (hs : s 1 = -1) (h : Cutoffs 1 r b M δ P₀)
    (ha : A.Valid r b M δ P₀)
    (h₀ : Integrable (fun p => (A.plain.retained p).kernel 1) A.plain.weighted) :
    ∀ᶠ t : ℝ in 𝓝[<] 1,
      Integrable (fun p => (A.adjusted.retained p).kernel t) A.adjusted.weighted ∧
      Integrable (fun p => (A.interior.retained p).kernel t) A.interior.weighted ∧
      (∫ p, (A.adjusted.retained p).kernel t ∂A.adjusted.weighted) +
        ((t:ℂ)-1)*(∫ p, (A.interior.retained p).kernel t ∂A.interior.weighted) +
        A.tail t = A.total t := by
  filter_upwards [ha.1.left,forward h ha,self_mem_nhdsWithin] with t ht hq hl
  have hn : (t:ℂ) ≠ 1 := by
    rw [← Complex.ofReal_one]
    exact Complex.ofReal_injective.ne (show t < 1 from hl).ne
  have he := adjusted_integrable (A := A) (z := t) ht h₀ hq.1
  exact ⟨(A.adjusted.retained_iff t).mpr he.integrableOn,split hs hn ht he hq.2⟩

end CLRT.Critical.Piece
