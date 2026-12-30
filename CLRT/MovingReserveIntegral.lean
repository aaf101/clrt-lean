module

public import CLRT.MovingReserveRule
public import CLRT.ReserveTail
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integrating the gains from paired observations for the moving invariant comparison in `sec:angular`. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace CLRT.MovingReserve
open Swap
open Reserve (ydLaw K K_sandwich K_measurable)

variable {n k : ℕ} {a r y d b t H η z D Q v : ℝ}

variable {α ε L q δ c C B : ℝ}

variable {p u : ℝ × ℝ}

section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {A R : Set X} {g : X → ℝ}

private theorem transfer_bound (ha : MeasurableSet A) (hr : MeasurableSet R)
    (hia : IntegrableOn g A μ) (hir : IntegrableOn g R μ)
    (hm : 0 < μ.real A) (he : μ.real R = μ.real A)
    {D : ℝ} (hf : ∀ p ∈ R, ∀ u ∈ A, D ≤ g u - g p) :
    μ.real A * D ≤ (∫ p in A, g p ∂μ) - (∫ p in R, g p ∂μ) := by
  have h₁ (p : X) (hp : p ∈ R) : μ.real A * g p ≤ (∫ u in A, g u ∂μ) - μ.real A * D := by
    have hb := setIntegral_mono_on (f:=fun _ => D+g p) (integrableOn_const (measure_ne_top _ _))
      hia ha (fun u hu => le_sub_iff_add_le.mp (hf p hp u hu))
    rw [setIntegral_const,smul_eq_mul] at hb
    linarith
  have h₂ := setIntegral_mono_on (hir.const_mul _) (integrableOn_const (measure_ne_top _ _)) hr h₁
  rw [integral_const_mul,setIntegral_const,smul_eq_mul,he] at h₂
  apply le_of_mul_le_mul_left _ hm
  linarith

omit [IsFiniteMeasure μ] in
private theorem strict_on {f g : X → ℝ} (ha : MeasurableSet A)
    (hi : IntegrableOn f A μ) (hj : IntegrableOn g A μ)
    (hm : 0 < μ.real A) (hf : ∀ p ∈ A, f p < g p) :
    (∫ p in A, f p ∂μ) < ∫ p in A, g p ∂μ := by
  rw [← sub_pos,← integral_sub hj hi]
  have hpos (p : X) (hp : p ∈ A) : 0 < g p-f p := sub_pos.mpr (hf p hp)
  have hn : 0 ≤ᵐ[μ.restrict A] fun p => g p - f p :=
    (ae_restrict_mem ha).mono (fun p hp => (hpos p hp).le)
  apply (setIntegral_pos_iff_support_of_nonneg_ae hn (hj.sub hi)).mpr
  have hs : A ⊆ Function.support (fun p => g p-f p) ∩ A := fun p hp => ⟨(hpos p hp).ne',hp⟩
  apply lt_of_lt_of_le _ (measure_mono hs)
  apply pos_of_ne_zero
  intro h
  simp [Measure.real_def,h] at hm

private theorem transfer_strict (ha : MeasurableSet A) (hr : MeasurableSet R)
    (hia : IntegrableOn g A μ) (hir : IntegrableOn g R μ)
    (hm : 0 < μ.real A) (he : μ.real R = μ.real A)
    (hf : ∀ p ∈ R, ∀ u ∈ A, g p < g u) :
    (∫ p in R, g p ∂μ) < ∫ p in A, g p ∂μ := by
  have h₁ (p : X) (hp : p ∈ R) : μ.real A * g p < ∫ u in A, g u ∂μ := by
    have hb := strict_on (f:=fun _ => g p) ha (integrableOn_const (measure_ne_top _ _))
      hia hm (hf p hp)
    rwa [setIntegral_const,smul_eq_mul] at hb
  have h₂ := strict_on hr (hir.const_mul _) (integrableOn_const (measure_ne_top _ _))
    (he.symm ▸ hm) h₁
  rw [integral_const_mul,setIntegral_const,smul_eq_mul,he] at h₂
  exact lt_of_mul_lt_mul_left h₂ hm.le

end


/-- The gain conditional on the norm t, with the factor exp(-a²/2)
left out for integration over the shifted first stage. -/
def conditional (n : ℕ) (α ε D L a b t : ℝ) :=
  (∫ p, change n α ε D L t p * Reserve.K n a (b*t) p.1 p.2 ∂ydLaw n) /
    sphereF (0:Fin (n+2)) ((b*t)^2)

theorem conditional_inactive (n : ℕ) (α ε D a b : ℝ) (ht : t < L) :
    conditional n α ε D L a b t = 0 := by simp [conditional,change,ht.not_ge]

def spanBound (C D t : ℝ) := Real.sqrt (2*C)+Real.sqrt (D*t+1)

theorem Matched.sandwich (h : Matched n α ε D c C B t) (hR : 1 ≤ D*t)
    (hB : 0 < B) (hε : 0 < ε) (hp : p ∈ removed n α ε D t ∪ added n α ε D t)
    (ha : 0 ≤ a) (r : ℝ) :
    let f := sphereF (0:Fin (n+2)) (r^2)
    Reserve.K n a r p.1 p.2 ∈ Icc f (f * (1+spanBound C D t^2*a^2*Real.exp (2*spanBound C D t*a))) := by
  intro f
  obtain ⟨hd,_,hy,_⟩ := h.support hR hB hε hp
  have hs := K_sandwich n ha r (zero_le_one.trans (hR.trans hd.1))
    (add_le_add (Real.sqrt_le_sqrt hy) (Real.sqrt_le_sqrt hd.2))
  exact hs

theorem Matched.kernel_integrable (h : Matched n α ε D c C B t) (hR : 1 ≤ D*t)
    (hB : 0 < B) (hε : 0 < ε) (ha : 0 ≤ a) (r : ℝ) {S : Set (ℝ × ℝ)}
    (hs : MeasurableSet S) (hu : S ⊆ removed n α ε D t ∪ added n α ε D t) :
    IntegrableOn (fun p => Reserve.K n a r p.1 p.2) S (ydLaw n) := by
  have hf := sphereF_pos (0:Fin (n+2)) (sq_nonneg r)
  refine Integrable.of_bound
    (((Reserve.K_measurable n a).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    (sphereF (0:Fin (n+2)) (r^2) * (1+spanBound C D t^2*a^2*Real.exp (2*spanBound C D t*a))) ?_
  filter_upwards [ae_restrict_mem hs] with p hp
  obtain ⟨h₁,h₂⟩ := h.sandwich hR hB hε (hu hp) ha r
  rw [Real.norm_of_nonneg (hf.le.trans h₁)]
  exact h₂

theorem Matched.formula (h : Matched n α ε D c C B t) (hα : α ∈ Ioo (0:ℝ) 1)
    (hR : 1 ≤ D*t) (hB : 0 < B) (hε : 0 < ε) (ha : 0 ≤ a) (b : ℝ) (ht : L ≤ t) :
    let g := fun p : ℝ × ℝ => Reserve.K n a (b*t) p.1 p.2
    conditional n α ε D L a b t =
      ((∫ p in added n α ε D t, g p ∂ydLaw n) -
        (∫ p in removed n α ε D t, g p ∂ydLaw n)) / sphereF (0:Fin (n+2)) ((b*t)^2) := by
  intro g
  have ha' := measurable_added n hα ε D t
  have hr' := measurable_removed n hα ε D t
  have hi := h.kernel_integrable hR hB hε ha (b*t) ha' subset_union_right
  have hj := h.kernel_integrable hR hB hε ha (b*t) hr' subset_union_left
  rw [conditional, ← integral_indicator ha', ← integral_indicator hr',
    ← integral_sub ((integrable_indicator_iff ha').mpr hi) ((integrable_indicator_iff hr').mpr hj)]
  apply congrArg (fun x => x / sphereF (0:Fin (n+2)) ((b*t)^2))
  apply integral_congr_ae
  refine ae_of_all _ fun p => ?_
  simp only [change,ite_eq_left ht,sub_mul,Set.indicator,Pi.one_apply]
  split_ifs <;> ring


theorem Matched.strict (h : Matched n α ε D c C B t) (hα : α ∈ Ioo (0:ℝ) 1)
    (hR : 1 ≤ D*t) (hB : 0 < B) (hε : 0 < ε) (ha : 0 ≤ a) (b : ℝ)
    (ht : L ≤ t) (ht' : 0 < t)
    (hf : ∀ p ∈ removed n α ε D t, ∀ u ∈ added n α ε D t, Reserve.K n a (b*t) p.1 p.2 <
      Reserve.K n a (b*t) u.1 u.2) : 0 < conditional n α ε D L a b t := by
  rw [h.formula hα hR hB hε ha b ht]
  obtain ⟨h₁,h₂⟩ := h.masses hα hR
  have ha' := measurable_added n hα ε D t
  have hr' := measurable_removed n hα ε D t
  have hi := h.kernel_integrable hR hB hε ha (b*t) ha' subset_union_right
  have hj := h.kernel_integrable hR hB hε ha (b*t) hr' subset_union_left
  have hm := lt_of_lt_of_eq (div_pos (mass_pos n hε hR) (sq_pos_of_pos ht')) h₁.symm
  exact div_pos (sub_pos.mpr (transfer_strict ha' hr' hi hj hm (h₂.trans h₁.symm) hf))
    (sphereF_pos _ (sq_nonneg _))

theorem Matched.lower (h : Matched n α ε D c C B t) (hα : α ∈ Ioo (0:ℝ) 1)
    (hR : 1 ≤ D*t) (hB : 0 < B) (hε : 0 < ε) (ha : 0 ≤ a) (b : ℝ)
    (ht : L ≤ t) (ht' : 0 < t)
    {W : ℝ} (hf : ∀ p ∈ removed n α ε D t, ∀ u ∈ added n α ε D t, W ≤ Reserve.K n a (b*t) u.1 u.2 -
      Reserve.K n a (b*t) p.1 p.2) :
    (ydLaw n).real (added n α ε D t) * W / sphereF (0:Fin (n+2)) ((b*t)^2) ≤
      conditional n α ε D L a b t := by
  rw [h.formula hα hR hB hε ha b ht]
  obtain ⟨h₁,h₂⟩ := h.masses hα hR
  have ha' := measurable_added n hα ε D t
  have hr' := measurable_removed n hα ε D t
  have hi := h.kernel_integrable hR hB hε ha (b*t) ha' subset_union_right
  have hj := h.kernel_integrable hR hB hε ha (b*t) hr' subset_union_left
  have hm := lt_of_lt_of_eq (div_pos (mass_pos n hε hR) (sq_pos_of_pos ht')) h₁.symm
  exact div_le_div_of_nonneg_right (transfer_bound ha' hr' hi hj hm (h₂.trans h₁.symm) hf)
    (sphereF_pos _ (sq_nonneg _)).le

theorem Matched.loss (h : Matched n α ε D c C B t) (hα : α ∈ Ioo (0:ℝ) 1)
    (hR : 1 ≤ D*t) (hB : 0 < B) (hε : 0 < ε) (ha : 0 ≤ a) (b : ℝ)
    (ht : L ≤ t) (ht' : 0 < t) :
    -(spanBound C D t^2*a^2*Real.exp (2*spanBound C D t*a)) ≤ conditional n α ε D L a b t := by
  let W := spanBound C D t^2*a^2*Real.exp (2*spanBound C D t*a)
  have hD : 0 ≤ W := mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (Real.exp_pos _).le
  have hf := sphereF_pos (0:Fin (n+2)) (sq_nonneg (b*t))
  refine le_trans ?_ (h.lower hα hR hB hε ha b ht ht'
    (W := -W * sphereF (0:Fin (n+2)) ((b*t)^2)) ?_)
  · rw [← mul_assoc, mul_div_cancel_right₀ _ hf.ne']
    simpa only [one_mul] using mul_le_mul_of_nonpos_right
      (show (ydLaw n).real (added n α ε D t) ≤ 1 by simp) (neg_nonpos.mpr hD)
  intro p hp u hu
  have hl := (h.sandwich hR hB hε (Or.inr hu) ha (b*t)).1
  have hr := (h.sandwich hR hB hε (Or.inl hp) ha (b*t)).2
  unfold W
  linarith only [hl,hr]

end CLRT.MovingReserve
