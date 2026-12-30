module

public import CLRT.ABCLagProfile
public import CLRT.AngularLagDomain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Analyticity and uniform bounds for the normalized lag integrals in `eq:ABC`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology CLRT.Volterra
namespace CLRT.ABC.Lag

variable {V U : Set ℂ} {s F : ℂ → ℂ} {w : ℂ → ℕ → ℝ → ℂ}
  {c L ν ε D v x : ℝ} {f G : ℂ → ℂ} {R : ℂ → ℝ → ℂ}

theorem Profile.data_lag (hh : Profile D f G R) (h : LagBranch V s c L)
    (hw : Solution V F s w c D ν ε) (hd : 0 < D) (hν : 0 < ν)
    (hv : 0 < v) (he : v*(1+Real.exp ε)<1)
    (hr : V ⊆ region D) (hk : IsCompact U) (hi : U ⊆ V) :
    Data (U ×ˢ Icc (0:ℝ) v) D (fun p => exponent ν p.1)
      (fun t => A s w t.1.1 t.2 t.1.2 * G (t.1.1-t.2)) (fun t => R t.1.1 t.2) := by
  refine ⟨hk.prod isCompact_Icc,hd,(analytic_exponent ν univ).continuousOn.comp continuousOn_fst
    (mapsTo_univ _ _),fun _ hp => exponent_pos hν (hd.trans (hr (hi hp.1)).1),?_,?_,?_⟩
  · exact ((LagBranch.A_continuous h hw hv he).comp
      (s := (U ×ˢ Icc (0:ℝ) v) ×ˢ Icc (0:ℝ) D)
      (f := fun t : (ℂ × ℝ) × ℝ => ((t.1.1,t.2),t.1.2)) (by fun_prop)
      (fun _ ht => ⟨⟨hi ht.1.1,ht.2⟩,ht.1.2⟩)).mul (hh.prefactor.continuousOn.comp
        (f := fun t : (ℂ × ℝ) × ℝ => t.1.1-t.2) (by fun_prop)
        (fun _ ht => lag_shift (hr (hi ht.1.1)).1 ht.2))
  · exact hh.rate.comp (f := fun t : (ℂ × ℝ) × ℝ => (t.1.1,t.2)) (by fun_prop)
      (fun _ ht => ⟨hr (hi ht.1.1),ht.2⟩)
  · exact fun _ ht => hh.decay _ (hr (hi ht.1.1)) _ ht.2

theorem Profile.data (hh : Profile D f G R) (h : Branch V s c L)
    (hw : Solution V F s w c D ν ε) (hd : 0 < D) (hν : 0 < ν)
    (hv : 0 < v) (he : v*(1+Real.exp ε)<1)
    (hr : V ⊆ region D) (hk : IsCompact U) (hi : U ⊆ V) :
    Data (U ×ˢ Icc (0:ℝ) v) D (fun p => exponent ν p.1)
      (fun t => A s w t.1.1 t.2 t.1.2 * G (t.1.1-t.2)) (fun t => R t.1.1 t.2) :=
  Profile.data_lag hh (Or.inl h) hw hd hν hv he hr hk hi

theorem Profile.strip_analytic_lag (hh : Profile D f G R) (h : LagBranch V s c L)
    (hw : Solution V F s w c D ν ε) (hd : 0 < D) (hν : 0 < ν)
    (hv : 0 < v) (he : v*(1+Real.exp ε)<1) (hr : V ⊆ region D)
    {P : ℝ} (hP : 0 < P) (hx : x ∈ Icc (0:ℝ) v) :
    AnalyticOnNhd ℂ (strip f (fun z => lag s w ν D f G z P x) ν P) V := by
  have hK := lag_analytic_lag h hw hd hν hv he (fun _ hz => (hr hz).1) hh.phase hh.prefactor P hx
  intro z hz
  have hf := hh.phase z (hd.trans (hr hz).1)
  exact (((hf.neg.mul analyticAt_const).cexp).mul (analyticAt_const.cpow (analytic_exponent ν V z hz)
    (Complex.ofReal_mem_slitPlane.mpr hP))).mul (hK z hz)

theorem Profile.strip_analytic (hh : Profile D f G R) (h : Branch V s c L)
    (hw : Solution V F s w c D ν ε) (hd : 0 < D) (hν : 0 < ν)
    (hv : 0 < v) (he : v*(1+Real.exp ε)<1) (hr : V ⊆ region D)
    {P : ℝ} (hP : 0 < P) (hx : x ∈ Icc (0:ℝ) v) :
    AnalyticOnNhd ℂ (strip f (fun z => lag s w ν D f G z P x) ν P) V :=
  Profile.strip_analytic_lag hh (Or.inl h) hw hd hν hv he hr hP hx

/-- Uniform large-argument expansion in terms of the leading integral,
on compact scale sets and the closed interval of angles. -/
theorem Profile.uniform (hh : Profile D f G R) (h : Branch V s c L)
    (hw : Solution V F s w c D ν ε) (hd : 0 < D) (hν : 0 < ν)
    (hv : 0 < v) (he : v*(1+Real.exp ε)<1)
    (hr : V ⊆ region D) (hk : IsCompact U) (hi : U ⊆ V)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ P : ℝ in atTop, ∀ z ∈ U, ∀ x ∈ Icc (0:ℝ) v,
      ‖strip f (fun y => lag s w ν D f G y P x) ν P z -
        leading (exponent ν z) (A s w z 0 x * G z) (R z 0)‖ ≤ η := by
  filter_upwards [(hh.data h hw hd hν hv he hr hk hi).uniform hη] with P hP
  intro z hz x hx
  rw [hh.strip_core (hr (hi hz)) hd]
  simpa only [Complex.ofReal_zero,sub_zero] using hP (z,x) ⟨hz,hx⟩

/-- The uniform bounds for either phase and for every angle including
zero. The real leading factor is strictly positive by the zeroth
Volterra weight, and the gamma integral is strictly positive. -/
theorem Profile.regular_lag (hh : Profile D f G R) (h : LagBranch V s c L)
    (hw : Solution V F s w c D ν ε) (hd : 0 < D) (hν : 0 < ν)
    (hv : 0 < v) (he : v*(1+Real.exp ε)<1)
    (hr : V ⊆ region D) (hk : IsCompact U) (hi : U ⊆ V) :
    ∃ b M : ℝ, 0 < b ∧ 0 < M ∧ ∀ᶠ P : ℝ in atTop, ∀ x ∈ Icc (0:ℝ) v,
      LagRegular U (strip f (fun z => lag s w ν D f G z P x) ν P) b M := by
  have ha := hh.data_lag h hw hd hν hv he hr hk hi
  obtain ⟨M,hM,hm⟩ := ha.upper
  let W := U ∩ {z : ℂ | z.im = 0}
  have hW : IsCompact W := hk.inter_right (isClosed_eq Complex.continuous_im continuous_const)
  have h₀ (z : ℂ) (hz : z ∈ W) (x : ℝ) (hx : x ∈ Icc (0:ℝ) v) :
      0 < (A s w z 0 x * G (z-(0:ℝ))).re ∧ (exponent ν z).im = 0 ∧ (R z 0).im = 0 := by
    have hz' : (↑z.re:ℂ) = z := Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr hz.2)
    have htz : (↑z.re:ℂ) ∈ V := hz'.symm ▸ hi hz.1
    have htz' := hr htz
    rw [Complex.ofReal_zero,sub_zero,← hz']
    obtain ⟨hgp,hgi⟩ := hh.positive z.re (hd.trans (hr (hi hz.1)).1)
    rw [Complex.mul_re,hgi,mul_zero,sub_zero]
    exact ⟨mul_pos ((sub_pos.mpr (Kummer.amplitude_radius hv he)).trans_le
      (LagBranch.A_zero_lower h hw hv he htz hx)) hgp,exponent_real _ _,
      hh.real _ htz' _ (left_mem_Icc.mpr hd.le)⟩
  obtain ⟨b,hb,hb'⟩ := ha.lower (hW.prod isCompact_Icc)
    (Set.prod_mono inter_subset_left Subset.rfl) (fun _ hp => h₀ _ hp.1 _ hp.2)
  refine ⟨b,M,hb,hM,?_⟩
  filter_upwards [hb',eventually_gt_atTop 0] with P hP' hP
  intro x hx
  refine ⟨(hh.strip_analytic_lag h hw hd hν hv he hr hP hx).mono hi,?_,
    fun _ ht => hh.strip_real_lag h hw hd hv he (hi ht) (hr (hi ht)) hP hx,?_⟩
  · intro z hz
    rw [hh.strip_core (hr (hi hz)) hd]
    exact hm P hP (z,x) ⟨hz,hx⟩
  · intro t ht
    rw [hh.strip_core (hr (hi ht)) hd]
    exact hP' (t,x) ⟨⟨ht,rfl⟩,hx⟩

theorem Profile.regular (hh : Profile D f G R) (h : Branch V s c L)
    (hw : Solution V F s w c D ν ε) (hd : 0 < D) (hν : 0 < ν)
    (hv : 0 < v) (he : v*(1+Real.exp ε)<1)
    (hr : V ⊆ region D) (hk : IsCompact U) (hi : U ⊆ V) :
    ∃ b M : ℝ, 0 < b ∧ 0 < M ∧ ∀ᶠ P : ℝ in atTop, ∀ x ∈ Icc (0:ℝ) v,
      LagRegular U (strip f (fun z => lag s w ν D f G z P x) ν P) b M :=
  Profile.regular_lag hh (Or.inl h) hw hd hν hv he hr hk hi

end CLRT.ABC.Lag
