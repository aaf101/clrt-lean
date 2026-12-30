module

public import CLRT.CriticalSplit
import Mathlib.Tactic.FunProp

/-!
# The three retained kernels for each side of `eq:ABC`

The endpoint has the same positive base measure before and after its
angular factor is inserted. The interior has one extra coordinate.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology CLRT.ABC CLRT.Singularity
namespace CLRT.Critical

variable {X : Type} [MeasurableSpace X] {s : ℂ → ℂ} {v : ℝ}

def interiorValue (s : ℂ → ℂ) (g : X → ℂ → ℝ → ℂ) (p : X × ℝ) (z : ℂ) :=
  dslope s 1 z * ((p.2:ℂ)^(s z) * g p.1 z p.2)

/-- A single angular summand. The set of paths used for the interior
may exclude an exceptional set of base points of measure zero. -/
structure Piece (X : Type) [MeasurableSpace X] (s : ℂ → ℂ) (v : ℝ) where
  μ : Measure X
  finite : SFinite μ
  g : X → ℂ → ℝ → ℂ
  d : X → ℝ
  B : Set X
  J : Set (X × ℝ)
  cut : ∀ p, d p ∈ Ioc 0 v
  outside : ∀ p ∈ Bᶜ, d p = v
  measurable_d : Measurable d
  measurable_B : MeasurableSet B
  measurable_J : MeasurableSet J
  paths : ∀ᵐ p ∂μ, ∀ x, (p,x) ∈ J ↔ x ∈ Ioc (d p) v
  W : X → ℝ
  L : X × ℝ → ℝ
  measurable_W : Measurable W
  measurable_L : Measurable L
  positive_W : ∀ p ∈ B, 0 ≤ W p
  positive_L : ∀ p ∈ J, 0 ≤ L p
  O : X → Term
  E : X → Term
  I : X × ℝ → Term
  raw : ∀ p ∈ B, ∀ z, g p z 0 = (W p:ℂ) * (O p).kernel z
  edge : ∀ p ∈ B, ∀ z, (d p:ℂ)^(s z+1) * g p z 0 = (W p:ℂ) * (E p).kernel z
  inside : ∀ p ∈ J, ∀ z, interiorValue s g p z = (L p:ℂ) * (I p).kernel z
  agree : ∀ p ∈ B, (O p).kernel 1 = (E p).kernel 1

namespace Piece

variable (A : Piece X s v)

instance : SFinite A.μ := A.finite

def plain : ABC.Part X :=
  ⟨A.μ,fun p z => A.g p z 0,A.W,A.B,A.O,A.measurable_B,A.measurable_W,A.positive_W,A.raw⟩

def adjusted : ABC.Part X :=
  ⟨A.μ,fun p z => (A.d p:ℂ)^(s z+1) * A.g p z 0,A.W,A.B,A.E,
    A.measurable_B,A.measurable_W,A.positive_W,A.edge⟩

def interior : ABC.Part (X × ℝ) :=
  ⟨A.μ.prod volume,interiorValue s A.g,A.L,A.J,A.I,A.measurable_J,A.measurable_L,
    A.positive_L,A.inside⟩

instance : SFinite A.plain.weighted := by
  unfold ABC.Part.weighted plain
  dsimp only
  infer_instance

instance : SFinite A.adjusted.weighted := by
  change SFinite A.plain.weighted
  infer_instance

def centered (z : ℂ) (p : X) (x : ℝ) :=
  (x:ℂ)^(s z) * (A.g p z x - A.g p z 0)

def total (z : ℂ) := ∫ p, renorm (s z) v (A.g p z) ∂A.μ

def tail (z : ℂ) :=
  A.adjusted.discarded z + (s z+1) * ∫ p, ∫ x in Ioc (0:ℝ) (A.d p), A.centered z p x ∂volume ∂A.μ

def Valid (r b M δ P₀ : ℝ) : Prop :=
  Estimates A.μ A.g s v A.d A.B ∧
  (∀ p ∈ A.B, (A.O p).Regular 1 r b M δ P₀) ∧
  (∀ p ∈ A.B, (A.E p).Regular 1 r b M δ P₀) ∧
  ∀ p ∈ A.J, (A.I p).Regular 1 r b M δ P₀

theorem part_integral {Y : Type} [MeasurableSpace Y] (P : ABC.Part Y) (z : ℂ) :
    (∫ p, (P.retained p).kernel z ∂P.weighted) = ∫ p in P.keep, P.F p z ∂P.μ := by
  have hm : Measurable (fun p : P.keep => P.W p) := P.weight.comp measurable_subtypeVal
  rw [ABC.Part.weighted,integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),← integral_subtype_comap P.measurable]
  exact integral_congr_ae (ae_of_all _ fun p => by
    dsimp only
    rw [P.formula _ p.property,ENNReal.toReal_ofReal (P.positive _ p.property),Complex.real_smul]
    rfl)

theorem adjusted_discarded (z : ℂ) :
    A.adjusted.discarded z = (v:ℂ)^(s z+1) * A.plain.discarded z := by
  change (∫ p in A.Bᶜ, (A.d p:ℂ)^(s z+1)*A.g p z 0 ∂A.μ) =
    (v:ℂ)^(s z+1) * ∫ p in A.Bᶜ, A.g p z 0 ∂A.μ
  rw [← integral_const_mul]
  exact setIntegral_congr_fun A.measurable_B.compl
    (fun p hp => by rw [A.outside p hp])

theorem analytic_tail (hs : AnalyticAt ℂ s 1) (he : Estimates A.μ A.g s v A.d A.B) :
    AnalyticAt ℂ A.tail 1 := by
  have ha : AnalyticAt ℂ A.adjusted.discarded 1 := by
    refine he.outer.congr (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [A.adjusted_discarded,integral_const_mul]
    rfl
  exact ha.add ((hs.add analyticAt_const).mul he.small)

theorem limit_discarded (hv : 0 < v) (hs : AnalyticAt ℂ s 1) (hs' : s 1 = -1)
    (he : Estimates A.μ A.g s v A.d A.B) :
    Tendsto (fun t : ℝ => A.plain.discarded t) (𝓝[<] 1) (𝓝 (A.tail 1)) := by
  have hp : ContinuousAt (fun z => (v:ℂ)^(s z+1)) 1 :=
    (analyticAt_const.cpow (hs.add analyticAt_const)
      (Complex.ofReal_mem_slitPlane.mpr hv)).continuousAt
  have ha : ContinuousAt A.plain.discarded 1 := by
    have hk := he.outer.continuousAt.div hp (by simp [hs'])
    refine hk.congr (Eventually.of_forall fun z => ?_)
    simp only [Pi.div_apply,integral_const_mul]
    exact mul_div_cancel_left₀ _ (Complex.cpow_ne_zero_iff.mpr
      (Or.inl (Complex.ofReal_ne_zero.mpr hv.ne')))
  have h₀ : A.tail 1 = A.plain.discarded 1 := by simp [tail,hs',A.adjusted_discarded]
  rw [h₀]
  exact (ha.tendsto.comp (by simpa using (Complex.continuous_ofReal.tendsto 1) :
    Tendsto Complex.ofReal (𝓝 1) (𝓝 1))).mono_left nhdsWithin_le_nhds

def angular (z : ℂ) (x : ℝ) := ∫ p, A.g p z x ∂A.μ

def Left (z : ℂ) : Prop :=
  Measurable (fun p : X × ℝ => A.g p.1 z p.2) ∧
  Integrable (fun p => A.g p z 0) A.μ ∧
  Integrable (Function.uncurry (A.centered z)) (A.μ.prod (volume.restrict (Ioc (0:ℝ) v)))

variable {A} {z : ℂ}

theorem Left.total (hi : A.Left z) :
    A.total z = renorm (s z) v (A.angular z) ∧
    IntegrableOn (fun x : ℝ => (x:ℂ)^(s z) * (A.angular z x - A.angular z 0)) (Ioc 0 v) := by
  have h := hi.2.2
  have he : (fun x => ∫ p, A.centered z p x ∂A.μ) =ᵐ[volume.restrict (Ioc (0:ℝ) v)]
      (fun x : ℝ => (x:ℂ)^(s z) * (A.angular z x - A.angular z 0)) := by
    filter_upwards [h.prod_left_ae,ae_restrict_mem measurableSet_Ioc] with x hx hu
    have hn := Complex.cpow_ne_zero_iff.mpr
      (Or.inl (Complex.ofReal_ne_zero.mpr hu.1.ne') : (x:ℂ) ≠ 0 ∨ s z = 0)
    have hi' : Integrable (fun p => A.g p z x) A.μ := by
      have h₁ := hx.const_mul (((x:ℂ)^(s z))⁻¹)
      simpa only [Function.uncurry,centered,inv_mul_cancel_left₀ hn,
        Pi.add_def,sub_add_cancel] using h₁.add hi.2.1
    simp only [centered,integral_const_mul,integral_sub hi' hi.2.1,angular]
  refine ⟨?_,h.integral_prod_right.congr he⟩
  unfold Piece.total renorm
  have ha := h.integral_prod_left
  simp only [Function.uncurry,centered] at ha
  rw [integral_add (hi.2.1.const_mul _) (ha.const_mul _),
    integral_const_mul,integral_const_mul]
  have hswap := (integral_prod _ h).symm.trans (integral_prod_symm _ h)
  exact congrArg (fun y => (v:ℂ)^(s z+1) * A.angular z 0 + (s z+1)*y)
    (hswap.trans (integral_congr_ae he))

theorem Left.small (hi : A.Left z) :
    Integrable (fun p => ∫ x in Ioc (0:ℝ) (A.d p), A.centered z p x ∂volume) A.μ := by
  let K := {p : X × ℝ | p.2 ≤ A.d p.1}
  have hk : MeasurableSet K := measurableSet_le measurable_snd (A.measurable_d.comp measurable_fst)
  refine (hi.2.2.indicator hk).integral_prod_left.congr (ae_of_all _ fun p => ?_)
  have h₁ : Ioc (0:ℝ) (A.d p) ⊆ Ioc 0 v := Ioc_subset_Ioc_right (A.cut p).2
  change (∫ x in Ioc (0:ℝ) v, K.indicator (Function.uncurry (A.centered z)) (p,x)) =
    ∫ x in Ioc (0:ℝ) (A.d p), A.centered z p x
  have he : (fun x => K.indicator (Function.uncurry (A.centered z)) (p,x)) =
      (Iic (A.d p)).indicator (A.centered z p) := by
    ext x
    simp [K,indicator,Function.uncurry]
  rw [he,integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,
    show Iic (A.d p) ∩ Ioc 0 v = Ioc 0 (A.d p) from Set.ext fun _ =>
      ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h₁ h⟩⟩]

end Piece
end CLRT.Critical
