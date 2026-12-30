module

public import CLRT.Known

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
namespace CLRT
open Conditional (gaussian gaussian_ac)

/-- The parameter space in `cor:infinity`, with unit length imposed on u. -/
abbrev Signal (k : ℕ) := ℝ × ℝ × {u : Fin k → ℝ // colSq u = 1}

variable {k : ℕ}

def signalLaw (θ : Signal k) : Measure (Columns k) :=
  columnsLaw (θ.1 • θ.2.2.val) (θ.2.1 • θ.2.2.val)

instance (θ : Signal k) : IsProbabilityMeasure (signalLaw θ) := by
  unfold signalLaw
  infer_instance

theorem signalPower_measurable (ψ : Test (Columns k)) :
    Measurable (power signalLaw ψ) := by
  let shift (θ : Signal k) (p : Columns k) : Columns k :=
    (θ.1 • θ.2.2.val + p.1, θ.2.1 • θ.2.2.val + p.2)
  have hm : Measurable (Function.uncurry shift) := by unfold Function.uncurry shift; fun_prop
  have he (θ : Signal k) : signalLaw θ = (columnsLaw 0 0).map (shift θ) := by
    unfold signalLaw columnsLaw
    rw [← shifted_gaussian (θ.1 • θ.2.2.val), ← shifted_gaussian (θ.2.1 • θ.2.2.val)]
    exact Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)
  have hp : power signalLaw ψ =
      fun θ => ∫ p, ψ.reject (shift θ p) ∂columnsLaw 0 0 := by
    funext θ
    unfold power
    have hh : Measurable (shift θ) := hm.comp (measurable_const.prodMk measurable_id)
    rw [he θ, integral_map hh.aemeasurable ψ.measurable.aestronglyMeasurable]
  rw [hp]
  exact (ψ.measurable.comp hm).stronglyMeasurable.integral_prod_right'.measurable

variable {α ξ δ : ℝ} {φ ψ : Test Data}

theorem Improvement.tie (h : Improvement k α ξ φ ψ δ) (hs : CondSimilar α (asTest φ k))
    (θ : Signal k) (he : θ.1 = 0) :
    power signalLaw (asTest ψ k) θ = power signalLaw (asTest φ k) θ := by
  unfold power signalLaw
  rw [he, zero_smul]
  exact (condSimilar_null h.size _).trans (condSimilar_null hs _).symm

/-- `cor:infinity`. Arbitrary weights on the full signal space, including
the excluded structural line and the zero first stage. -/
theorem Improvement.weighted (h : Improvement k α ξ φ ψ δ) (hs : CondSimilar α (asTest φ k))
    (W : Measure (Signal k)) [IsProbabilityMeasure W] :
    wap W signalLaw (asTest φ k) ≤ wap W signalLaw (asTest ψ k) ∧
    (wap W signalLaw (asTest φ k) < wap W signalLaw (asTest ψ k) ↔
      0 < W {θ | θ.1 ≠ 0}) := by
  refine wap_comparison W signalLaw _ _ Prod.fst
    (signalPower_measurable _).aestronglyMeasurable
    (signalPower_measurable _).aestronglyMeasurable (h.tie hs) ?_
  intro θ ha
  exact sub_pos.mp ((gainFloor_pos h.positive ha θ.2.1).trans_le
    (h.gain _ _ _ θ.2.2.property ha))

/-- `cor:infinity`. The quantitative inequality for any fixed radius. -/
theorem Improvement.sphere (h : Improvement k α ξ φ ψ δ) (hs : CondSimilar α (asTest φ k))
    (W : Measure (Signal k)) [IsProbabilityMeasure W] {R : ℝ}
    (hr : ∀ᵐ θ ∂W, θ.1 ^ 2 + θ.2.1 ^ 2 = R ^ 2) (hw : 0 < W {θ | θ.1 ≠ 0}) :
    0 < δ * Real.exp (-(R ^ 2) / 2) * (∫ θ, θ.1 ^ 2 ∂W) ∧
    δ * Real.exp (-(R ^ 2) / 2) * (∫ θ, θ.1 ^ 2 ∂W) ≤
      wap W signalLaw (asTest ψ k) - wap W signalLaw (asTest φ k) :=
  wap_on_sphere W signalLaw _ _ Prod.fst (fun θ => θ.2.1) h.positive
    (signalPower_measurable _).aestronglyMeasurable
    (signalPower_measurable _).aestronglyMeasurable measurable_fst hr hw (h.tie hs)
    (fun θ ha => h.gain _ _ _ θ.2.2.property ha)

/-- `cor:infinity`. With any nonempty instrument space the improving
rule is distinct under the central law in the sense used in the paper. -/
theorem Improvement.distinct (h : Improvement k α ξ φ ψ δ)
    (hs : CondSimilar α (asTest φ k)) (hb : φ.Binary) (j : Fin k) :
    0 < ∫ p, (asTest φ k).reject p * (1 - (asTest ψ k).reject p) ∂columnsLaw 0 0 := by
  let u : Fin k → ℝ := Pi.single j 1
  have hu : colSq u = 1 := by simp [u, colSq, Pi.single_apply, ite_pow]
  let P := columnsLaw ((1 : ℝ) • u) ((0 : ℝ) • u)
  have hac : P ≪ columnsLaw 0 0 := (gaussian_ac _ _).prod (gaussian_ac _ _)
  refine distinct_of_strict_gain (asTest ψ k) (asTest φ k) _ P hac
    (fun p => h.binary (statistic p)) (fun p => hb (statistic p))
    ((condSimilar_null h.size 0).trans (condSimilar_null hs 0).symm) ?_
  exact sub_pos.mp ((gainFloor_pos h.positive one_ne_zero 0).trans_le
    (h.gain 1 0 u hu one_ne_zero))

/-- `cor:infinity`. The competitor is fixed before the family of weights,
and its weak WAP advantage alone rules out eventual strict superiority. -/
theorem Improvement.no_eventual (h : Improvement k α ξ φ ψ δ)
    (hs : CondSimilar α (asTest φ k)) (W : ℝ → Measure (Signal k))
    [∀ R, IsProbabilityMeasure (W R)] :
    ¬ ∃ R₀ : ℝ, ∀ R ≥ R₀,
      wap (W R) signalLaw (asTest ψ k) < wap (W R) signalLaw (asTest φ k) :=
  no_eventual_order signalLaw _ _ W (fun R _ => (h.weighted hs (W R)).1)

end CLRT
