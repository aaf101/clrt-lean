module

public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Ring

/-!
Section 4 (`sec:dual`), from bounds for finitely supported probabilities
to a single test. Coordinates index alternatives and have the product
topology. No finite-dimensionality assumption is made on the test space.
-/

public section

namespace CLRT

open Set

section Orthant

variable {ι : Type*}

private lemma nonneg_on_rays (f : (ι → ℝ) →L[ℝ] ℝ) (b : ι → ℝ) (v : ℝ)
    (h : ∀ y ∈ Ici b, v < f y) (e : ι → ℝ) (he : 0 ≤ e) : 0 ≤ f e := by
  by_contra! hn
  let t := (v - f b) / f e
  have ht : 0 < t := div_pos_of_neg_of_neg (sub_neg.mpr (h b self_mem_Ici)) hn
  have hlt := h (b + t • e) (le_add_of_nonneg_right (smul_nonneg ht.le he))
  rw [map_add, map_smul, smul_eq_mul, show t * f e = v - f b from
    div_mul_cancel₀ _ hn.ne, add_sub_cancel] at hlt
  exact lt_irrefl _ hlt

variable [Fintype ι] [DecidableEq ι]

private lemma coordinates (f : (ι → ℝ) →L[ℝ] ℝ) (x : ι → ℝ) :
    ∑ i, f (Pi.single i 1) * x i = f x := by
  calc
    _ = ∑ i, f (Pi.single i (x i)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_comm, ← smul_eq_mul, ← map_smul, ← Pi.single_smul', smul_eq_mul, mul_one]
    _ = _ := by rw [← map_sum, Finset.univ_sum_single]

private lemma normalize_separator (f : (ι → ℝ) →L[ℝ] ℝ) (x b : ι → ℝ) (v : ℝ)
    (hx : f x < v) (hb : ∀ y ∈ Ici b, v < f y) :
    ∃ (p : ι → ℝ) (c : ℝ), (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ 0 < c ∧
      ∀ y, (∑ i, p i * y i) = c * f y := by
  let w : ι → ℝ := fun i => f (Pi.single i 1)
  have hw (i : ι) : 0 ≤ w i :=
    nonneg_on_rays f b v hb _ (Pi.single_nonneg.mpr zero_le_one)
  let m := ∑ i, w i
  have hm : 0 < m := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hw i) ?_
    intro h
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hw i).mp h.symm
    have hf (y : ι → ℝ) : f y = 0 := by
      rw [← coordinates f y]
      exact Finset.sum_eq_zero fun i hi => by rw [show f (Pi.single i 1) = 0 from hz i hi, zero_mul]
    exact (lt_irrefl (0 : ℝ)) (by
      have hlt := hx.trans (hb b self_mem_Ici)
      rwa [hf x, hf b] at hlt)
  refine ⟨fun i => m⁻¹ * w i, m⁻¹, fun i => mul_nonneg (inv_pos.mpr hm).le (hw i), ?_,
    inv_pos.mpr hm, ?_⟩
  · rw [← Finset.mul_sum]
    exact inv_mul_cancel₀ hm.ne'
  · intro y
    simp only [mul_assoc, ← Finset.mul_sum]
    exact congrArg (m⁻¹ * ·) (coordinates f y)

/-- Finite-list step of the proof of `thm:main` given `lem:positive`.
If every probability on the coordinates attains at least the weighted
target in supremum, a single feasible vector attains every target. -/
theorem finite_orthant_of_prior_bound {I : Type*} [Fintype I]
    (G : Set (I → ℝ)) (b : I → ℝ) (hne : G.Nonempty)
    (hcompact : IsCompact G) (hconvex : Convex ℝ G)
    (hprior : ∀ p : I → ℝ, (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
      (∑ i, p i * b i) ≤ sSup ((fun x => ∑ i, p i * x i) '' G)) :
    ∃ x ∈ G, b ≤ x := by
  classical
  change ∃ x ∈ G, x ∈ Ici b
  rw [← Set.not_disjoint_iff]
  intro hdisj
  obtain ⟨f, u, v, hu, huv, hv⟩ := geometric_hahn_banach_compact_closed
    hconvex hcompact (convex_Ici b) isClosed_Ici hdisj
  obtain ⟨x, hx⟩ := hne
  obtain ⟨p, c, hp, hp1, hc, hrepr⟩ := normalize_separator f x b v ((hu x hx).trans huv) hv
  have hlower := hprior p hp hp1
  rw [hrepr b] at hlower
  have hupper : sSup ((fun y => ∑ i, p i * y i) '' G) ≤ c * u := by
    refine csSup_le ((show G.Nonempty from ⟨x, hx⟩).image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    change (∑ i, p i * y i) ≤ c * u
    rw [hrepr y]
    exact mul_le_mul_of_nonneg_left (hu y hy).le hc.le
  exact (not_lt_of_ge (hlower.trans hupper))
    (mul_lt_mul_of_pos_left (huv.trans (hv b self_mem_Ici)) hc)

end Orthant

section Product

variable {Θ X : Type*}

private lemma finite_projection (G : Set (Θ → ℝ)) (b : Θ → ℝ) (hne : G.Nonempty)
    (hcompact : IsCompact G) (hconvex : Convex ℝ G)
    (s : Finset Θ)
    (hprior : ∀ p : s → ℝ, (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
      (∑ i, p i * b i) ≤ sSup ((fun x : Θ → ℝ => ∑ i, p i * x i) '' G)) :
    ∃ x ∈ G, ∀ i ∈ s, b i ≤ x i := by
  let proj : (Θ → ℝ) →ₗ[ℝ] (s → ℝ) := LinearMap.pi (fun i => LinearMap.proj i.val)
  have hproj : Continuous proj := continuous_pi fun i => continuous_apply i.val
  have hp : ∀ p : s → ℝ, (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
      (∑ i, p i * b i) ≤ sSup ((fun y : s → ℝ => ∑ i, p i * y i) '' (proj '' G)) := by
    intro p hp hp1
    rw [image_image]
    exact hprior p hp hp1
  obtain ⟨_, ⟨x, hx, rfl⟩, hb⟩ := finite_orthant_of_prior_bound (proj '' G) (fun i => b i)
    (hne.image _) (hcompact.image hproj) (hconvex.linear_image proj) hp
  exact ⟨x, hx, fun i hi => hb ⟨i, hi⟩⟩

/-- Compactness step of `sec:dual` in the proof of `thm:main`. Given a
nonempty compact convex set of attainable gain vectors in the product
topology, bounds for all finitely supported priors yield a common rule,
even when the alternative space is uncountable. -/
theorem common_rule_of_prior_bound (A : Set X) (g : X → Θ → ℝ) (b : Θ → ℝ)
    (hne : A.Nonempty) (hcompact : IsCompact (g '' A)) (hconvex : Convex ℝ (g '' A))
    (hprior : ∀ (s : Finset Θ) (p : s → ℝ), (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
      (∑ i, p i * b i) ≤ sSup ((fun x => ∑ i, p i * g x i) '' A)) :
    ∃ x ∈ A, ∀ i, b i ≤ g x i := by
  let C (i : Θ) : Set (Θ → ℝ) := {y | b i ≤ y i}
  have closed (i : Θ) : IsClosed (C i) := isClosed_le continuous_const (continuous_apply i)
  have finite (s : Finset Θ) : ((g '' A) ∩ ⋂ i ∈ s, C i).Nonempty := by
    have hprior' : ∀ p : s → ℝ, (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
        (∑ i, p i * b i) ≤ sSup ((fun y : Θ → ℝ => ∑ i, p i * y i) '' (g '' A)) := by
      intro p hp hp1
      rw [image_image]
      exact hprior s p hp hp1
    obtain ⟨y, hy, hbound⟩ := finite_projection (g '' A) b (hne.image _) hcompact hconvex s hprior'
    exact ⟨y, hy, mem_iInter.mpr fun i => mem_iInter.mpr fun hi => hbound i hi⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, hbound⟩ := hcompact.inter_iInter_nonempty C closed finite
  exact ⟨x, hx, fun i => mem_iInter.mp hbound i⟩

end Product

/-- The finite priors of `eq:objective`. Zero weights are allowed in the
chosen finite indexing set. Its elements are distinct alternatives. -/
structure FinitePrior (Θ : Type*) where
  indices : Finset Θ
  weight : indices → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  total : ∑ i, weight i = 1

section Dual

variable {Θ X : Type*}

/-- The supremum H of the weighted average rescaled gains in `eq:objective`.
The input `g` denotes those gains, before averaging with respect to the prior. -/
noncomputable def dualObjective (A : Set X) (g : X → Θ → ℝ) (μ : FinitePrior Θ) : ℝ :=
  sSup ((fun x => ∑ i, μ.weight i * g x i) '' A)

/-- The normalizer Z in `lem:positive`, written for arbitrary positive weights
`w`. The tilt in `sec:dual` takes `w i = exp (τ * (a i ^ 2 + b i ^ 2) / 2)`. -/
@[expose] noncomputable def tiltNormalizer (w : Θ → ℝ) (μ : FinitePrior Θ) : ℝ :=
  ∑ i, μ.weight i * w i

private lemma normalizer_pos (w : Θ → ℝ) (hw : ∀ i, 0 < w i) (μ : FinitePrior Θ) :
    0 < tiltNormalizer w μ := by
  obtain ⟨i, hi, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero (μ.total.trans_ne one_ne_zero)
  exact Finset.sum_pos' (fun j _ => mul_nonneg (μ.nonneg j) (hw j).le)
    ⟨i, hi, mul_pos (lt_of_le_of_ne (μ.nonneg i) hn.symm) (hw i)⟩

/-- Reduction in `sec:dual`, conditional on the positive infimum in
`lem:positive`. The conclusion uses one rule for all alternatives and one
strictly positive constant independent of the alternative. -/
theorem common_rule_of_positive_dual (A : Set X) (g : X → Θ → ℝ) (w : Θ → ℝ)
    (hne : A.Nonempty) (hcompact : IsCompact (g '' A)) (hconvex : Convex ℝ (g '' A))
    (hw : ∀ i, 0 < w i)
    (hpos : 0 < ⨅ μ : FinitePrior Θ, dualObjective A g μ / tiltNormalizer w μ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ x ∈ A, ∀ i, δ * w i ≤ g x i := by
  let ratio (μ : FinitePrior Θ) := dualObjective A g μ / tiltNormalizer w μ
  have hb : BddBelow (range ratio) := by
    by_contra hu
    exact hpos.ne (Real.iInf_of_not_bddBelow hu).symm
  let δ := ⨅ μ, ratio μ
  refine ⟨δ, hpos, common_rule_of_prior_bound A g (fun i => δ * w i) hne hcompact hconvex ?_⟩
  intro s p hp hp1
  let μ : FinitePrior Θ := ⟨s, p, hp, hp1⟩
  have hδ : δ ≤ dualObjective A g μ / tiltNormalizer w μ := ciInf_le hb μ
  have hbound := (le_div_iff₀ (normalizer_pos w hw μ)).mp hδ
  calc
    (∑ i, p i * (δ * w i)) = δ * tiltNormalizer w μ := by
      change (∑ i, p i * (δ * w i)) = δ * ∑ i, p i * w i
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_left_comm (p i) δ (w i)
    _ ≤ _ := hbound

/-- Power rescaling in `sec:dual`, preceding `eq:objective`. The gain
is the ordinary difference in rejection probabilities. -/
@[expose] noncomputable def rescaledGain (gain : X → Θ → ℝ) (a b : Θ → ℝ) (x : X) (i : Θ) : ℝ :=
  Real.exp ((a i ^ 2 + b i ^ 2) / 2) / (a i ^ 2) * gain x i

private lemma unscale (a r τ δ y : ℝ) (ha : 0 < a)
    (h : δ * Real.exp (τ * r / 2) ≤ Real.exp (r / 2) / a ^ 2 * y) :
    δ * a ^ 2 * Real.exp (-(1 - τ) * r / 2) ≤ y := by
  have hpos := Real.exp_pos (r / 2)
  have h' : δ * Real.exp (τ * r / 2) * a ^ 2 ≤ Real.exp (r / 2) * y := by
    rw [div_mul_eq_mul_div] at h
    exact (le_div_iff₀ (sq_pos_of_pos ha)).mp h
  rw [show -(1 - τ) * r / 2 = τ * r / 2 - r / 2 by ring, Real.exp_sub,
    ← mul_div_assoc, div_le_iff₀ hpos]
  rw [mul_comm y, mul_right_comm δ]
  exact h'

variable [AddCommMonoid X] [Module ℝ X]

private lemma convex_rescaled_image (A : Set X) (gain : X → Θ → ℝ) (a b : Θ → ℝ)
    (hconvex : Convex ℝ A)
    (hmix : ∀ x ∈ A, ∀ y ∈ A, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s + t = 1 →
      ∀ i, gain (s • x + t • y) i = s * gain x i + t * gain y i) :
    Convex ℝ (rescaledGain gain a b '' A) := by
  rw [convex_iff_add_mem]
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ s t hs ht hst
  refine ⟨s • x + t • y, hconvex hx hy hs ht hst, ?_⟩
  funext i
  simp only [rescaledGain, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hmix x hx y hy s t hs ht hst i]
  ring

/-- The randomized-rule step toward `eq:floor` in the proof of `thm:main`.
In `sec:dual`, `A` is the feasible class at a fixed cutoff, the coordinates
are the alternatives with a positive and b nonnegative, and `hpos` is exactly
the positive-infimum assumption of `lem:positive` for the chosen tilt.
The reduction holds whenever this assumption holds. The CLRT application
must establish compactness, continuity, the mixture law and `hpos`. -/
theorem randomized_floor_of_positive_dual [TopologicalSpace X] (A : Set X)
    (gain : X → Θ → ℝ) (a b : Θ → ℝ) (τ : ℝ)
    (ha : ∀ i, 0 < a i)
    (hne : A.Nonempty) (hcompact : IsCompact A) (hconvex : Convex ℝ A)
    (hcont : ∀ i, ContinuousOn (fun x => gain x i) A)
    (hmix : ∀ x ∈ A, ∀ y ∈ A, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s + t = 1 →
      ∀ i, gain (s • x + t • y) i = s * gain x i + t * gain y i)
    (hpos : 0 < ⨅ μ : FinitePrior Θ, dualObjective A (rescaledGain gain a b) μ /
      tiltNormalizer (fun i => Real.exp (τ * (a i ^ 2 + b i ^ 2) / 2)) μ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ x ∈ A, ∀ i,
      δ * a i ^ 2 * Real.exp (-(1 - τ) * (a i ^ 2 + b i ^ 2) / 2) ≤ gain x i := by
  have hc : IsCompact (rescaledGain gain a b '' A) := by
    apply hcompact.image_of_continuousOn
    exact continuousOn_pi.mpr fun i => (hcont i).const_mul _
  obtain ⟨δ, hδ, x, hx, h⟩ := common_rule_of_positive_dual A (rescaledGain gain a b)
    (fun i => Real.exp (τ * (a i ^ 2 + b i ^ 2) / 2)) hne hc
    (convex_rescaled_image A gain a b hconvex hmix) (fun _ => Real.exp_pos _) hpos
  exact ⟨δ, hδ, x, hx, fun i => unscale _ _ _ _ _ (ha i) (h i)⟩

end Dual

section WeakStar

variable {E J Θ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The weak-star constraints of `sec:dual` for a general normed predual.
Each probe is an element of the predual. An equality is the special case
of coincident lower and upper bounds. In the application probes include
nonnegative integrable functions, functions supported on the agreement
set, and functions of q. -/
noncomputable def weakRuleSet (probe : J → E) (lower upper : J → ℝ) : Set (WeakDual ℝ E) :=
  (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) 1) ∩
    ⋂ j, (fun x : WeakDual ℝ E => x (probe j)) ⁻¹' Icc (lower j) (upper j)

/-- Banach–Alaoglu and weak-star closedness for the moment restrictions
in `sec:dual`. There is no cardinality restriction on the probes. -/
theorem weakRuleSet_compact_convex (probe : J → E) (lower upper : J → ℝ) :
    IsCompact (weakRuleSet probe lower upper) ∧ Convex ℝ (weakRuleSet probe lower upper) := by
  constructor
  · refine (WeakDual.isCompact_closedBall (0 : StrongDual ℝ E) 1).inter_right ?_
    exact isClosed_iInter fun j =>
      isClosed_Icc.preimage (WeakDual.continuous_eval continuous_id (probe j))
  · refine Convex.inter ?_ (convex_iInter fun j => ?_)
    · exact (convex_closedBall (0 : StrongDual ℝ E) 1).linear_preimage
        WeakDual.toStrongDual.toLinearMap
    · exact (convex_Icc (lower j) (upper j)).linear_preimage
        ((WeakDual.pairing ℝ E).flip (probe j))

/-- The likelihood average W and weighted objective H in `eq:objective`
for the feasible weak-dual class. Each B is a rescaled likelihood
difference and φ is the reference test. -/
noncomputable def weakObjective (A : Set (WeakDual ℝ E)) (φ : WeakDual ℝ E)
    (B : Θ → E) (μ : FinitePrior Θ) : ℝ :=
  let W := ∑ i, μ.weight i • B i
  sSup ((fun x : WeakDual ℝ E => x W - φ W) '' A)

private lemma weak_objective_eq (A : Set (WeakDual ℝ E)) (φ : WeakDual ℝ E)
    (B : Θ → E) (μ : FinitePrior Θ) :
    weakObjective A φ B μ = dualObjective A (fun x i => x (B i) - φ (B i)) μ := by
  simp only [weakObjective, dualObjective, map_sum, map_smul, smul_eq_mul, mul_sub,
    Finset.sum_sub_distrib]

private lemma weak_image (A : Set (WeakDual ℝ E)) (φ : WeakDual ℝ E)
    (B : Θ → E) (hc : IsCompact A) (hv : Convex ℝ A) :
    let g := fun (x : WeakDual ℝ E) i => x (B i) - φ (B i)
    IsCompact (g '' A) ∧ Convex ℝ (g '' A) := by
  constructor
  · exact hc.image (continuous_pi fun i =>
      (WeakDual.continuous_eval continuous_id (B i)).sub continuous_const)
  · rw [convex_iff_add_mem]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ s t hs ht hst
    refine ⟨s • x + t • y, hv hx hy hs ht hst, ?_⟩
    funext i
    let L : WeakDual ℝ E →ₗ[ℝ] ℝ := (WeakDual.pairing ℝ E).flip (B i)
    change L (s • x + t • y) - L φ = s * (L x - L φ) + t * (L y - L φ)
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    calc
      _ = s * L x + t * L y - (s + t) * L φ := by rw [hst, one_mul]
      _ = _ := by ring

/-- Weak-star form of the randomized-rule reduction from `lem:positive`
to `eq:floor`. Here the objective integrates a single weighted likelihood
difference as in `eq:objective`. The conditions still needed to apply this
to the CLRT are the representation of feasible tests by these functionals,
the likelihood identity `hscale`, and positivity of the dual infimum. -/
theorem weak_star_floor_of_positive_dual (probe : J → E) (lower upper : J → ℝ)
    (φ : WeakDual ℝ E) (B : Θ → E) (gain : WeakDual ℝ E → Θ → ℝ)
    (a b : Θ → ℝ) (τ : ℝ) (ha : ∀ i, 0 < a i)
    (hφ : φ ∈ weakRuleSet probe lower upper)
    (hscale : ∀ x ∈ weakRuleSet probe lower upper, ∀ i,
      rescaledGain gain a b x i = x (B i) - φ (B i))
    (hpos : 0 < ⨅ μ : FinitePrior Θ,
      weakObjective (weakRuleSet probe lower upper) φ B μ /
        tiltNormalizer (fun i => Real.exp (τ * (a i ^ 2 + b i ^ 2) / 2)) μ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ x ∈ weakRuleSet probe lower upper, ∀ i,
      δ * a i ^ 2 * Real.exp (-(1 - τ) * (a i ^ 2 + b i ^ 2) / 2) ≤ gain x i := by
  let A := weakRuleSet probe lower upper
  obtain ⟨hc, hv⟩ := weakRuleSet_compact_convex probe lower upper
  obtain ⟨hci, hvi⟩ := weak_image A φ B hc hv
  simp only [weak_objective_eq] at hpos
  obtain ⟨δ, hδ, x, hx, h⟩ := common_rule_of_positive_dual A
    (fun x i => x (B i) - φ (B i)) (fun i => Real.exp (τ * (a i ^ 2 + b i ^ 2) / 2))
    ⟨φ, hφ⟩ hci hvi (fun _ => Real.exp_pos _) hpos
  refine ⟨δ, hδ, x, hx, fun i => ?_⟩
  have hi := h i
  rw [← hscale x hx i] at hi
  exact unscale _ _ _ _ _ (ha i) hi

end WeakStar

section Representation

open MeasureTheory
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

-- Multiplication by one gives the continuous inclusion L² → L¹.
private noncomputable def includeL2 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 1 μ :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL μ 2 2 1 (Lp.const 2 μ (1 : ℝ))

private lemma includeL2_ae (f : Lp ℝ 2 μ) : ⇑(includeL2 μ f) =ᵐ[μ] ⇑f := by
  unfold includeL2
  rw [ContinuousLinearMap.holderL_apply_apply]
  refine ((ContinuousLinearMap.mul ℝ ℝ).coeFn_holder _ _).trans ?_
  filter_upwards [Lp.coeFn_const 2 μ (1 : ℝ)] with x hx
  rw [ContinuousLinearMap.mul_apply', hx, Function.const_apply, one_mul]

private lemma includeL2_indicator {s : Set Ω} (hs : MeasurableSet s) (c : ℝ) :
    includeL2 μ (indicatorConstLp 2 hs (measure_ne_top μ s) c) =
      indicatorConstLp 1 hs (measure_ne_top μ s) c := by
  apply Lp.ext
  exact (includeL2_ae μ _).trans (indicatorConstLp_coeFn.trans indicatorConstLp_coeFn.symm)

private lemma equal_on_L1 (F G : StrongDual ℝ (Lp ℝ 1 μ))
    (h : ∀ f : Lp ℝ 2 μ, F (includeL2 μ f) = G (includeL2 μ f)) (u : Lp ℝ 1 μ) :
    F u = G u := by
  refine Lp.induction ENNReal.one_ne_top (fun v : Lp ℝ 1 μ => F v = G v) ?_ ?_
    (isClosed_eq F.continuous G.continuous) u
  · intro c s hs hμs
    rw [Lp.simpleFunc.coe_indicatorConst, ← includeL2_indicator μ hs c]
    exact h _
  · intro f g hf hg _ h₁ h₂
    rw [map_add, map_add, h₁, h₂]

private lemma bounded_representer (F : StrongDual ℝ (Lp ℝ 1 μ))
    (h : ∀ s : Set Ω, ∀ hs : MeasurableSet s,
      F (indicatorConstLp 1 hs (measure_ne_top μ s) 1) ∈ Icc 0 (μ.real s)) :
    ∃ g : Lp ℝ 2 μ, (∀ᵐ x ∂μ, g x ∈ Icc (0 : ℝ) 1) ∧
      ∀ f : Lp ℝ 2 μ, F (includeL2 μ f) = inner ℝ g f := by
  let g := (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).symm (F.comp (includeL2 μ))
  have hg (f : Lp ℝ 2 μ) : F (includeL2 μ f) = inner ℝ g f :=
    (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := f) (y := F.comp (includeL2 μ))).symm
  have hs (s : Set Ω) (hs : MeasurableSet s) : (∫ x in s, g x ∂μ) ∈ Icc 0 (μ.real s) := by
    rw [← L2.inner_indicatorConstLp_one hs (measure_ne_top μ s) g,
      real_inner_comm, ← hg, includeL2_indicator]
    exact h s hs
  have hi : Integrable (fun x => g x) μ := (Lp.memLp g).integrable (by norm_num)
  have hlo := ae_nonneg_of_forall_setIntegral_nonneg hi (fun s hm _ => (hs s hm).1)
  have hhi := ae_le_of_forall_setIntegral_le hi (integrable_const (1 : ℝ)) (by
    intro s hm _
    rw [setIntegral_const, smul_eq_mul, mul_one]
    exact (hs s hm).2)
  refine ⟨g, ?_, hg⟩
  filter_upwards [hlo, hhi] with x hx hy using ⟨hx, hy⟩

/-- Representation step in `sec:dual`. If a weak-dual functional on L¹ has
the rejection-probability bounds on all measurable sets, it is integration
against one measurable randomized test with values in [0,1] everywhere.
Restriction to L² and the Hilbert space representation theorem suffice
because the underlying measure is finite. -/
theorem weak_test_representation (F : WeakDual ℝ (Lp ℝ 1 μ))
    (h : ∀ s : Set Ω, ∀ hs : MeasurableSet s,
      F (indicatorConstLp 1 hs (measure_ne_top μ s) 1) ∈ Icc 0 (μ.real s)) :
    ∃ ψ : Ω → ℝ, Measurable ψ ∧ (∀ x, ψ x ∈ Icc (0 : ℝ) 1) ∧
      ∀ f : Lp ℝ 1 μ, F f = ∫ x, ψ x * f x ∂μ := by
  obtain ⟨g, hb, hg⟩ := bounded_representer μ (WeakDual.toStrongDual F) h
  let ψ : Ω → ℝ := fun x => min 1 (max 0 (g x))
  have hψ : Measurable ψ := measurable_const.min
    (measurable_const.max (Lp.stronglyMeasurable g).measurable)
  have hψb (x : Ω) : ψ x ∈ Icc (0 : ℝ) 1 :=
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hψg : ψ =ᵐ[μ] ⇑g := by
    filter_upwards [hb] with x hx
    exact (congrArg (min 1) (max_eq_right hx.1)).trans (min_eq_right hx.2)
  have hmem : MemLp ψ ∞ μ := memLp_top_of_bound hψ.aestronglyMeasurable 1 (by
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (hψb x).1]
    exact (hψb x).2)
  let G : StrongDual ℝ (Lp ℝ 1 μ) :=
    (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ ∞ 1 (hmem.toLp ψ)
  have hG (f : Lp ℝ 1 μ) : G f = ∫ x, ψ x * f x ∂μ := by
    unfold G
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hmem.coeFn_toLp] with x hx
    rw [ContinuousLinearMap.mul_apply', hx]
  have hFG (f : Lp ℝ 2 μ) : WeakDual.toStrongDual F (includeL2 μ f) = G (includeL2 μ f) := by
    rw [hg, hG, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [includeL2_ae μ f, hψg] with x hx hy
    rw [Real.inner_apply, hx, hy]
  exact ⟨ψ, hψ, hψb, fun f => (equal_on_L1 μ _ G hFG f).trans (hG f)⟩

private lemma functional_for_test (ψ : Ω → ℝ) (hψ : Measurable ψ)
    (hb : ∀ x, ψ x ∈ Icc (0 : ℝ) 1) :
    ∃ F : WeakDual ℝ (Lp ℝ 1 μ), ‖WeakDual.toStrongDual F‖ ≤ 1 ∧
      ∀ f : Lp ℝ 1 μ, F f = ∫ x, ψ x * f x ∂μ := by
  have hnorm (x : Ω) : ‖ψ x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hb x).1]
    exact (hb x).2
  have hmem : MemLp ψ ∞ μ := memLp_top_of_bound hψ.aestronglyMeasurable 1
    (Filter.Eventually.of_forall hnorm)
  let G : StrongDual ℝ (Lp ℝ 1 μ) :=
    (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ ∞ 1 (hmem.toLp ψ)
  have hG (f : Lp ℝ 1 μ) : G f = ∫ x, ψ x * f x ∂μ := by
    unfold G
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hmem.coeFn_toLp] with x hx
    rw [ContinuousLinearMap.mul_apply', hx]
  refine ⟨StrongDual.toWeakDual G, ?_, hG⟩
  change ‖G‖ ≤ 1
  refine G.opNorm_le_bound zero_le_one ?_
  intro f
  rw [hG, one_mul, L1.norm_eq_integral_norm]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    ((Lp.memLp f).integrable le_rfl).norm ?_
  filter_upwards with x
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hnorm x))

private lemma integral_indicator_pairing (ψ : Ω → ℝ) (s : Set Ω) (hs : MeasurableSet s) :
    (∫ x, ψ x * indicatorConstLp 1 hs (measure_ne_top μ s) (1 : ℝ) x ∂μ) = ∫ x in s, ψ x ∂μ := by
  rw [← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [indicatorConstLp_coeFn (p := 1) (hs := hs) (hμs := measure_ne_top μ s)
    (c := (1 : ℝ))] with x hx
  rw [hx]
  by_cases h : x ∈ s
  · rw [indicator_of_mem h, indicator_of_mem h, mul_one]
  · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]

private lemma indicator_bounds (ψ : Ω → ℝ) (hb : ∀ x, ψ x ∈ Icc (0 : ℝ) 1)
    (s : Set Ω) (hs : MeasurableSet s) :
    (∫ x in s, ψ x ∂μ) ∈ Icc (0 : ℝ) (μ.real s) := by
  refine ⟨setIntegral_nonneg hs fun x _ => (hb x).1, ?_⟩
  have hu : (∫ x in s, ψ x ∂μ) ≤ ∫ _ in s, (1 : ℝ) ∂μ :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => (hb x).1)
      (integrable_const _) (Filter.Eventually.of_forall fun x => (hb x).2)
  rwa [setIntegral_const, smul_eq_mul, mul_one] at hu

variable {J Θ : Type*}

/-- General form of the randomized class in `sec:dual`: bounded measurable
tests satisfying a family of linear equalities under the central measure.
A probe can impose agreement or equality of a conditional moment. -/
def momentTests (probe : J → Lp ℝ 1 μ) (target : J → ℝ) : Set (Ω → ℝ) :=
  {ψ | Measurable ψ ∧ (∀ x, ψ x ∈ Icc (0 : ℝ) 1) ∧
    ∀ j, (∫ x, ψ x * probe j x ∂μ) = target j}

private noncomputable def weakMomentTests (probe : J → Lp ℝ 1 μ) (target : J → ℝ) :
    Set (WeakDual ℝ (Lp ℝ 1 μ)) :=
  weakRuleSet (J := {s : Set Ω // MeasurableSet s} ⊕ J)
    (Sum.elim (fun s => indicatorConstLp 1 s.property (measure_ne_top μ s.val) 1) probe)
    (Sum.elim (fun _ => 0) target) (Sum.elim (fun s => μ.real s.val) target)

private lemma weakMomentTests_mem (probe : J → Lp ℝ 1 μ) (target : J → ℝ)
    (F : WeakDual ℝ (Lp ℝ 1 μ)) :
    F ∈ weakMomentTests μ probe target ↔
      ‖WeakDual.toStrongDual F‖ ≤ 1 ∧
      (∀ s : Set Ω, ∀ hs : MeasurableSet s,
        F (indicatorConstLp 1 hs (measure_ne_top μ s) 1) ∈ Icc 0 (μ.real s)) ∧
      ∀ j, F (probe j) = target j := by
  unfold weakMomentTests weakRuleSet
  rw [mem_inter_iff, mem_preimage, Metric.mem_closedBall, dist_zero_right, mem_iInter]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h
    refine ⟨fun s hs => h (.inl ⟨s, hs⟩), fun j => ?_⟩
    have h' : F (probe j) ∈ Icc (target j) (target j) := h (.inr j)
    exact le_antisymm h'.2 h'.1
  · rintro ⟨hs, hj⟩ (s | j)
    · exact hs s.val s.property
    · exact show F (probe j) ∈ Icc (target j) (target j) from ⟨(hj j).ge, (hj j).le⟩

/-- Difference of the rejection integrals against a rescaled likelihood,
as in `sec:dual`. Linearity yields the expectation of the test difference. -/
noncomputable def momentGain (φ : Ω → ℝ) (B : Θ → Lp ℝ 1 μ) (ψ : Ω → ℝ) (i : Θ) : ℝ :=
  (∫ x, ψ x * B i x ∂μ) - ∫ x, φ x * B i x ∂μ

private lemma moment_image_eq (probe : J → Lp ℝ 1 μ) (target : J → ℝ)
    (φ : Ω → ℝ) (B : Θ → Lp ℝ 1 μ) (P : WeakDual ℝ (Lp ℝ 1 μ))
    (hP : ∀ f : Lp ℝ 1 μ, P f = ∫ x, φ x * f x ∂μ) :
    momentGain μ φ B '' momentTests μ probe target =
      (fun (F : WeakDual ℝ (Lp ℝ 1 μ)) i => F (B i) - P (B i)) '' weakMomentTests μ probe target := by
  apply Set.Subset.antisymm
  · rintro _ ⟨ψ, ⟨hm, hb, heq⟩, rfl⟩
    obtain ⟨F, hn, hF⟩ := functional_for_test μ ψ hm hb
    refine ⟨F, (weakMomentTests_mem μ probe target F).mpr ⟨hn, ?_, ?_⟩, ?_⟩
    · intro s hs
      rw [hF, integral_indicator_pairing]
      exact indicator_bounds μ ψ hb s hs
    · exact fun j => (hF _).trans (heq j)
    · funext i
      simp only [hF, hP, momentGain]
  · rintro _ ⟨F, hF, rfl⟩
    obtain ⟨_, hi, heq⟩ := (weakMomentTests_mem μ probe target F).mp hF
    obtain ⟨ψ, hm, hb, hψ⟩ := weak_test_representation μ F hi
    refine ⟨ψ, ⟨hm, hb, fun j => (hψ _).symm.trans (heq j)⟩, ?_⟩
    funext i
    simp only [hψ, hP, momentGain]

/-- Weak-star compactness yields compact and convex attainable gain vectors
in `sec:dual`, directly for measurable [0,1]-valued tests, any family of L¹
moment constraints and any family of L¹ likelihood differences. -/
theorem moment_gain_compact_convex (probe : J → Lp ℝ 1 μ) (target : J → ℝ)
    (φ : Ω → ℝ) (B : Θ → Lp ℝ 1 μ) (hφ : φ ∈ momentTests μ probe target) :
    IsCompact (momentGain μ φ B '' momentTests μ probe target) ∧
      Convex ℝ (momentGain μ φ B '' momentTests μ probe target) := by
  obtain ⟨P, _, hP⟩ := functional_for_test μ φ hφ.1 hφ.2.1
  rw [moment_image_eq μ probe target φ B P hP]
  have h : IsCompact (weakMomentTests μ probe target) ∧ Convex ℝ (weakMomentTests μ probe target) :=
    weakRuleSet_compact_convex _ _ _
  exact weak_image _ _ _ h.1 h.2

/-- H in `eq:objective`, with the likelihood average W formed before
integration and supremum over tests. Here μ denotes the central law and
ρ the finitely supported probability over alternatives. -/
@[expose] noncomputable def momentObjective (A : Set (Ω → ℝ)) (φ : Ω → ℝ) (B : Θ → Lp ℝ 1 μ)
    (ρ : FinitePrior Θ) : ℝ :=
  let W : Lp ℝ 1 μ := ∑ i, ρ.weight i • B i
  sSup ((fun ψ : Ω → ℝ => ∫ x, (ψ x - φ x) * W x ∂μ) '' A)

private lemma integrable_test_mul (ψ : Ω → ℝ) (hm : Measurable ψ)
    (hb : ∀ x, ψ x ∈ Icc (0 : ℝ) 1) (W : Lp ℝ 1 μ) :
    Integrable (fun x => ψ x * W x) μ := by
  refine ((Lp.memLp W).integrable le_rfl).bdd_mul (c := 1) hm.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun x => (Real.norm_of_nonneg (hb x).1).le.trans (hb x).2

private lemma objective_as_gain (probe : J → Lp ℝ 1 μ) (target : J → ℝ)
    (φ : Ω → ℝ) (B : Θ → Lp ℝ 1 μ) (hφ : φ ∈ momentTests μ probe target)
    (ρ : FinitePrior Θ) :
    momentObjective μ (momentTests μ probe target) φ B ρ =
      dualObjective (momentTests μ probe target) (momentGain μ φ B) ρ := by
  let W : Lp ℝ 1 μ := ∑ i, ρ.weight i • B i
  have havg (ψ : Ω → ℝ) (hψ : ψ ∈ momentTests μ probe target) :
      (∫ x, ψ x * W x ∂μ) = ∑ i, ρ.weight i * ∫ x, ψ x * B i x ∂μ := by
    obtain ⟨F, _, hF⟩ := functional_for_test μ ψ hψ.1 hψ.2.1
    rw [← hF]
    unfold W
    simp only [map_sum, map_smul, smul_eq_mul]
    simp only [hF]
  apply congrArg sSup
  apply Set.image_congr
  intro ψ hψ
  change (∫ x, (ψ x - φ x) * W x ∂μ) = ∑ i, ρ.weight i * momentGain μ φ B ψ i
  simp only [sub_mul]
  rw [integral_sub (integrable_test_mul μ ψ hψ.1 hψ.2.1 W)
    (integrable_test_mul μ φ hφ.1 hφ.2.1 W), havg ψ hψ, havg φ hφ]
  simp only [momentGain, mul_sub, Finset.sum_sub_distrib]

/-- The randomized-test part of `sec:dual` given `lem:positive`.
The hypotheses specify the feasible moments, integrable likelihood
differences, the rescaling identity, and the positive infimum over all
finite priors. No compactness, convexity, continuity or minimax assumption
is required. One measurable test satisfies the ordinary power bound for
every alternative. The nonrandomized rearrangement is a separate step. -/
theorem measurable_floor_of_positive_dual (probe : J → Lp ℝ 1 μ) (target : J → ℝ)
    (φ : Ω → ℝ) (B : Θ → Lp ℝ 1 μ) (gain : (Ω → ℝ) → Θ → ℝ)
    (a b : Θ → ℝ) (τ : ℝ) (ha : ∀ i, 0 < a i)
    (hφ : φ ∈ momentTests μ probe target)
    (hscale : ∀ ψ ∈ momentTests μ probe target, ∀ i,
      rescaledGain gain a b ψ i = ∫ x, (ψ x - φ x) * B i x ∂μ)
    (hpos : 0 < ⨅ ρ : FinitePrior Θ,
      momentObjective μ (momentTests μ probe target) φ B ρ /
        tiltNormalizer (fun i => Real.exp (τ * (a i ^ 2 + b i ^ 2) / 2)) ρ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ ψ ∈ momentTests μ probe target, ∀ i,
      δ * a i ^ 2 * Real.exp (-(1 - τ) * (a i ^ 2 + b i ^ 2) / 2) ≤ gain ψ i := by
  obtain ⟨hc, hv⟩ := moment_gain_compact_convex μ probe target φ B hφ
  simp only [objective_as_gain μ probe target φ B hφ] at hpos
  obtain ⟨δ, hδ, ψ, hψ, h⟩ := common_rule_of_positive_dual (momentTests μ probe target)
    (momentGain μ φ B) (fun i => Real.exp (τ * (a i ^ 2 + b i ^ 2) / 2))
    ⟨φ, hφ⟩ hc hv (fun _ => Real.exp_pos _) hpos
  refine ⟨δ, hδ, ψ, hψ, fun i => ?_⟩
  have hi : rescaledGain gain a b ψ i = momentGain μ φ B ψ i := by
    rw [hscale ψ hψ i]
    simp only [sub_mul]
    exact integral_sub (integrable_test_mul μ ψ hψ.1 hψ.2.1 (B i))
      (integrable_test_mul μ φ hφ.1 hφ.2.1 (B i))
  exact unscale _ _ _ _ _ (ha i) ((h i).trans hi.ge)

end Representation

section Agreement

open MeasureTheory

variable {Ω Q Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Q]
    (μ : Measure Ω) [IsFiniteMeasure μ] (q : Ω → Q) (α : ℝ) (D : Set Ω) (φ : Ω → ℝ)

/-- The feasible class of `sec:dual` in statistic space. D is the agreement
set and the last condition expresses the central conditional mean given q
by its integrals over every event determined by q. -/
@[expose] def calibratedTests : Set (Ω → ℝ) :=
  {ψ | Measurable ψ ∧ (∀ x, ψ x ∈ Icc (0 : ℝ) 1) ∧ EqOn ψ φ D ∧
    ∀ s : Set Q, MeasurableSet s →
      (∫ x in q ⁻¹' s, ψ x ∂μ) = α * μ.real (q ⁻¹' s)}

private abbrev CalibrationIndex (D : Set Ω) (Q : Type*) [MeasurableSpace Q] :=
  {s : Set Ω // MeasurableSet s ∧ s ⊆ D} ⊕ {s : Set Q // MeasurableSet s}

private noncomputable def calibrationProbe (hq : Measurable q) :
    CalibrationIndex D Q → Lp ℝ 1 μ :=
  Sum.elim (fun s => indicatorConstLp 1 s.property.1 (measure_ne_top μ s.val) 1)
    (fun s => indicatorConstLp 1 (hq s.property) (measure_ne_top μ (q ⁻¹' s.val)) 1)

private noncomputable def calibrationTarget : CalibrationIndex D Q → ℝ :=
  Sum.elim (fun s => ∫ x in s.val, φ x ∂μ) (fun s => α * μ.real (q ⁻¹' s.val))

private noncomputable def relaxedTests (hq : Measurable q) : Set (Ω → ℝ) :=
  momentTests μ (calibrationProbe μ q D hq) (calibrationTarget μ q α D φ)

private lemma calibrated_subset (hq : Measurable q) :
    calibratedTests μ q α D φ ⊆ relaxedTests μ q α D φ hq := by
  rintro ψ ⟨hm, hb, hd, hc⟩
  refine ⟨hm, hb, ?_⟩
  rintro (s | s)
  · exact (integral_indicator_pairing μ ψ s.val s.property.1).trans
      (setIntegral_congr_ae s.property.1 (Filter.Eventually.of_forall fun _ hx =>
        hd (s.property.2 hx)))
  · exact (integral_indicator_pairing μ ψ _ (hq s.property)).trans (hc s.val s.property)

private lemma restricted_agreement (hq : Measurable q) (hD : MeasurableSet D)
    (hφ : φ ∈ calibratedTests μ q α D φ)
    (ψ : Ω → ℝ) (hψ : ψ ∈ relaxedTests μ q α D φ hq) : ψ =ᵐ[μ.restrict D] φ := by
  have int (f : Ω → ℝ) (hm : Measurable f) (hb : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
      Integrable f (μ.restrict D) :=
    Integrable.of_bound hm.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => (Real.norm_of_nonneg (hb x).1).le.trans (hb x).2)
  refine Integrable.ae_eq_of_forall_setIntegral_eq ψ φ (int ψ hψ.1 hψ.2.1) (int φ hφ.1 hφ.2.1) ?_
  intro s hs _
  rw [Measure.restrict_restrict hs]
  exact (integral_indicator_pairing μ ψ (s ∩ D) (hs.inter hD)).symm.trans
    (hψ.2.2 (.inl ⟨s ∩ D, hs.inter hD, inter_subset_right⟩))

private lemma reset_agreement (hq : Measurable q) (hD : MeasurableSet D)
    (hφ : φ ∈ calibratedTests μ q α D φ) [DecidablePred (· ∈ D)]
    (ψ : Ω → ℝ) (hψ : ψ ∈ relaxedTests μ q α D φ hq) :
    D.piecewise φ ψ ∈ calibratedTests μ q α D φ ∧ D.piecewise φ ψ =ᵐ[μ] ψ := by
  have ha := restricted_agreement μ q α D φ hq hD hφ ψ hψ
  have heq : D.piecewise φ ψ =ᵐ[μ] ψ := by
    filter_upwards [(ae_restrict_iff' hD).mp ha] with x hx
    by_cases hd : x ∈ D
    · exact (D.piecewise_eq_of_mem φ ψ hd).trans (hx hd).symm
    · exact D.piecewise_eq_of_notMem φ ψ hd
  refine ⟨⟨Measurable.piecewise hD hφ.1 hψ.1, ?_, fun _ hx => D.piecewise_eq_of_mem φ ψ hx,
    ?_⟩, heq⟩
  · intro x
    by_cases hd : x ∈ D
    · rw [D.piecewise_eq_of_mem φ ψ hd]
      exact hφ.2.1 x
    · rw [D.piecewise_eq_of_notMem φ ψ hd]
      exact hψ.2.1 x
  · intro s hs
    exact (integral_congr_ae heq.restrict).trans
      ((integral_indicator_pairing μ ψ _ (hq hs)).symm.trans (hψ.2.2 (.inr ⟨s, hs⟩)))

private lemma reset_objective (hq : Measurable q) (hD : MeasurableSet D)
    (hφ : φ ∈ calibratedTests μ q α D φ) (B : Θ → Lp ℝ 1 μ) (ρ : FinitePrior Θ) :
    momentObjective μ (relaxedTests μ q α D φ hq) φ B ρ =
      momentObjective μ (calibratedTests μ q α D φ) φ B ρ := by
  classical
  apply congrArg sSup
  apply Set.Subset.antisymm
  · rintro _ ⟨ψ, hψ, rfl⟩
    obtain ⟨hm, heq⟩ := reset_agreement μ q α D φ hq hD hφ ψ hψ
    refine ⟨_, hm, integral_congr_ae ?_⟩
    filter_upwards [heq] with x hx
    rw [hx]
  · exact image_mono (calibrated_subset μ q α D φ hq)

/-- Randomized-rule conclusion of `sec:dual` given `lem:positive`, with
pointwise agreement on D, conditional size given q, and one test satisfying
the ordinary gain floor of `eq:floor` simultaneously at all alternatives.
The intended application uses the central law of (q, |z|, d) and the set
D where the smaller Gram eigenvalue is at most the prescribed cutoff. -/
theorem calibrated_floor_of_positive_dual (hq : Measurable q) (hD : MeasurableSet D)
    (hφ : φ ∈ calibratedTests μ q α D φ) (B : Θ → Lp ℝ 1 μ)
    (gain : (Ω → ℝ) → Θ → ℝ) (a b : Θ → ℝ) (τ : ℝ) (ha : ∀ i, 0 < a i)
    (hscale : ∀ ψ ∈ calibratedTests μ q α D φ, ∀ i,
      rescaledGain gain a b ψ i = ∫ x, (ψ x - φ x) * B i x ∂μ)
    (hpos : 0 < ⨅ ρ : FinitePrior Θ,
      momentObjective μ (calibratedTests μ q α D φ) φ B ρ /
        tiltNormalizer (fun i => Real.exp (τ * (a i ^ 2 + b i ^ 2) / 2)) ρ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ ψ ∈ calibratedTests μ q α D φ, ∀ i,
      δ * a i ^ 2 * Real.exp (-(1 - τ) * (a i ^ 2 + b i ^ 2) / 2) ≤ gain ψ i := by
  classical
  let g := fun ψ => gain (D.piecewise φ ψ)
  have hr := calibrated_subset μ q α D φ hq hφ
  have hscale' : ∀ ψ ∈ relaxedTests μ q α D φ hq, ∀ i,
      rescaledGain g a b ψ i = ∫ x, (ψ x - φ x) * B i x ∂μ := by
    intro ψ hψ i
    obtain ⟨hm, heq⟩ := reset_agreement μ q α D φ hq hD hφ ψ hψ
    refine (hscale _ hm i).trans (integral_congr_ae ?_)
    filter_upwards [heq] with x hx
    rw [hx]
  simp only [← reset_objective μ q α D φ hq hD hφ B] at hpos
  obtain ⟨δ, hδ, ψ, hψ, hb⟩ := measurable_floor_of_positive_dual μ
    (calibrationProbe μ q D hq) (calibrationTarget μ q α D φ) φ B g a b τ ha hr hscale' hpos
  exact ⟨δ, hδ, D.piecewise φ ψ, (reset_agreement μ q α D φ hq hD hφ ψ hψ).1, hb⟩

end Agreement

end CLRT
