module

public import CLRT.UpperAverageExtension
public import CLRT.UpperRatioMoment
public import CLRT.UpperSmall

/-!
# From integrability to power in Appendix `sec:logproof`

Average on a neighborhood of radius t/R and view the average as a
function of complex t. On the real interval the integral controls the
average after multiplication by t^(k+1). Disk interpolation and maximum
modulus recover the point at t=0 with arbitrarily small exponent loss.
-/

@[expose] public section
noncomputable section
open MeasureTheory Metric Set Filter
namespace CLRT.Upper
open FirstOrder Rates

variable {k n : ℕ} {α : ℝ} {C : Coordinates} {hα : α ∈ Ioo (0:ℝ) 1}

private theorem center {c d : ℝ} (k : ℕ) (hc : 0 < c) (hd : d < c) :
    ∃ B : ℝ, 0 < B ∧ ∀ {R K : ℝ}, 1 ≤ R → averageBound k ≤ K →
      ∀ ψ φ : Test (Columns k), ∀ p : E k, colSq p.1 ≤ R^2 → |p.2| ≤ 1 →
        (∀ t ∈ Ioc (0:ℝ) 1, t^(k+1)*|localAvg (profileGain ψ φ) p (t/R)| ≤
          K * Real.exp (-c * R^2)) →
        profileGain ψ φ p ≤ B*K * Real.exp (-d*R^2) := by
  obtain ⟨L,hL,h⟩ := center_rate (k+1) hc hd
  have hv := unit_volume_pos k
  refine ⟨L / volume.real (closedBall (0 : E k) 1),div_pos hL hv,?_⟩
  intro R K hR hK ψ φ p hp hr hs
  obtain ⟨f,hf,hb,he⟩ := average_extension ψ φ p hp hr hR
  have h₁ := h (R := R) ((averageBound_pos k).trans_le hK) f hf
    (fun z hz => (hb z hz).trans hK) (fun t ht => by
      rw [he,Complex.norm_real,Real.norm_eq_abs]; exact hs t ht)
  have h₀ := he 0
  rw [Complex.ofReal_zero,zero_div,local_zero] at h₀
  rw [h₀,Complex.norm_real,Real.norm_eq_abs] at h₁
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hv,mul_comm]
  exact (le_abs_self _).trans h₁


/-- `sec:logproof`. On any narrower fixed band, one weighted integral
estimate gives a uniform pointwise estimate at each smaller exponent. -/
theorem RatioMoment.point (h : RatioMoment C n hα)
    (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) (d : ℝ) (hd : d ∈ Ioo (0:ℝ) (1/4)) :
    ∀ᶠ R : ℝ in atTop, ∀ ψ, feasible C n hα ψ → ∀ p : E (n+2),
      |p.2| ≤ s → energy p = R^2 →
      profileGain ψ (clrtLevel n hα).1 p ≤ Real.exp (-d * R^2) := by
  obtain ⟨r,hsr,hr⟩ := exists_between hs.2
  obtain ⟨c,hdc,hc⟩ := exists_between hd.2
  obtain ⟨v,hdv,hvc⟩ := exists_between hdc
  obtain ⟨w,hdw,hwv⟩ := exists_between hdv
  obtain ⟨K,hK,hb⟩ := h r ⟨hs.1.trans hsr,hr⟩ c ⟨hd.1.trans hdc,hc⟩
  obtain ⟨B,hB,hh⟩ := center (n+2) (hd.1.trans hdv) hwv
  let M := max (averageBound (n+2)) K
  have hl := Real.tendsto_exp_atTop.comp
    ((tendsto_pow_atTop two_ne_zero).const_mul_atTop (sub_pos.mpr hdw))
  filter_upwards [local_exp (k := n+2) ⟨hs.1,hsr⟩ hr.le (hd.1.trans hdv) hvc,
    hl.eventually (eventually_ge_atTop (B*M)),eventually_ge_atTop (1:ℝ)] with R hR he h₁
  intro ψ hψ p hp hq
  have hx : 0 ≤ colSq p.1 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hx' : colSq p.1 ≤ R^2 := by
    rw [← hq,energy]
    exact le_mul_of_one_le_left hx (le_add_of_nonneg_right (sq_nonneg _))
  obtain ⟨hi,hi'⟩ := hb ψ hψ
  have ht := hR p hp hq _ (profile_measurable _ _) (profile_nonneg hψ) hi
  refine (hh h₁ (show averageBound (n+2) ≤ M from le_max_left _ _) _ _ p hx'
    (hp.trans hs.2.le) (fun t ht' => (ht t ht').trans ?_)).trans ?_
  · exact mul_le_mul_of_nonneg_right (hi'.trans (le_max_right _ _)) (Real.exp_pos _).le
  · rw [show -d * R^2 = (w-d) * R^2 + -w * R^2 by ring,Real.exp_add]
    exact mul_le_mul_of_nonneg_right he (Real.exp_pos _).le


/-- `eq:uniformsharp`. The weighted integrals suffice for the uniform
upper bound, even along arbitrarily small nonzero shifts. -/
theorem RatioMoment.uniform (h : RatioMoment C n hα) : UniformUpper C n hα :=
  normalized C n hα (supremum_of_profile C n hα h.point)

end CLRT.Upper

