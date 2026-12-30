module

public import CLRT.ABCMoments
public import CLRT.UpperReduction
public import CLRT.LocalCubeTaylor

/-! Pointwise gain bounds at every cube scale in Appendix J.6.
We apply the Taylor estimate to averages on product cubes of radius
t/R in the second mean and slope. A slightly larger exponent in the
available moment absorbs the polynomial volume factor. -/

@[expose] public section
noncomputable section
open MeasureTheory Metric Set Filter
namespace CLRT.Upper
open Rates FirstOrder
variable {n : ℕ} {C : Coordinates} {α : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}

private theorem center_bound (k m : ℕ) (hm : 0 < m) :
    ∃ L : ℝ, 0 < L ∧ ∀ {R B H : ℝ}, 1 ≤ R → averageBound k ≤ B → 0 ≤ H →
      ∀ ψ φ : Test (Columns k), ∀ p : E k, colSq p.1 ≤ R^2 → |p.2| ≤ 1 →
        (∀ t ∈ Ioc (0:ℝ) 1, t^(k+1)*|localAvg (profileGain ψ φ) p (t/R)| ≤ B * H) →
        ∀ Δ ∈ Ioc (0:ℝ) 1, profileGain ψ φ p ≤ L*B*(H/Δ^(k+1) + Δ^m) := by
  obtain ⟨L,hL,h⟩ := cube_taylor m (k+1) hm
  have hv := unit_volume_pos k
  refine ⟨L / volume.real (closedBall (0 : E k) 1),div_pos hL hv,?_⟩
  intro R B H hR hb hH ψ φ p hp hr hs Δ hΔ
  have hB := (averageBound_pos k).trans_le hb
  obtain ⟨f,hf,hb',he⟩ := average_extension ψ φ p hp hr hR
  have h₁ := h hf hB (mul_nonneg hB.le hH) (fun z hz => (hb' z hz).trans hb)
    (fun t ht => by rw [he,Complex.norm_real,Real.norm_eq_abs]; exact hs t ht) Δ hΔ
  have h₀ := he 0
  rw [Complex.ofReal_zero,zero_div,local_zero] at h₀
  rw [h₀,Complex.norm_real,Real.norm_eq_abs] at h₁
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hv,mul_comm]
  exact ((le_abs_self _).trans h₁).trans_eq (by ring)

private theorem profile_cube (h : RatioMoment C n hα) (m : ℕ) (hm : 0 < m)
    {s κ : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hκ : κ ∈ Ioo (0:ℝ) (1/2)) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ R : ℝ in atTop, ∀ ψ, feasible C n hα ψ →
      ∀ p : E (n+2), |p.2| ≤ s → energy p = R^2 →
      ∀ Δ ∈ Ioc (0:ℝ) 1, profileGain ψ (clrtLevel n hα).1 p ≤
        L * (Real.exp (-(κ/2)*R^2) / Δ^(n+2+1) + Δ^m) := by
  obtain ⟨r,hsr,hr⟩ := exists_between hs.2
  obtain ⟨c,hdc,hc⟩ := exists_between (show κ/2 < 1/4 by linarith [hκ.2])
  have hd := half_pos hκ.1
  obtain ⟨K,hK,hb⟩ := h r ⟨hs.1.trans hsr,hr⟩ c ⟨hd.trans hdc,hc⟩
  obtain ⟨B,hB,hh⟩ := center_bound (n+2) m hm
  let M := max (averageBound (n+2)) K
  refine ⟨B*M,mul_pos hB (hK.trans_le (le_max_right _ _)),?_⟩
  filter_upwards [local_exp (k := n+2) ⟨hs.1,hsr⟩ hr.le hd hdc,
    eventually_ge_atTop (1:ℝ)] with R hR he
  intro ψ hψ p hp hq
  have hx : 0 ≤ colSq p.1 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hx' : colSq p.1 ≤ R^2 := by
    rw [← hq,energy]
    exact le_mul_of_one_le_left hx (le_add_of_nonneg_right (sq_nonneg _))
  obtain ⟨hi,hi'⟩ := hb ψ hψ
  have ht := hR p hp hq _ (profile_measurable _ _) (profile_nonneg hψ) hi
  apply hh he (show averageBound (n+2) ≤ M from le_max_left _ _) (Real.exp_pos _).le
    _ _ p hx' (hp.trans hs.2.le)
  intro t h₁
  exact (ht t h₁).trans
    (mul_le_mul_of_nonneg_right (hi'.trans (le_max_right _ _)) (Real.exp_pos _).le)

/-- Appendix J.6, `sec:logproof`. The Taylor estimate is uniform in both
signs, every feasible test, the direction and the scale Δ. Here k=n+2.
For a fixed exponent below the endpoint, slack in the moment estimate
lets us omit the additional polynomial in R. -/
theorem gain_cube (C : Coordinates) (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (ha : α < alphaZero) (m : ℕ) (hm : 0 < m) {v κ : ℝ}
    (hv : v ∈ Ioo (0:ℝ) (1/2)) (hκ : κ ∈ Ioo (0:ℝ) (1/2)) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ R : ℝ in atTop, ∀ ψ, feasible C n hα ψ →
      ∀ a b : ℝ, a^2+b^2 = R^2 → a^2 ≤ v * R^2 →
      ∀ u : Fin (n+2) → ℝ, colSq u = 1 → ∀ Δ ∈ Ioc (0:ℝ) 1,
      gain (columnsLaw (a • u) (b • u)) ψ (clrtLevel n hα).1 ≤
        L * (Real.exp (-κ*(R^2/2)) / Δ^(n+2+1) + Δ^m) := by
  have hv' : 0 < 1-v := by linarith [hv.2]
  have hs : Real.sqrt (v/(1-v)) ∈ Ioo (0:ℝ) 1 :=
    ⟨Real.sqrt_pos.mpr (div_pos hv.1 hv'),by
     rw [Real.sqrt_lt' zero_lt_one,div_lt_iff₀ hv']; linarith [hv.2]⟩
  have h := ratio_uniform C n hα (ABC.moments C n hα ha).1.ratio_integrable
  obtain ⟨L,hL,hl⟩ := profile_cube h m hm hs hκ
  refine ⟨L,hL,?_⟩
  filter_upwards [hl,eventually_gt_atTop (0:ℝ)] with R hR hr
  intro ψ hψ a b he hav u hu
  have hb : 0 < b^2 := by linarith only [he,hav,mul_pos hv' (sq_pos_of_pos hr)]
  have hn : b ≠ 0 := fun h => by simp [h] at hb
  have ht : |a/b| ≤ Real.sqrt (v/(1-v)) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs,div_pow,div_le_div_iff₀ hb hv']
    linarith only [hav,congrArg (v * ·) he]
  have hh : energy (b • u, a/b) = R^2 := by
    rw [energy,colSq_smul,hu,mul_one,← he]
    field_simp
    ring
  have h₁ := hR ψ hψ _ ht hh
  simpa only [profileGain,smul_smul,div_mul_cancel₀ _ hn,
    show -(κ/2)*R^2 = -κ*(R^2/2) by ring] using h₁

/-- The choice of scale balancing the two terms of the cube estimate. -/
theorem balanced_cube (C : Coordinates) (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (ha : α < alphaZero) (m : ℕ) (hm : 0 < m) {v κ : ℝ}
    (hv : v ∈ Ioo (0:ℝ) (1/2)) (hκ : κ ∈ Ioo (0:ℝ) (1/2)) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ R : ℝ in atTop, ∀ ψ, feasible C n hα ψ →
      ∀ a b : ℝ, a^2+b^2 = R^2 → a^2 ≤ v * R^2 →
      ∀ u : Fin (n+2) → ℝ, colSq u = 1 →
      gain (columnsLaw (a • u) (b • u)) ψ (clrtLevel n hα).1 ≤
        L * Real.exp (-(κ/2*m/(m+(n:ℝ)+3))*R^2) := by
  obtain ⟨L,hL,hl⟩ := gain_cube C n hα ha m hm hv hκ
  refine ⟨2*L,by positivity,?_⟩
  filter_upwards [hl] with R hR
  intro ψ hψ a b he hav u hu
  let t := -κ*(R^2/2)/(m+(n:ℝ)+3)
  have ht : t ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ.1.le) (by positivity)) (by positivity)
  have hd : Real.exp t ∈ Ioc (0:ℝ) 1 := ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr ht⟩
  apply (hR ψ hψ a b he hav u hu _ hd).trans_eq
  rw [← Real.exp_natCast_mul,← Real.exp_natCast_mul,← Real.exp_sub]
  have hh : -κ*(R^2/2) - ((n+2+1:ℕ):ℝ)*t = m*t := by
    unfold t
    push_cast
    field_simp
    ring
  rw [hh,show (m:ℝ)*t = -(κ/2*m/(m+(n:ℝ)+3))*R^2 by unfold t; ring]
  ring

/-- Sending the Taylor order to infinity after choosing the desired
exponent. The order and the onset are common to all feasible rules. -/
theorem cube_rate (C : Coordinates) (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (ha : α < alphaZero) {v d : ℝ} (hv : v ∈ Ioo (0:ℝ) (1/2))
    (hd : d ∈ Ioo (0:ℝ) (1/4)) :
    ∀ᶠ R : ℝ in atTop, ∀ ψ, feasible C n hα ψ →
      ∀ a b : ℝ, a^2+b^2 = R^2 → a^2 ≤ v * R^2 →
      ∀ u : Fin (n+2) → ℝ, colSq u = 1 →
      gain (columnsLaw (a • u) (b • u)) ψ (clrtLevel n hα).1 ≤
        Real.exp (-d * R^2) := by
  obtain ⟨κ,hκ,hκ'⟩ := exists_between (show 2*d < 1/2 by linarith [hd.2])
  have hpos : 0 < κ/2 - d := by linarith
  obtain ⟨m,hm⟩ := exists_nat_gt (d*(n+3)/(κ/2-d))
  have hmo : 0 < m := by
    have h := hd.1
    exact_mod_cast (show (0:ℝ) < m from lt_trans (by positivity) hm)
  have hw : 0 < κ/2*m/((m:ℝ)+n+3)-d := by
    rw [sub_pos,lt_div_iff₀ (by positivity : 0 < (m:ℝ)+n+3)]
    linarith only [(div_lt_iff₀ hpos).mp hm]
  obtain ⟨L,_,hl⟩ := balanced_cube C n hα ha m hmo hv ⟨by linarith [hd.1],hκ'⟩
  have ht := Real.tendsto_exp_atTop.comp
    ((tendsto_pow_atTop two_ne_zero).const_mul_atTop hw)
  filter_upwards [hl,ht.eventually (eventually_ge_atTop L)] with R hR hL
  intro ψ hψ a b he hav u hu
  refine (hR ψ hψ a b he hav u hu).trans
    ((mul_le_mul_of_nonneg_right hL (Real.exp_pos _).le).trans_eq ?_)
  simp only [Function.comp_apply,← Real.exp_add]
  congr 1
  ring

end CLRT.Upper
