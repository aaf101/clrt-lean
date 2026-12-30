module

public import CLRT.OracleDensity
public import CLRT.OracleBound
public import CLRT.OracleDerivative

/-!
# The leading constant for the direction advantage averaged over coefficients

Use the signed first shift as the local integration variable. Away from
zero the scaled advantage is exponentially small. The change of variables
selects the sign of the second shift through the structural coefficients.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace CLRT.Oracle
open FirstOrder Inversion

variable {w p : ℝ → ℝ} {C : Coordinates} {B ε γ : ℝ}

private theorem band_kernel (hd : DensityBand C w ε B p)
    {F : ℝ × ℝ → ℝ} {g : ℝ → ℝ} (hm : Measurable F) (hγ : 0 < γ)
    (hb : ∀ a b, F (a,b) ∈ Icc 0 (Real.exp (-γ*a^2)))
    (hl : ∀ a, Tendsto (fun b => F (a,b)) (comap (fun b : ℝ => |b|) atTop) (𝓝 (g a))) :
    Tendsto (fun R : ℝ => R * ∫ s, F (R*s,R*branch C s)*p s)
      atTop (𝓝 ((∫ a, g a)*p 0)) := by
  let J := fun R a : ℝ => F (a,R*branch C (a/R))*p (a/R)
  have ht : Tendsto (fun R => ∫ a, J R a) atTop (𝓝 (∫ a, g a * p 0)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun a => Real.exp (-γ*a^2) * B)
    · refine Eventually.of_forall fun R => ?_
      exact ((hm.comp (measurable_id.prodMk (measurable_const.mul
        ((branch_continuous C).measurable.comp (measurable_id.div_const R))))).mul
          (hd.density.measurable.comp (measurable_id.div_const R))).aestronglyMeasurable
    · refine Eventually.of_forall fun R => ae_of_all _ fun a => ?_
      unfold J
      rw [norm_mul,Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hb _ _).1,
        abs_of_nonneg (hd.density.bounded _).1]
      exact mul_le_mul (hb _ _).2 (hd.density.bounded _).2
        (hd.density.bounded _).1 (Real.exp_pos _).le
    · exact (integrable_exp_neg_mul_sq hγ).mul_const _
    · refine ae_of_all _ fun a => ?_
      have ht : Tendsto (fun R : ℝ => R*branch C (a/R)) atTop
          (comap (fun b : ℝ => |b|) atTop) := tendsto_comap_iff.mpr (branch_abs_atTop C a)
      exact ((hl a).comp ht).mul (hd.density.continuous.tendsto.comp (tendsto_id.const_div_atTop a))
  rw [integral_mul_const] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  simpa only [J,abs_of_pos hR,smul_eq_mul,mul_div_cancel₀ _ hR.ne'] using
    Measure.integral_comp_div (fun s => F (R*s,R*branch C s)*p s) R

private theorem weighted_kernel (hd : DensityBand C w ε B p)
    (hn : ∀ β, 0 ≤ w β) (hi : (∫ β, w β) = 1)
    {F : ℝ × ℝ → ℝ} {g : ℝ → ℝ} (hm : Measurable F) (hγ : 0 < γ)
    (hb : ∀ a b, F (a,b) ∈ Icc 0 (Real.exp (-γ*a^2)))
    (hl : ∀ a, Tendsto (fun b => F (a,b)) (comap (fun b : ℝ => |b|) atTop) (𝓝 (g a))) :
    Tendsto (fun R : ℝ => R * ∫ β, F (R*(coefficient C β).1,R*(coefficient C β).2)*w β)
      atTop (𝓝 ((∫ a, g a)*p 0)) := by
  have ht := band_kernel hd hm hγ hb hl
  have hu := ht.add (tail_vanishes zero_le_one (mul_pos hγ (sq_pos_of_pos hd.pos)))
  rw [add_zero] at hu
  let f := fun (R : ℝ) (x : ℝ × ℝ) => F (R*x.1,R*x.2)
  have hf (R) : Measurable (f R) := hm.comp ((measurable_const.mul measurable_fst).prodMk
    (measurable_const.mul measurable_snd))
  have h1 (R x) : f R x ∈ Icc (0:ℝ) 1 :=
    ⟨(hb _ _).1,(hb _ _).2.trans (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le) (sq_nonneg _)))⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht hu ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    exact mul_le_mul_of_nonneg_left (hd.lower hn hi (hf R) (h1 R)) hR.le
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    have h := hd.upper hn hi (hf R) (h1 R) (R := R) zero_le_one hγ
      (fun x => (hb (R*x.1) (R*x.2)).2.trans_eq (one_mul _).symm)
    simpa only [mul_add] using mul_le_mul_of_nonneg_left h hR.le

private theorem total_scale {a L : ℝ} {D : ℝ → ℝ}
    (hl : Tendsto (fun b => b^2 * D b) (comap (fun b : ℝ => |b|) atTop) (𝓝 L)) :
    Tendsto (fun b => (a^2+b^2)*D b) (comap (fun b : ℝ => |b|) atTop) (𝓝 L) := by
  have ht : Tendsto (fun b : ℝ => |b|) (comap (fun b : ℝ => |b|) atTop) atTop :=
    tendsto_comap
  have hu : Tendsto (fun b : ℝ => b^2) (comap (fun b : ℝ => |b|) atTop) atTop := by
    simpa only [Function.comp_def,sq_abs] using (tendsto_pow_atTop two_ne_zero).comp ht
  have hd : Tendsto D (comap (fun b : ℝ => |b|) atTop) (𝓝 0) := by
    apply (hl.div_atTop hu).congr'
    filter_upwards [hu.eventually (eventually_gt_atTop 0)] with b hb
    exact mul_div_cancel_left₀ _ hb.ne'
  have h := (hd.const_mul (a^2)).add hl
  rw [mul_zero,zero_add] at h
  simpa only [add_mul] using h

private theorem scaled_kernel (hd : DensityBand C w ε B p)
    (hn : ∀ β, 0 ≤ w β) (hi : (∫ β, w β) = 1)
    {D : ℝ × ℝ → ℝ} {g : ℝ → ℝ} (hm : Measurable D) {K : ℝ} (hK : 0 < K) (hγ : 0 < γ)
    (hb : ∀ a b, (a^2+b^2)*D (a,b) ∈ Icc 0 (K*Real.exp (-γ*a^2)))
    (hl : ∀ a, Tendsto (fun b => b^2 * D (a,b)) (comap (fun b : ℝ => |b|) atTop) (𝓝 (g a))) :
    Tendsto (fun R : ℝ => R^3 * ∫ β, D (R*(coefficient C β).1,R*(coefficient C β).2)*w β)
      atTop (𝓝 ((∫ a, g a)*p 0)) := by
  let F := fun x : ℝ × ℝ => (x.1^2+x.2^2)*D x/K
  have hf : Measurable F := by unfold F; fun_prop
  have h1 (a b) : F (a,b) ∈ Icc 0 (Real.exp (-γ*a^2)) := by
    exact ⟨div_nonneg (hb a b).1 hK.le,(div_le_iff₀' hK).mpr (hb a b).2⟩
  have h2 (a) : Tendsto (fun b => F (a,b)) (comap (fun b : ℝ => |b|) atTop) (𝓝 (g a/K)) :=
    (total_scale (a := a) (D := fun b => D (a,b)) (hl a)).div_const K
  have h := (weighted_kernel hd hn hi hf hγ h1 h2).const_mul K
  rw [integral_div,← mul_assoc,mul_div_cancel₀ _ hK.ne'] at h
  apply h.congr'
  exact Eventually.of_forall fun R => by
    simp only [← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ fun β => ?_
    have he : (R*(coefficient C β).1)^2+(R*(coefficient C β).2)^2 = R^2 := by
      rw [mul_pow,mul_pow,← mul_add,coefficient_unit,mul_one]
    simp only [F,he]
    field_simp

private theorem advantage_measurable (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (u : Fin (n+2) → ℝ) (hu : colSq u = 1) :
    Measurable (fun x : ℝ × ℝ => 1 - meanPower (knownRule n hα) x.1 x.2 u -
      miss (zStar hα) x.1) := by
  have hg : Measurable (fun x : ℝ × ℝ => (x,u)) := measurable_id.prodMk measurable_const
  have ht (φ : Test (Columns (n+2))) : Measurable (fun x : ℝ × ℝ => missAt φ x u) := by
    have h := (missAt_meas φ).comp hg
    simpa only [Function.uncurry,Function.comp_def] using h
  have he (x : ℝ × ℝ) : missAt (oracle u (zStar hα)) x u = miss (zStar hα) x.1 := by
    rw [missAt,oracle_power u hu,sub_sub_cancel]
  have h := (ht (asTest (knownRule n hα) (n+2))).sub (ht (oracle u (zStar hα)))
  simp only [he] at h
  exact h

/-- `sec:direction`, `sec:dirproof`. From the fixed-shift expansion,
the advantage of knowing the direction averaged under the structural
coefficient density has leading constant `ν z_* p(0)` on the `R³` scale.
Direction invariance permits fixing any unit direction throughout. -/
theorem average_limit (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (C : Coordinates) (hw : Measurable w) (hn : ∀ β, 0 ≤ w β)
    (hi : (∫ β, w β) = 1) (hc : ContinuousAt w C.β₀)
    (u : Fin (n+2) → ℝ) (hu : colSq u = 1)
    (hl : ∀ a : ℝ, Tendsto (fun b => b^2 *
      (1 - meanPower (knownRule n hα) a b u - miss (zStar hα) a))
      (comap (fun b : ℝ => |b|) atTop)
      (𝓝 (((n:ℝ)+1)/2 * (a * (gaussianPDFReal 0 1 (zStar hα - a) -
        gaussianPDFReal 0 1 (zStar hα + a)))))) :
    Tendsto (fun R : ℝ => R^3 * ∫ β, (1 - meanPower (knownRule n hα)
      (R*(coefficient C β).1) (R*(coefficient C β).2) u -
      miss (zStar hα) (R*(coefficient C β).1)) * w β) atTop
      (𝓝 (((n:ℝ)+1) * zStar hα * (|C.r₂/C.r₁| * w C.β₀))) := by
  obtain ⟨ε,B,p,hd⟩ := coefficient_density C hw hn hc
  obtain ⟨K,γ,hK,hγ,hb⟩ := scaled_bound n hα
  let D := fun x : ℝ × ℝ => 1 - meanPower (knownRule n hα) x.1 x.2 u - miss (zStar hα) x.1
  have he (a b : ℝ) : (a^2+b^2)*D (a,b) ∈ Icc 0 (K*Real.exp (-γ*a^2)) := by
    refine ⟨mul_nonneg (by positivity) ?_,hb a b u hu⟩
    have hp : meanPower (knownRule n hα) a b u ≤ 1 - miss (zStar hα) a :=
      (known_direction n hα C (asTest (knownRule n hα) (n+2)) u hu a b (fun _ => le_rfl)).2
    change 0 ≤ 1 - meanPower (knownRule n hα) a b u - miss (zStar hα) a
    linarith only [hp]
  let g := fun a : ℝ => ((n:ℝ)+1)/2 * (a * (gaussianPDFReal 0 1 (zStar hα - a) -
    gaussianPDFReal 0 1 (zStar hα + a)))
  have ht := scaled_kernel hd hn hi (D := D) (g := g)
    (advantage_measurable n hα u hu) hK hγ he hl
  have hg : (∫ a, g a) = ((n:ℝ)+1) * zStar hα := by
    unfold g
    rw [integral_const_mul,integral_lead]
    ring
  rw [hg,hd.value] at ht
  exact ht

end CLRT.Oracle
