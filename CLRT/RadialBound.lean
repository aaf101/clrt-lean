module

public import CLRT.SphereODE

@[expose] public section
noncomputable section
open Filter Set Topology
namespace CLRT.Scale

private theorem mono_one {f : ℝ → ℝ}
    (h : ∀ t : ℝ, 1 ≤ t → ∃ d : ℝ, HasDerivAt f d t ∧ 0 ≤ d) :
    MonotoneOn f (Ici 1) := by
  have hd : DifferentiableOn ℝ f (Ici 1) := fun t ht =>
    (h t ht).choose_spec.1.differentiableAt.differentiableWithinAt
  refine monotoneOn_of_deriv_nonneg (convex_Ici _) hd.continuousOn (hd.mono interior_subset) ?_
  intro t ht
  obtain ⟨d, hd, hn⟩ := h t (interior_subset ht)
  rwa [hd.deriv]

private def aux (f : ℝ → ℝ) (p t : ℝ) :=
  Real.exp t * t ^ p * (deriv f t + (p/t - 1) * f t)

private def profile (f : ℝ → ℝ) (p t : ℝ) :=
  Real.exp (-t) * t ^ p * f t

private theorem aux_deriv {f : ℝ → ℝ} {t p : ℝ} (ht : 0 < t)
    (hd : DifferentiableAt ℝ f t) (hdd : DifferentiableAt ℝ (deriv f) t)
    (he : deriv (deriv f) t + 2 * p / t * deriv f t = f t) :
    HasDerivAt (aux f p) (Real.exp t * t ^ p * (p * (p - 1) / t ^ 2) * f t) t := by
  have hq : HasDerivAt (fun x : ℝ => p/x - 1) ((0*t-p*1)/t^2) t :=
    ((hasDerivAt_const t p).div (hasDerivAt_id' t) ht.ne').sub_const _
  have h := ((Real.hasDerivAt_exp t).mul
    (Real.hasDerivAt_rpow_const (p := p) (Or.inl ht.ne'))).mul
    (hdd.hasDerivAt.add (hq.mul hd.hasDerivAt))
  convert h using 1
  · rfl
  simp only [Pi.mul_apply, Pi.add_apply]
  rw [Real.rpow_sub_one ht.ne', eq_sub_of_add_eq he]
  field_simp
  ring

private theorem profile_deriv {f : ℝ → ℝ} {t p : ℝ} (ht : 0 < t)
    (hd : DifferentiableAt ℝ f t) :
    HasDerivAt (profile f p) (Real.exp (-t) * t ^ p *
      (deriv f t + (p/t - 1) * f t)) t := by
  have h := (((hasDerivAt_id' t).neg.exp).mul
    (Real.hasDerivAt_rpow_const (p := p) (Or.inl ht.ne'))).mul hd.hasDerivAt
  convert h using 1
  · rfl
  simp only [Pi.mul_apply, Pi.neg_apply, Real.rpow_sub_one ht.ne']
  field_simp
  ring

/-- `eq:scale`. A lower bound for a positive radial solution that
avoids using the full Laplace equivalent. Multiplication by the
integrating factor exp(t) t^p first gives a sign for the derivative
of exp(-t) t^p f(t). -/
theorem radial_lower {f : ℝ → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hpos : ∀ t, 0 < t → 0 < f t) (h₁ : 0 ≤ deriv f 1)
    (hd : ∀ t, 0 < t → DifferentiableAt ℝ f t)
    (he : ∀ t, 0 < t → DifferentiableAt ℝ (deriv f) t ∧
      deriv (deriv f) t + 2 * p / t * deriv f t = f t) :
    ∃ C : ℝ, 0 < C ∧ ∀ t, 1 ≤ t → C * Real.exp t ≤ t ^ p * f t := by
  have hm : MonotoneOn (aux f p) (Ici 1) := by
    apply mono_one
    intro t ht
    have h := zero_lt_one.trans_le ht
    have hft := hpos t h
    have hpp : 0 ≤ p-1 := sub_nonneg.mpr hp
    have hp' := zero_lt_one.trans_le hp
    exact ⟨_, aux_deriv h (hd t h) (he t h).1 (he t h).2, by positivity⟩
  have ha : 0 ≤ aux f p 1 := by
    have hft := hpos 1 zero_lt_one
    have hpp : 0 ≤ p-1 := sub_nonneg.mpr hp
    simp only [aux, div_one]
    positivity
  have hm' : MonotoneOn (profile f p) (Ici 1) := by
    apply mono_one
    intro t ht
    have h := zero_lt_one.trans_le ht
    have hb : 0 ≤ deriv f t + (p/t - 1) * f t :=
      nonneg_of_mul_nonneg_right (ha.trans (hm (self_mem_Ici) ht ht))
        (show 0 < Real.exp t * t ^ p by positivity)
    exact ⟨_, profile_deriv h (hd t h), by positivity⟩
  refine ⟨profile f p 1, ?_, ?_⟩
  · unfold profile
    have hf := hpos 1 zero_lt_one
    positivity
  intro t ht
  have hi := hm' self_mem_Ici ht ht
  rw [profile, profile, Real.exp_neg t, mul_assoc (Real.exp t)⁻¹,
    ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _)] at hi
  exact hi


/-- `eq:scale`. The specific polynomial lower bound on F' required in
Appendix B.3 follows from the radial ODE in dimension k+2. -/
theorem derivative_lower {k : ℕ} (i : Fin k) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t → C * Real.exp t ≤
      t ^ (((k : ℝ) + 1)/2) * deriv (sphereF i) (t^2) := by
  let j : Fin (k+2) := ⟨0, by omega⟩
  let l : Fin (k+2+2) := ⟨0, by omega⟩
  let f := fun x : ℝ => sphereF j (x^2)
  have hk : (1:ℝ) ≤ k := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have hpk := zero_lt_one.trans_le hk
  have hp : 1 ≤ ((k:ℝ) + 1)/2 := by linarith
  have hf (t : ℝ) (_ht : 0 < t) : 0 < f t := sphereF_pos j (sq_nonneg _)
  have hf₁ : 0 ≤ deriv f 1 := by
    rw [(radial_hasDerivAt j l zero_lt_one).deriv]
    exact div_nonneg (mul_nonneg zero_le_one (sphereF_pos l (sq_nonneg _)).le) (by positivity)
  have hd (t : ℝ) (ht : 0 < t) := (radial_hasDerivAt j l ht).differentiableAt
  obtain ⟨C, hC, hc⟩ := radial_lower hp hf hf₁ hd (fun t ht => by
    have h := radial_ode j ht
    rw [show 2 * (((k:ℝ) + 1)/2) = ((k+2:ℕ):ℝ) - 1 by push_cast; ring]
    exact h)
  refine ⟨C / (2*k), by positivity, fun t ht => ?_⟩
  rw [(sphereF_hasDerivAt i j (sq_pos_of_pos (zero_lt_one.trans_le ht))).deriv,
    div_mul_eq_mul_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hc t ht) (by positivity)

end CLRT.Scale
