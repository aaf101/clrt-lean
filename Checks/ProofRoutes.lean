import CLRT

/-!
# Checking the derivations used in the manuscripts

These applications exercise the estimates on the path drawn in Appendix B.1,
the expansion in D.4 and the annulus bound of working paper Appendix F. They
are independent of the choice of proof in the public classification theorem.
-/

open Set CLRT
noncomputable section
namespace CheckCLRT

/-- The three sides traversed from v to v+iv, to -v+iv, and then to -v. -/
def sides (v : ℝ) (c : ℂ) : Prop :=
  (|c.re| = v ∧ c.im ∈ Icc (0:ℝ) v) ∨ (c.im = v ∧ |c.re| ≤ v)

open CLRT.Sector in
/-- `eq:continuation-sectors`. Specialize the full estimate to all three
segments at once, with a common bound for the second argument. -/
theorem along_segments (n : ℕ) {K : ℝ} (hK : 0 < K) :
    ∃ C H : ℝ, 0 < C ∧ 0 < H ∧ ∀ v : ℝ, H ≤ v → ∀ c, sides v c →
      ∀ X : ℂ, ‖X‖ ≤ K →
      ‖amplitude n (Complex.sqrt c) X - g n X - lambda n (Complex.sqrt c)‖ ≤
        C * (1 + ‖lambda n (Complex.sqrt c)‖) / ‖c‖ := by
  obtain ⟨C,H,hC,hH,h⟩ := continuation_sectors n hK
  refine ⟨C,H,hC,hH,fun v hv c hc => ?_⟩
  rcases hc with ⟨he,hi⟩ | ⟨hi,_⟩
  · exact h c (hv.trans (he.ge.trans (Complex.abs_re_le_norm c))) hi.1
  · have hpos := hH.le.trans hv
    exact h c (hv.trans (hi.ge.trans (Complex.im_le_norm c))) (hpos.trans hi.ge)

/-- `lem:positive` and `eq:profile`. Supply the eigenfunction expansion as
the spectral input to the full dual argument. -/
theorem lemma_one_by_expansion : LemmaOne := by
  intro n α hα ξ c τ hξ hc he hτ hu
  obtain ⟨hl,hr⟩ := lt_min_iff.mp hu
  have hC : 1 < Real.sqrt (c/τ) := by
    rw [Real.lt_sqrt zero_le_one,one_pow,lt_div_iff₀ hτ]
    linarith
  obtain ⟨M,hM,hs⟩ := Eigen.spectral_step hC
  exact dual_of_bounds n hα hξ hc he hτ hu hM (Sector.estimate n)
    (Scale.box_estimates n hα hξ hτ hl) hs
    (Scale.pole_step n hα hc he hτ (by linarith))

/-- Article and working paper `thm:main`, using the preceding proof of Lemma 1. -/
theorem classification_by_expansion (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (C : Coordinates) :
    (¬ Admissible (structuralLaw C (n+1)) (fun θ => θ.1 = C.β₀)
      (asTest (levelRule hα n) (n+1))) ↔ 2 ≤ n+1 :=
  classification_given_lemma_one lemma_one_by_expansion n hα C

/-- Working paper `sec:rapid`. Use the direct annulus bound, including
equality at the critical level, for every inverse power. -/
theorem rapid_by_annuli (C : Coordinates) (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (ht : α ≤ alphaZero) (N : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ R : ℝ, 0 ≤ R → Rates.D C n hα R ≤ B / (1+R)^N :=
  Annulus.rapid C n hα ht N

#print axioms along_segments
#print axioms lemma_one_by_expansion
#print axioms classification_by_expansion
#print axioms rapid_by_annuli

end CheckCLRT
