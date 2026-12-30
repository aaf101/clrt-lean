module

public import CLRT.OracleIntegral
public import CLRT.OracleCut
public import CLRT.OracleScalar
public import CLRT.OracleAngle

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace CLRT.Oracle
open FirstOrder
open Conditional (gaussian)

variable {α : ℝ}

private theorem perturbation {z w a b ρ s K q : ℝ} (hq : b^2/4 ≤ q)
    (he : q*|z-w| ≤ K) (hρ : ρ ≤ 1) (hl : b^2*(1-ρ) ≤ 4*s) :
    b^2 * (|z-w| + |(|a| * ρ - |a|)|) ≤ 4*K + |a| * (4*s) := by
  rw [mul_add, abs_of_nonpos (sub_nonpos.mpr (mul_le_of_le_one_right (abs_nonneg _) hρ))]
  exact add_le_add (by linarith only [he, mul_le_mul_of_nonneg_right hq (abs_nonneg (z-w))])
    (by linarith only [mul_le_mul_of_nonneg_left hl (abs_nonneg a)])


private theorem conditional_bound (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) {c : ℝ} (hc : 0 < c) :
    ∃ K γ : ℝ, 0 < K ∧ 0 < γ ∧ ∀ a b : ℝ, b ≠ 0 → a^2 ≤ b^2 →
      ∀ u t : Fin (n+2) → ℝ, colSq u = 1 →
      b^2 * (1 - (∫ s, (asTest (knownRule n hα) (n+2)).reject (s,b • u+t)
        ∂gaussian (a • u)) - miss (zStar hα) a) ≤
      K * Real.exp (-γ*a^2) * Real.exp (c*colSq t) := by
  obtain ⟨K,hK,hcut⟩ := cut_rate n hα
  obtain ⟨L,hL,hgood⟩ := good_event K c hK hc
  have hz := (zStar_spec hα).1
  obtain ⟨C,hC,hs⟩ := scalar_rate _ (hz.trans_le (zStar_le_cut n hα))
  let γ : ℝ := min (c/32) (1/32)
  have hg : 0 < γ := by unfold γ; positivity
  refine ⟨max (C*L) (32/c),γ,by positivity,hg,?_⟩
  intro a b hb ha u t hu
  by_cases ht : colSq t ≤ b^2/16
  · let T := b • u+t
    let q := colSq T
    let ρ := |colDot u T| / Real.sqrt q
    let z := Real.sqrt (knownCritical n α q)
    obtain ⟨hq,hd,hr,hl⟩ := angle_control b hb u t hu ht
    have hq' : 0 < q := lt_of_lt_of_le (by positivity) hq
    have hd' : |a|/2 ≤ |a| * ρ := by linarith only [mul_le_mul_of_nonneg_left hd (abs_nonneg a)]
    have hh := hs z (zStar hα) (|a| * ρ) |a|
      ⟨Real.sqrt_nonneg _,cut_upper n hα _⟩ ⟨hz.le,zStar_le_cut n hα⟩
      (abs_nonneg _) hd' (mul_le_of_le_one_right (abs_nonneg _) hr)
    rw [miss_abs _ _ hz.le,sq_abs] at hh
    have hp := perturbation (a := a) hq (hcut _ hq') hr hl
    have h1 := (sub_le_sub (cond_miss n hα a u T hu hq') (le_refl (miss (zStar hα) a))).trans
      ((le_abs_self _).trans hh)
    refine (mul_le_mul_of_nonneg_left h1 (sq_nonneg b)).trans ?_
    rw [mul_left_comm (b^2)]
    refine (mul_le_mul_of_nonneg_left hp (by positivity)).trans ?_
    rw [mul_assoc C]
    refine (mul_le_mul_of_nonneg_left (hgood a (colSq t) γ
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (min_le_right _ _)) hC.le).trans ?_
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.exp_pos _).le) (Real.exp_pos _).le
  · have hm : 0 ≤ miss (zStar hα) a := by rw [miss_eq_prob]; exact measureReal_nonneg
    have hnon : 0 ≤ ∫ s, (asTest (knownRule n hα) (n+2)).reject (s,b • u+t)
        ∂gaussian (a • u) := integral_nonneg fun _ => ((asTest _ _).bounds _).1
    refine (mul_le_of_le_one_right (sq_nonneg b) (by linarith only [hm,hnon])).trans ?_
    exact (bad_event hc hg (min_le_left _ _) ha (le_of_not_ge ht)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.exp_pos _).le) (Real.exp_pos _).le)


private theorem small_shift (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) :
    ∃ K γ : ℝ, 0 < K ∧ 0 < γ ∧ ∀ a b : ℝ, b ≠ 0 → a^2 ≤ b^2 →
      ∀ u : Fin (n+2) → ℝ, colSq u = 1 →
      b^2 * (1 - meanPower (knownRule n hα) a b u - miss (zStar hα) a) ≤
        K * Real.exp (-γ*a^2) := by
  obtain ⟨c,hc,hi⟩ := t_moment (n+2)
  obtain ⟨K,γ,hK,hγ,h⟩ := conditional_bound n hα hc
  let M := ∫ t : Fin (n+2) → ℝ, Real.exp (c * colSq t) ∂gaussian 0
  refine ⟨K*(|M|+1),γ,by positivity,hγ,?_⟩
  intro a b hb ha u hu
  have hb' := integrate_second (asTest (knownRule n hα) (n+2)) (a • u) (b • u)
    (b^2) (miss (zStar hα) a) (hi.const_mul (K * Real.exp (-γ*a^2))) (fun t => h a b hb ha u t hu)
  rw [integral_const_mul] at hb'
  refine hb'.trans ?_
  rw [mul_right_comm K]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one)) hK.le) (Real.exp_pos _).le

/-- `cor:rate`. A uniform bound on the advantage of knowing the direction,
in a form also valid at zero signal. -/
theorem scaled_bound (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) :
    ∃ K γ : ℝ, 0 < K ∧ 0 < γ ∧ ∀ a b : ℝ, ∀ u : Fin (n+2) → ℝ, colSq u = 1 →
      (a^2+b^2) * (1 - meanPower (knownRule n hα) a b u - miss (zStar hα) a) ≤
        K * Real.exp (-γ*a^2) := by
  obtain ⟨K,d,hK,hd,hl⟩ := large_shift n hα
  obtain ⟨L,e,hL,he,hs⟩ := small_shift n hα
  refine ⟨max K (2*L),min d e,by positivity,by positivity,?_⟩
  intro a b u hu
  rcases le_or_gt (b^2) (a^2) with hab | hab
  · exact (hl a b u hu hab).trans (mul_le_mul (le_max_left _ _)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (neg_le_neg (min_le_left _ _)) (sq_nonneg _))) (Real.exp_pos _).le (by positivity))
  · have hb : b ≠ 0 := by rintro rfl; simp at hab; linarith [sq_nonneg a]
    let D := 1 - meanPower (knownRule n hα) a b u - miss (zStar hα) a
    rcases le_or_gt D 0 with hD | hD
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hD).trans (by positivity)
    have h : (a^2+b^2)*D ≤ (2*L)*Real.exp (-e*a^2) := by
      have h₁ : b^2 * D ≤ L*Real.exp (-e*a^2) := hs a b hb hab.le u hu
      linarith only [h₁,mul_le_mul_of_nonneg_right hab.le hD.le]
    exact h.trans (mul_le_mul (le_max_right _ _)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (neg_le_neg (min_le_right _ _)) (sq_nonneg _))) (Real.exp_pos _).le (by positivity))

end CLRT.Oracle
