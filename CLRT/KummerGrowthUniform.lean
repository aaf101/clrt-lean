module

public import CLRT.KummerGrowthUniformFinite
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Common-neighborhood estimates at every positive index in `eq:Kummerbound`. -/

@[expose] public section
noncomputable section
open Set Filter
namespace CLRT.Kummer

private theorem growth_eventually (S : ℝ) (hS : 0 ≤ S) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ m : ℕ in atTop, ∀ s l c : ℂ, ‖s‖ ≤ S → ‖l‖ ≤ S → ‖c‖ ≤ S →
      a ≤ (l*c/2).re → GrowthEstimates s l c m C := by
  obtain ⟨K,hK,hk⟩ := coefficient_growth S hS ha
  let L := Real.exp (-((S+1)^2/2)) / 8
  let U := 2 * Real.exp ((S+1)^2/2)
  have hl : 0 < L := by unfold L; positivity
  let C := max (1/L) (max U (max K 1))
  have h₁ : 1/L ≤ C := le_max_left _ _
  have h₂ : U ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : max K 1 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hC := (le_max_right K 1).trans h₃
  have hKC := (le_max_left K 1).trans h₃
  have hp := zero_lt_one.trans_le hC
  refine ⟨C,hC,?_⟩
  filter_upwards [growth_argument S (S+1) hS (by positivity) ha,hk] with m hg hcoef
  intro s l c hs hl' hc hr
  obtain ⟨hlo,hup⟩ := hg s _ hs (argument_norm hS hl'
    (hc.trans (le_add_of_nonneg_right zero_le_one))) hr
  constructor
  · have hi : 1/C ≤ L := by
      rw [div_le_iff₀ hp, mul_comm]
      exact (div_le_iff₀ hl).mp h₁
    rw [div_eq_mul_one_div,mul_comm]
    exact (mul_le_mul_of_nonneg_right hi (Real.exp_pos _).le).trans hlo
  · exact hup.trans (mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le)
  · intro j
    exact (hcoef s l c hs hl' hc hr j).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul hKC (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right hKC (Real.sqrt_nonneg _)) _) (by positivity) hp.le)
      (norm_nonneg _))

/-- `eq:Kummerbound`. One constant and one open complex neighborhood suffice
simultaneously for the two-sided comparison and all normalized Taylor
coefficients, for every m ≥ 1. The neighborhood contains every real triple in
the indicated bounded parameter range, including s = −1. -/
theorem growth_uniform (S : ℝ) (hS : 0 ≤ S) {a : ℝ} (ha : 0 < a) :
    ∃ U : Set (ℂ × ℂ × ℂ), IsOpen U ∧
      (∀ s l c : ℝ, -1 ≤ s → 0 ≤ l → 0 ≤ c → |s| < S → l < S → c < S →
        a < l*c/2 → ((s:ℂ),(l:ℂ),(c:ℂ)) ∈ U) ∧
      ∃ C : ℝ, 1 ≤ C ∧ ∀ s l c : ℂ, (s,l,c) ∈ U → ∀ m : ℕ, 1 ≤ m →
        Real.exp (2*Real.sqrt m*(Complex.sqrt (l*c/2)).re) / C ≤ ‖M (s+m) (l*c/2)‖ ∧
        ‖M (s+m) (l*c/2)‖ ≤ C * Real.exp (2*Real.sqrt m*(Complex.sqrt (l*c/2)).re) ∧
        ∀ j : ℕ, ‖iteratedDeriv j (fun z => M (s+m) (l*z/2)) c / (j.factorial:ℂ)‖ ≤
          C * (C*Real.sqrt m)^j * ‖M (s+m) (l*c/2)‖ := by
  obtain ⟨C₁,h₁,hlarge⟩ := growth_eventually S hS ha
  obtain ⟨N,hN⟩ := eventually_atTop.mp hlarge
  obtain ⟨C₂,h₂,hsmall⟩ := growth_finite S a N
  refine ⟨growthDomain S a N,growthDomain_open S a N,fun _ _ _ => growthDomain_real N,
    max C₁ C₂,h₁.trans (le_max_left _ _),?_⟩
  intro s l c h m hm
  have hb : GrowthEstimates s l c m (max C₁ C₂) := by
    rcases lt_or_ge m N with hlt|hge
    · exact (hsmall s l c h m ⟨hm,hlt⟩).mono (zero_lt_one.trans_le h₂) (le_max_right _ _)
    · obtain ⟨hs,hl,hc,hr,_⟩ := h
      exact (hN m hge s l c hs.le hl.le hc.le hr.le).mono (zero_lt_one.trans_le h₁)
        (le_max_left _ _)
  exact ⟨hb.lower,hb.upper,hb.taylor⟩

end CLRT.Kummer
