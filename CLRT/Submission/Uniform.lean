module

public import CLRT.ABCStart
public import CLRT.ABCProfiles
import all CLRT.ABCMoments
import CLRT.UpperUniformLoss
import Mathlib.Tactic.Positivity

/-!
# Absolute integrals in S.4.5

Keep the lag-integrated gain and all four conditional loss terms of
`eq:ABC` separate. The sign of each kernel may vary. Its dependence
on the competitor is through a nonnegative gain or absolute disagreement,
so the mixture argument also bounds the integrals of the norms.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory CLRT.FirstOrder CLRT.Volterra CLRT.ABC
namespace CLRT.Submission.Supplement

variable {n : ℕ} {α : ℝ} {hα : α ∈ Ioo (0:ℝ) 1} {C : Coordinates}
  {V : Set ℂ} {s F : ℂ → ℂ} {w : ℂ → ℕ → ℝ → ℂ}
  {L v D ε ν c b M N : ℝ}

/-- The two measures in `eq:ABC`, indexed by the five summands. -/
def sideLaw (n : ℕ) (v : ℝ) : (i : Side) → Measure (Space n i)
  | .gain => gainLaw (n+2) v
  | .firstPlus => lossLaw (n+2) v
  | .firstMinus => lossLaw (n+2) v
  | .secondPlus => lossLaw (n+2) v
  | .secondMinus => lossLaw (n+2) v

/-- The original integrands of `eq:ABC` after integrating in ξ, with no cutoffs
on the arguments Q or P and no small-angle truncation. -/
def sideKernel (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (s : ℂ → ℂ)
    (w : ℂ → ℕ → ℝ → ℂ) (ν D : ℝ) (ψ : Test (Columns (n+2))) :
    (i : Side) → Space n i → ℂ → ℂ
  | .gain => gainSide ψ (clrtLevel n hα).1 s (fun z => H s w ν D z (n+2))
  | .firstPlus => lossSide n hα ψ s (fun z => Ji s w ν D z 1) 1 1
  | .firstMinus => lossSide n hα ψ s (fun z => Ji s w ν D z 1) 1 (-1)
  | .secondPlus => lossSide n hα ψ s (fun z => Ji s w ν D z 2) 2 1
  | .secondMinus => lossSide n hα ψ s (fun z => Ji s w ν D z 2) 2 (-1)

private theorem loss_component (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (ψ : ℕ → Test (Columns (n+2))) (j i : ℕ) (σ : ℝ)
    (s : ℂ → ℂ) (K : ℂ → ℝ → ℝ → ℂ) (p : Columns (n+2) × ℝ × ℝ × ℝ) (z : ℂ) :
    Rates.weight j * ‖lossSide n hα (ψ j) s K i σ p z‖ ≤
      ‖lossSide n hα (Rates.mix ψ) s K i σ p z‖ := by
  have hb : (clrtLevel n hα).1.Binary :=
    fun x => clrt_binary (knownCritical_measurable n hα) (statistic x)
  have hh := Rates.component_le_disagreement (Measure.dirac p.1) ψ hb j
  simp only [Rates.disagreement, integral_dirac] at hh
  simp only [lossSide, lossFactor, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_div, abs_abs, ← mul_assoc, mul_div_assoc']
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hh (abs_nonneg _)) (abs_nonneg _)) (abs_nonneg _))
      (norm_nonneg _)) (norm_nonneg _)

private theorem side_component (ψ : ℕ → Test (Columns (n+2)))
    (hf : ∀ j, Rates.feasible C n hα (ψ j)) (j : ℕ)
    (s : ℂ → ℂ) (w : ℂ → ℕ → ℝ → ℂ) (ν D : ℝ) (i : Side) (p : Space n i) (z : ℂ) :
    Rates.weight j * ‖sideKernel n hα s w ν D (ψ j) i p z‖ ≤
      ‖sideKernel n hα s w ν D (Rates.mix ψ) i p z‖ := by
  cases i with
  | gain =>
    change (Fin (n+2) → ℝ) × ℝ at p
    have hw (a b : ℝ) := Rates.component_le_gain (columnsLaw (a • p.1) (b • p.1))
      ψ (clrtLevel n hα).1 (fun i => sub_nonneg.mpr (Oracle.all_shifts C
        (known_clrt_condSimilar n hα) (hf i) p.1 a b)) j
    have hn (τ) (hτ : Rates.feasible C n hα τ) :
        0 ≤ AngularMixture.signedGain τ (clrtLevel n hα).1 p.1 p.2 :=
      AngularMixture.signedGain_nonneg hτ _ _
    simp only [sideKernel, gainSide, gainFactor, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_div, abs_of_nonneg (hn _ (hf j)),
      abs_of_nonneg (hn _ (Upper.mix_feasible ψ hf)), ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [mul_div_assoc']
    apply div_le_div_of_nonneg_right _ (abs_nonneg _)
    unfold AngularMixture.signedGain
    rw [mul_div_assoc', mul_add]
    exact div_le_div_of_nonneg_right (add_le_add (hw _ _) (hw _ _)) two_pos.le
  | firstPlus => exact loss_component n hα ψ j 1 1 s (fun u => Ji s w ν D u 1) p z
  | firstMinus => exact loss_component n hα ψ j 1 (-1) s (fun u => Ji s w ν D u 1) p z
  | secondPlus => exact loss_component n hα ψ j 2 1 s (fun u => Ji s w ν D u 2) p z
  | secondMinus => exact loss_component n hα ψ j 2 (-1) s (fun u => Ji s w ν D u 2) p z

/-- Absolute convergence of all five terms and the continued identity
`eq:ABC`, before taking a bound over competitors. -/
private theorem continued (ψ : Test (Columns (n+2))) (hf : Rates.feasible C n hα ψ)
    (hL : L ∈ Ioo (1:ℝ) 2) (hd : D ∈ Ioo (0:ℝ) 1) (he : v*(1+Real.exp ε)<1)
    (h : Branch V s c L) (hw : Solution V F s w c D ν ε)
    (ha : Profile V s (fun z => 1-1/z) ν v b M N (fun z => H s w ν D z (n+2)))
    (hb : ∀ i ∈ Icc (1:ℕ) 2, Profile V s id ν v b M N (fun z => Ji s w ν D z i))
    (hg : AnalyticOnNhd ℂ
      (fun z => right n α ψ (clrtLevel n hα).1 (s z) z (exponent ν z) (w z) v D) V)
    (t : ℝ) (ht : t ∈ Icc (1:ℝ) L) :
    (∀ i, Integrable (fun p => sideKernel n hα s w ν D ψ i p t) (sideLaw n v i)) ∧
    (∑ i, ∫ p, sideKernel n hα s w ν D ψ i p t ∂sideLaw n v i) =
      right n α ψ (clrtLevel n hα).1 (s t) t (exponent ν t) (w t) v D := by
  obtain ⟨r,B,hr⟩ := ha.disks h.contains
  obtain ⟨δ,P₀,hδ,h₀,hs⟩ := ABC.extend hr.radius ha.lower (ha.upper.trans_le hr.upper) hL.2.le
  have hR : 0 < max N P₀ := h₀.trans_le (le_max_right _ _)
  let a := gainPart hf ha.angle.2 δ hR s ν (fun z => H s w ν D z (n+2))
  let b' := fun i σ => lossPart n hα ψ ha.angle.2 δ hR s ν (fun z => Ji s w ν D z i) i σ
  let g := fun z => right n α ψ (clrtLevel n hα).1 (s z) z (exponent ν z) (w z) v D
  have hi (x) (hx : x ∈ Icc (1:ℝ) L) : (x:ℂ) ∈ V := h.contains ⟨x,hx,rfl⟩
  have hfin := hs (family a b') g (fun x hx => hg _ (hi x hx))
    (fun x hx => ABC.all_regular hf ha.angle.2 hR hr hx (le_max_left _ _) (le_max_right _ _) ha
      (J₀ := fun i z => Ji s w ν D z i) hb)
    (fun x hx => ABC.all_tails hf ha.angle.2 hδ hR (hi x hx)
      ⟨zero_lt_one.trans_le hx.1,hx.2.trans hL.2.le⟩ ha (J₀ := fun i z => Ji s w ν D z i) hb)
    (start h hw hd ha.angle he ha.pos hL.1.le hf a b' rfl rfl (fun _ _ => rfl)
      (fun _ _ => rfl)) t ht
  constructor
  · intro i
    have hh := hfin.1 i
    cases i <;> exact hh
  · refine Eq.trans (Finset.sum_congr rfl ?_) hfin.2
    intro i _
    cases i <;> rfl

/-- S.4.5 (`sec:logproof`, `eq:ABC`), last paragraph. A single branch and
solution of `lem:flat` work throughout [1, Λ]. At each real scale in this
closed interval, one constant bounds the sum of the five integrals of norms
over all feasible tests. In particular this bounds every large-argument
restriction, including the regions retained for `lem:singularity`. -/
theorem uniform_abc (C : Coordinates) (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (ha : α < alphaZero) (hL : L ∈ Ioo (1:ℝ) 2)
    (hd : D ∈ Ioo (0:ℝ) 1) (hd' : L-1 < D)
    (hv : v ∈ Ioo (0:ℝ) (1/2)) (hv' : 1-1/L < v)
    (hε : 0 < ε) (he : v*(1+Real.exp ε)<1) :
    let c := zStar hα^2
    let ν := (n:ℝ)+1
    ∃ V s w, Branch V s c L ∧ Solution V (Laplace.C₀ n hα) s w c D ν ε ∧
      ∀ t ∈ Icc (1:ℝ) L, ∃ B : ℝ, 0 < B ∧ ∀ ψ, Rates.feasible C n hα ψ →
        (∀ i, Integrable (fun p => sideKernel n hα s w ν D ψ i p t) (sideLaw n v i)) ∧
        (∑ i, ∫ p, sideKernel n hα s w ν D ψ i p t ∂sideLaw n v i) =
          right n α ψ (clrtLevel n hα).1 (s t) t (exponent ν t) (w t) v D ∧
        (∑ i, ∫ p, ‖sideKernel n hα s w ν D ψ i p t‖ ∂sideLaw n v i) ≤ B := by
  intro c ν
  obtain ⟨U,s,w,h,hw,ho,hg⟩ := right_exists n hα ha hL hd hd' hv hv' hε he
  have hν : 0 < ν := by unfold ν; positivity
  obtain ⟨V,hV,hi,hu,b,M,N,hA,hB⟩ :=
    lag_profiles (n+2) h hw hd hν hv.1 he (fun z hz => (ho z hz).1)
  have h' := h.restrict hV hi hu
  have hw' := hw.restrict hu
  refine ⟨V,s,w,h',hw',?_⟩
  intro t ht
  have hc (ψ) (hf : Rates.feasible C n hα ψ) :=
    continued ψ hf hL hd he h' hw' hA hB ((hg ψ (clrtLevel n hα).1).mono hu) t ht
  have hside (i : Side) := Upper.uniform_integrals (C := C) (n := n) (hα := hα)
    (sideLaw n v i) (fun ψ p => ‖sideKernel n hα s w ν D ψ i p t‖)
    (fun ψ hf => ((hc ψ hf).1 i).norm)
    (fun ψ hf j p => side_component ψ hf j s w ν D i p t)
  choose A hApos hbound using hside
  refine ⟨∑ i, A i, Finset.sum_pos (fun i _ => hApos i) ⟨.gain, Finset.mem_univ _⟩,?_⟩
  intro ψ hf
  exact ⟨(hc ψ hf).1,(hc ψ hf).2,Finset.sum_le_sum (fun i _ => (hbound i ψ hf).2)⟩

end CLRT.Submission.Supplement
