module

public import CLRT.ABCParts
public import CLRT.ABCProfiles
public import CLRT.ABCStart
public import CLRT.ABCConsequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Absolute convergence throughout the scale interval

The extension argument is applied simultaneously to the gain and the
four evaluations of the conditional loss. No estimate at an earlier
scale is assumed beyond the initial interval strictly below one.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology CLRT.FirstOrder CLRT.Volterra
namespace CLRT.ABC

variable {C : Coordinates} {n : ℕ} {α : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}
  {ψ : Test (Columns (n+2))} {L v D ε ν c b M N : ℝ}
  {V : Set ℂ} {s F : ℂ → ℂ} {w : ℂ → ℕ → ℝ → ℂ}
  {H₀ : ℂ → ℝ → ℝ → ℂ} {J₀ : ℕ → ℂ → ℝ → ℝ → ℂ}
  {B r δ R P₀ t : ℝ}

private theorem all_regular (hf : Rates.feasible C n hα ψ) (hv : v < 1)
    (hR : 0 < R) (hD : Disks V s ν L M r B) (ht : t ∈ Icc (1:ℝ) L)
    (hN : N ≤ R) (h₀ : P₀ ≤ R)
    (ha : Profile V s (fun z => 1-1/z) ν v b M N H₀)
    (hb : ∀ i ∈ Icc (1:ℕ) 2, Profile V s id ν v b M N (J₀ i)) :
    let A := family (gainPart hf hv δ hR s ν H₀)
      (fun i σ => lossPart n hα ψ hv δ hR s ν (J₀ i) i σ)
    ∀ i, ∀ p ∈ (A i).keep, ((A i).T p).Regular t r b B δ P₀ := by
  intro A i
  have hl (i : ℕ) (hi : i ∈ Icc (1:ℕ) 2) (σ : ℝ) :
      let U := lossPart n hα ψ hv δ hR s ν (J₀ i) i σ
      ∀ p ∈ U.keep, (U.T p).Regular t r b B δ P₀ :=
    fun p hp => (hb i hi).retained_regular (Or.inl rfl) hD ht hN h₀ hp
  cases i with
  | gain => exact fun p hp => ha.retained_regular (Or.inr rfl) hD ht hN h₀ hp
  | firstPlus => exact hl 1 (by constructor <;> norm_num) 1
  | firstMinus => exact hl 1 (by constructor <;> norm_num) (-1)
  | secondPlus => exact hl 2 (by constructor <;> norm_num) 1
  | secondMinus => exact hl 2 (by constructor <;> norm_num) (-1)

private theorem all_tails (hf : Rates.feasible C n hα ψ) (hv : v < 1)
    (hδ : 0 < δ) (hR : 0 < R) (ht : (t:ℂ) ∈ V) (ht' : t ∈ Ioc (0:ℝ) 2)
    (ha : Profile V s (fun z => 1-1/z) ν v b M N H₀)
    (hb : ∀ i ∈ Icc (1:ℕ) 2, Profile V s id ν v b M N (J₀ i)) :
    let A := family (gainPart hf hv δ hR s ν H₀)
      (fun i σ => lossPart n hα ψ hv δ hR s ν (J₀ i) i σ)
    ∀ i, (A i).Tails t := by
  intro A i
  have hl (i : ℕ) (hi : i ∈ Icc (1:ℕ) 2) (σ : ℝ) (hσ : σ ∈ Icc (-1:ℝ) 1) :=
    loss_tails n hα ψ hv hδ hR (hb i hi) ht ht' i hσ
  cases i with
  | gain => exact gain_tails hf hv hδ hR ha ht
  | firstPlus => exact hl 1 (by constructor <;> norm_num) 1 (by norm_num)
  | firstMinus => exact hl 1 (by constructor <;> norm_num) (-1) (by norm_num)
  | secondPlus => exact hl 2 (by constructor <;> norm_num) 1 (by norm_num)
  | secondMinus => exact hl 2 (by constructor <;> norm_num) (-1) (by norm_num)

private theorem integrate (hf : Rates.feasible C n hα ψ)
    (hL : L ∈ Ioo (1:ℝ) 2) (hd : D ∈ Ioo (0:ℝ) 1)
    (he : v*(1+Real.exp ε)<1)
    (h : Branch V s c L) (hw : Solution V F s w c D ν ε)
    (ha : Profile V s (fun z => 1-1/z) ν v b M N (fun z => H s w ν D z (n+2)))
    (hb : ∀ i ∈ Icc (1:ℕ) 2, Profile V s id ν v b M N (fun z => Ji s w ν D z i))
    (hg : AnalyticOnNhd ℂ
      (fun z => right n α ψ (clrtLevel n hα).1 (s z) z (exponent ν z) (w z) v D) V) :
    Moments n hα ψ L v := by
  obtain ⟨r,B,hr⟩ := ha.disks h.contains
  obtain ⟨δ,P₀,hδ,h₀,hs⟩ := extend hr.radius ha.lower (ha.upper.trans_le hr.upper) hL.2.le
  let R := max N P₀
  have hR : 0 < R := h₀.trans_le (le_max_right _ _)
  let a := gainPart hf ha.angle.2 δ hR s ν (fun z => H s w ν D z (n+2))
  let b' := fun i σ => lossPart n hα ψ ha.angle.2 δ hR s ν (fun z => Ji s w ν D z i) i σ
  let g := fun z => right n α ψ (clrtLevel n hα).1 (s z) z (exponent ν z) (w z) v D
  have hi (t) (ht : t ∈ Icc (1:ℝ) L) : (t:ℂ) ∈ V := h.contains ⟨t,ht,rfl⟩
  have hinit := start h hw hd ha.angle he ha.pos hL.1.le hf a b' rfl rfl
    (fun _ _ => rfl) (fun _ _ => rfl)
  have ht : L ∈ Icc (1:ℝ) L := ⟨hL.1.le,le_rfl⟩
  have hfin := hs (family a b') g (fun t hu => hg _ (hi t hu))
    (fun t hu => all_regular hf ha.angle.2 hR hr hu (le_max_left _ _) (le_max_right _ _) ha
      (J₀ := fun i z => Ji s w ν D z i) hb)
    (fun t hu => all_tails hf ha.angle.2 hδ hR (hi t hu)
      ⟨zero_lt_one.trans_le hu.1,hu.2.trans hL.2.le⟩ ha (J₀ := fun i z => Ji s w ν D z i) hb)
    hinit L ht
  exact moments_of_integrable hL (hi L ht) hf ha (hb 1 (by norm_num))
    (hfin.1 .gain) (hfin.1 .firstPlus)

/-- `sec:logproof`. For each endpoint strictly below two, the
two moments hold throughout their stated open ranges. -/
theorem moments_at (ha : α < alphaZero) (hf : Rates.feasible C n hα ψ)
    (hL : L ∈ Ioo (1:ℝ) 2) (hd : D ∈ Ioo (0:ℝ) 1) (hd' : L-1 < D)
    (hv : v ∈ Ioo (0:ℝ) (1/2)) (hv' : 1-1/L < v)
    (hε : 0 < ε) (he : v*(1+Real.exp ε)<1) :
    Moments n hα ψ L v := by
  obtain ⟨U,s,w,h,hw,ho,hg⟩ := right_exists n hα ha hL hd hd' hv hv' hε he
  have hν : 0 < (n:ℝ)+1 := by positivity
  obtain ⟨V,hV,hi,hu,b,M,N,hA,hB⟩ :=
    lag_profiles (n+2) h hw hd hν hv.1 he (fun z hz => (ho z hz).1)
  exact integrate hf hL hd he (h.restrict hV hi hu) (hw.restrict hu) hA hB
    ((hg ψ (clrtLevel n hα).1).mono hu)

/-- Appendix `sec:logproof`. Both integrability inputs to the
upper bounds in `thm:log`, with no further assumption on competitors. -/
theorem moments (C : Coordinates) (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (ha : α < alphaZero) :
    AngularMixture.AngularIntegrable C n hα ∧ ∀ ψ, Rates.feasible C n hα ψ →
      ∀ l ∈ Ioo (1:ℝ) 2, Integrable (Upper.loss n hα ψ l) (columnsLaw 0 0) := by
  apply integrable_of_moments C n hα
  intro ψ hf L D v ε hL hd hd' hv hv' hε he
  exact moments_at ha hf hL hd hd' hv hv' hε he

end CLRT.ABC
