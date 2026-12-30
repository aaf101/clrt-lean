module

public import CLRT.ExactFavorCentral
public import CLRT.ExactFavorMoving
public import CLRT.FavorMixPurify
import all CLRT.FavorMixPositive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choosing the three components of the equal mixture in `sec:angular`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff
namespace CLRT.ExactFavor
open Real

open Favor FirstOrder Oracle
variable {a b B d r t ε α z C c γ L x : ℝ} {n : ℕ} {u : Fin (n+2) → ℝ}

open Rates (gain)

private theorem choose_scales {hα : α ∈ Ioo (0:ℝ) 1} (ht : alphaZero < α) :
    ∃ H η ℓ : ℝ, zStar hα^2 < H ∧ H < η ∧ η ∈ Ico (1/2:ℝ) 1 ∧
      ℓ ∈ Ioo (0:ℝ) (1/4) ∧ 3*ℓ*η < (1-η)^2/2 := by
  obtain ⟨H,hH,hu⟩ := exists_between ((threshold_regimes hα).2.2.mp ht)
  obtain ⟨η,hη,hη'⟩ := exists_between (max_lt hu (by norm_num : (1:ℝ)/2 < 1))
  have h₀ := (le_max_left _ _).trans_lt hη
  have hp := ((sq_nonneg _).trans_lt hH).trans h₀
  have hq : 0 < 1-η := sub_pos.mpr hη'
  obtain ⟨ℓ,hℓ,hg⟩ := exists_between (show 0 < min (1/4:ℝ) ((1-η)^2/2/(3*η)) by positivity)
  obtain ⟨hx,hy⟩ := lt_min_iff.mp hg
  exact ⟨H,η,ℓ,hH,h₀,⟨((le_max_right _ _).trans_lt hη).le,hη'⟩,
    ⟨hℓ,hx⟩,by linarith only [(lt_div_iff₀ (by positivity : 0 < 3*η)).mp hy]⟩


private theorem choose_epsilon {K M c₁ c₂ η : ℝ} (hK : 0 < K) (hM : 0 < M)
    (h₁ : 0 < c₁) (h₂ : 0 < c₂) (hη : 0 < η) :
    ∃ ε ∈ Ioc (0:ℝ) η, ε*K < c₁/4 ∧ ε*K < c₂/4 ∧ ε*K < M/2 := by
  obtain ⟨ε,hε,hl,hr⟩ := Favor.choose_weight (lt_min h₁ h₂) hM hK
  have hv := mul_le_mul_of_nonneg_right (min_le_left ε η) hK.le
  refine ⟨min ε η,⟨lt_min hε hη,min_le_right _ _⟩,?_,?_,hv.trans_lt hr⟩
  · linarith only [hl,hv,min_le_left c₁ c₂]
  · linarith only [hl,hv,min_le_right c₁ c₂]


private theorem positive {K M c₁ c₂ I H D : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (h₁ : 0 < c₁) (h₂ : 0 < c₂)
    (hM : 0 < M) (he : 0 < ε) (hk : ε*K < c₁/4) (hk' : ε*K < c₂/4) (hm : ε*K < M/2)
    (hi : 0 < I)
    (hi₁ : a ≤ 3*b → L ≤ b → c₁*a^2*exp (-(a^2)/2)*cosh (a*z)/(1+b)^4 ≤ I)
    (hi₂ : a ≤ 3*b → c₂*a^2*exp (-(a^2)/2)*cosh (a*z)/(1+b)^4 ≤ I)
    (hh₀ : b ≤ L → 0 ≤ H)
    (hh₁ : a ≤ 3*b → -(c₁/2*a^2*exp (-(a^2)/2)/(1+b)^4) ≤ H)
    (hh₂ : 3*b ≤ a → M*a^2*exp (-(a^2)/2+K*a) ≤ H)
    (hd : -(ε*(K*a^2*exp (-(a^2)/2+K*a))) ≤ D)
    (hd' : a ≤ 3*b → -(ε*(K*a^2*exp (-(a^2)/2)*cosh (a*z)/(1+b)^4)) ≤ D) :
    0 < I+H ∧ 0 < I+H+D := by
  have hr (x : ℝ) (hx : -(ε*x) ≤ D) : -x ≤ D/ε := by
    rw [le_div_iff₀ he,neg_mul,mul_comm];exact hx
  rw [← mul_div_cancel₀ D he.ne']
  rcases le_total a (3*b) with hab|hab
  · rcases le_total L b with h|h
    · exact Favor.inside ha hb h₁ he hk (hi₁ hab h) (hh₁ hab) (hr _ (hd' hab))
    exact Favor.inside ha hb h₂ he hk' (hi₂ hab)
      ((neg_nonpos.mpr (by positivity)).trans (hh₀ h)) (hr _ (hd' hab))
  exact Favor.outside ha hM he hm hi (hh₂ hab) (hr _ hd)


/-- The invariant and moving slopes share an activation threshold. The
directional perturbation is fixed last, as in `sec:angular`. All three
components carry unit weight before normalization. -/
theorem components (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ht : alphaZero < α) :
    ∃ (ψ χ : Test Data) (ε L K : ℝ),
      let ρ := dirRule n hα (G n) (G_measurable n) ε L
      ψ.Binary ∧ χ.Binary ∧ CondSimilar α (asTest ψ (n+2)) ∧
      CondSimilar α (asTest χ (n+2)) ∧ SmallDirectional n hα ρ K ε ∧
      ∀ a b : ℝ, a ≠ 0 → ∀ u : Fin (n+2) → ℝ, colSq u = 1 →
        let μ := columnsLaw (a • u) (b • u)
        let φ := (clrtLevel n hα).1
        let i := gain μ (asTest ψ (n+2)) φ
        let m := gain μ (asTest χ (n+2)) φ
        0 < i+m ∧ 0 < i+m+gain μ ρ φ := by
  obtain ⟨H,η,ℓ,hH,hη,hη',hℓ,hg⟩ := choose_scales (hα:=hα) ht
  obtain ⟨L₀,K,θ,_,hK,hθ,hp⟩ := perturbation n hα
  obtain ⟨c,hc,hI⟩ := SlopeWindow.fixed n hα hH hη hη'
  obtain ⟨L,hψ,hχ⟩ := (hI.and (moving n hα hH hη hη'.2 hℓ hg K (half_pos hc))).exists
  obtain ⟨ψ,hb,hs,hi,h₁,c',hc',h₂⟩ := hψ
  obtain ⟨χ,M,hb',hs',hM,hm⟩ := hχ
  obtain ⟨ε,hε,hk,hk',hm'⟩ := choose_epsilon hK hM hc hc' hθ
  let ρ := dirRule n hα (G n) (G_measurable n) ε L₀
  have h : SmallDirectional n hα ρ K ε := hp ε hε
  refine ⟨ψ,χ,ε,L₀,K,hb,hb',hs,hs',h,?_⟩
  intro a b ha u hu
  have h₀ := abs_pos.mpr ha
  have hv := abs_nonneg b
  obtain ⟨h₃,h₄,h₅⟩ := hm _ _ h₀ hv u hu
  obtain ⟨h₆,h₇⟩ := h.scaled _ _ h₀ hv u hu
  have he := positive h₀ hv hc hc' hM hε.1 hk hk' hm'
    (sub_pos.mpr (hi |a| |b| u hu h₀.ne')) (fun hab hL => h₁ _ _ h₀ hab hL u hu)
    (fun hab => h₂ _ _ h₀.le hv hab u hu) h₃ h₄ h₅ h₆ h₇
  let φ := (clrtLevel n hα).1
  have hφ : (∫ p, φ.reject p ∂columnsLaw (|a| • u) (|b| • u)) =
      ∫ p, φ.reject p ∂columnsLaw (a • u) (b • u) :=
    meanPower_abs (knownRule n hα) a b hu
  unfold φ at hφ
  simp only [meanPower_abs _ a b hu,gain,even_power ρ h.evenS h.evenT u a b,hφ] at he
  exact he

end CLRT.ExactFavor
