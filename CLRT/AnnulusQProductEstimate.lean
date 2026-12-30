module

public import CLRT.AnnulusQMultiplier
public import CLRT.AnnulusCriticalSeriesDefs
public import CLRT.AnnulusHullConvolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Weighted finite series multiplication in Appendix F, `sec:rapid`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace CLRT.Annulus
open Finset (range)
open scoped ContDiff
variable {J : ℕ}

namespace Critical
variable {n m : ℕ}

private def evalSum (J : ℕ) (t : ℝ) (a : ℕ → ℝ) :=
  ∑ i ∈ range (J+1), t^i * a i

private def total (J : ℕ) (a : ℕ → ℝ) := ∑ i ∈ range (J+1), |a i|

private theorem evalSum_bound (J : ℕ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (a : ℕ → ℝ) : |evalSum J t a| ≤ total J a := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [abs_mul,abs_of_nonneg (pow_nonneg ht.1 _)]
  exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ ht.1 ht.2)

private theorem evalSum_product (J : ℕ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (a b : ℕ → ℝ) :
    |evalSum J t a * evalSum J t b -
      evalSum J t (fun j => ∑ i ∈ range (j+1), a i * b (j-i))| ≤
    total J a * total J b * t^(J+1) := by
  have he : evalSum J t a * evalSum J t b =
      ∑ i ∈ range (J+1), t^i * ∑ l ∈ range (J+1), t^l * (a i * b l) := by
    unfold evalSum
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
  have he' : total J a * total J b =
      ∑ i ∈ range (J+1), ∑ l ∈ range (J+1), |a i * b l| := by
    unfold total
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum,abs_mul]
  rw [he,he']
  exact convolution_error J ht (fun i l => a i * b l)


private theorem product_error {t w u v C D K : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hw : 0 ≤ w)
    (hC : 0 < C) (_hD : 0 < D) (a b : ℕ → ℝ)
    (ha : |u - evalSum J t a| ≤ C*t^(J+1))
    (hb : |v - evalSum J t b| * w ≤ D*t^(J+1)) (hk : total J b * w ≤ K) :
    |u*v - evalSum J t (fun j => ∑ i ∈ range (j+1), a i * b (j-i))| * w ≤
      ((C+total J a)*D + C*K + total J a*K)*t^(J+1) := by
  let X := evalSum J t a
  let Y := evalSum J t b
  let Z := evalSum J t (fun j => ∑ i ∈ range (j+1), a i * b (j-i))
  let M := total J a
  let s := t^(J+1)
  have hm : 0 ≤ M := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hs : 0 ≤ s := pow_nonneg ht.1 _
  have hu : |u| ≤ C+M := by
    rw [← sub_add_cancel u X]
    exact (abs_add_le _ _).trans (add_le_add (ha.trans
      (mul_le_of_le_one_right hC.le (pow_le_one₀ ht.1 ht.2))) (evalSum_bound J ht a))
  have h₁ : |u*v - u*Y| * w ≤ (C+M)*D*s := by
    rw [← mul_sub,abs_mul,mul_assoc,mul_assoc (C+M)]
    exact mul_le_mul hu hb (mul_nonneg (abs_nonneg _) hw) (add_nonneg hC.le hm)
  have h₂ : |u*Y-X*Y| * w ≤ C*K*s := by
    rw [← sub_mul,abs_mul,mul_assoc,mul_right_comm C]
    exact mul_le_mul ha ((mul_le_mul_of_nonneg_right (evalSum_bound J ht b) hw).trans hk)
      (mul_nonneg (abs_nonneg _) hw) (mul_nonneg hC.le hs)
  have h₃ : |X*Y-Z| * w ≤ M*K*s := by
    apply (mul_le_mul_of_nonneg_right (evalSum_product J ht a b) hw).trans
    rw [mul_right_comm _ _ w,mul_assoc (total J a) (total J b)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk hm) hs
  have h₄ := mul_le_mul_of_nonneg_right (abs_sub_le (u*v) (u*Y) (X*Y)) hw
  have h₅ := mul_le_mul_of_nonneg_right (abs_sub_le (u*v) (X*Y) Z) hw
  change |u*v-Z| * w ≤ ((C+M)*D + C*K + M*K)*s
  linarith only [h₁,h₂,h₃,h₄,h₅]


def UniformExpansion (n J : ℕ) (F : (ℝ → ℝ) → ℝ → ℝ → ℝ → ℝ)
    (G : ℕ → (ℝ → ℝ) → ℝ → ℝ) : Prop :=
  ∀ f, RegularProfile (n+1) f → ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℝ in atTop,
    ∀ x ≥ (1/2:ℝ), ∀ l ≥ 2*x,
      |F f B l x - ∑ j ∈ range (J+1), (1/B^2)^j * G j f x| * x^(n+1) ≤
        C*(1/(B*x)^2)^(J+1)

private def combine (a : ℕ → ℝ) (A : ℕ → (ℝ → ℝ) → ℝ → ℝ)
    (j : ℕ) (f : ℝ → ℝ) (x : ℝ) :=
  (∑ i ∈ range (j+1), a i * A (j-i) f x) / x^(2*j)

private theorem collect_powers (J : ℕ) (a : ℕ → ℝ)
    (A : ℕ → (ℝ → ℝ) → ℝ → ℝ) (f : ℝ → ℝ) (B x : ℝ) :
    (∑ j ∈ range (J+1), (1/B^2)^j * combine a A j f x) =
      evalSum J (1/(B*x)^2) (fun j => ∑ i ∈ range (j+1), a i * A (j-i) f x) := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [combine,mul_pow,div_mul_eq_div_div,div_pow _ (x^2),pow_mul]
  ring

private theorem scaled_event {P : ℝ → Prop} (h : ∀ᶠ q : ℝ in atTop, P q) :
    ∀ᶠ B : ℝ in atTop, ∀ x ≥ (1/2:ℝ), P ((B*x)^2) ∧ 1/(B*x)^2 ∈ Icc (0:ℝ) 1 := by
  obtain ⟨q,hq⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (2*q)] with B hB hB' x hx
  have hu : B/2 ≤ B*x := by nlinarith
  have ht : 1 ≤ B*x := by linarith
  have hq' : q ≤ (B*x)^2 := by nlinarith
  exact ⟨hq _ hq',by positivity,div_le_one_of_le₀ (one_le_pow₀ ht) (sq_nonneg _)⟩


private theorem total_bound {A : ℕ → (ℝ → ℝ) → ℝ → ℝ}
    (h : ∀ j f, RegularProfile (n+1) f → RegularProfile (n+1) (A j f))
    (J : ℕ) {f : ℝ → ℝ} (hf : RegularProfile (n+1) f) :
    ∃ K : ℝ, 0 < K ∧ ∀ x ≥ (0:ℝ), total J (fun j => A j f x)*x^(n+1) ≤ K := by
  choose C hC hb using fun j => (h j f hf).uniform 0
  let M := ∑ i ∈ range (J+1), C i
  have hm : 0 ≤ M := Finset.sum_nonneg fun i _ => (hC i).le
  refine ⟨M+1,by positivity,fun x hx => ?_⟩
  apply le_trans _ (le_add_of_nonneg_right one_pos.le)
  rw [total,Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => by simpa using hb i x hx

/-- `sec:rapid`, F.3. The factors x^(−2j) in the scalar expansion
become additional decay in the combined differential coefficients. -/
theorem weighted_series {m : ℕ} {u : ℝ → ℝ} {d : ℝ}
    (hu : ScalarSeries J u d) (h : HeatSeries n J m) :
    ∃ G : ℕ → (ℝ → ℝ) → ℝ → ℝ,
      (∀ j f, RegularProfile (n+1) f → RegularProfile (n+1+2*j) (G j f)) ∧
      (∀ f, RegularProfile (n+1) f → ∀ x : ℝ,
        (m = 0 → G 0 f x = d * f x) ∧ (m = 1 → G 0 f x = d * (x*deriv f x)) ∧
        (d = 0 → G 0 f x = 0)) ∧
      UniformExpansion n J (fun f B l x => u ((B*x)^2) * heatScale n m f B l x) G := by
  obtain ⟨a,ha,C,hC,hc⟩ := hu
  obtain ⟨A,hA,h₀,hb⟩ := h
  refine ⟨combine a A,?_,?_,?_⟩
  · intro j f hf
    apply RegularProfile.divPow
    exact regular_profile_sum _ _ (f:=fun i x => a i * A (j-i) f x)
      (fun i _ => (hA _ f hf).const_mul _)
  · intro f hf x
    simp only [combine,Nat.zero_add,Finset.sum_range_one,Nat.sub_self,ha,Nat.mul_zero,pow_zero,div_one]
    obtain ⟨h₁,h₂⟩ := h₀ f hf x
    exact ⟨fun h' => by rw [h₁ h'],fun h' => by rw [h₂ h'],fun h' => by rw [h',zero_mul]⟩
  intro f hf
  obtain ⟨D,hD,hd⟩ := hb f hf
  obtain ⟨K,hK,hk⟩ := total_bound hA J hf
  have hm : 0 ≤ total J a := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨(C+total J a)*D + C*K + total J a*K,by positivity,?_⟩
  filter_upwards [scaled_event hc,eventually_ge_atTop (2:ℝ)] with B hB hb' x hx l hl
  rw [collect_powers]
  obtain ⟨hp,ht⟩ := hB x hx
  have hx' : 0 ≤ x := by linarith
  exact product_error ht (pow_nonneg hx' (n+1)) hC hD a (fun i => A i f x)
    hp (hd B hb' x hx l hl) (hk x hx')

end Critical
end CLRT.Annulus
