module

public import CLRT.AnnulusHullOperator
public import CLRT.AnnulusHull
public import CLRT.AnnulusProfileBump
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Higher-order triangular elimination in Appendix F, `sec:rapid`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace CLRT.Annulus
variable {ι : Type*} [Fintype ι]

variable (S : Finset ℝ) (G : ℝ → ι → ℕ → (ℝ → ℝ) → ℝ → ℝ) (p : ℝ → ℝ)
  (R : (ι → ℝ) →ₗ[ℝ] (ℝ → ℝ))

private def correction : ℕ → ℝ → ℝ → ℝ
  | 0 => fun a x => p a * bump x
  | l+1 => fun a x => R (fun i => -∑ j : Fin (l+1), ∑ b ∈ S,
      G b i (l+1-(j:ℕ)) (correction j.val b) x) a
termination_by l => l
decreasing_by
  exact j.isLt


private theorem correction_regular {J : ℕ}
    (hG : ∀ a ∈ S, ∀ i l, 0 < l → l ≤ J → ∀ g, RegularBump g →
      RegularBump (G a i l g)) (l : ℕ) (hl : l ≤ J) :
    ∀ a, RegularBump (correction S G p R l a) := by
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    intro a
    cases l with
    | zero =>
      rw [correction]
      exact regular_bump.const_mul (p a)
    | succ l =>
      rw [correction]
      let A (i : ι) (j : Fin (l+1)) (b : ℝ) :=
        G b i (l+1-(j:ℕ)) (correction S G p R j.val b)
      have hA (i : ι) (j : Fin (l+1)) (b : ℝ) (hb : b ∈ S) : RegularBump (A i j b) :=
        hG b hb i _ (Nat.sub_pos_of_lt j.isLt) ((Nat.sub_le _ _).trans hl) _
          (ih j.val j.isLt (j.isLt.le.trans hl) b)
      let u (i : ι) (x : ℝ) := -∑ j : Fin (l+1), ∑ b ∈ S, A i j b x
      refine regular_linear R (u:=u) (fun i => ?_) a
      have hr (j : Fin (l+1)) := regular_sum S (hA i j)
      have ht := regular_sum (f:=fun j x => ∑ b ∈ S, A i j b x) Finset.univ
        (fun j _ => hr j)
      simpa only [u,neg_one_mul] using ht.const_mul (-1)


omit [Fintype ι] in
private theorem correction_zero_term (D : ℝ → ι → ℝ)
    (h₀ : ∀ a ∈ S, ∀ i f, RegularBump f → ∀ x, G a i 0 f x = D a i * f x)
    (i : ι) (x : ℝ) :
    ∑ a ∈ S, G a i 0 (correction S G p R 0 a) x = (∑ a ∈ S, p a * D a i) * bump x := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [correction,h₀ a ha i _ (regular_bump.const_mul _)]
  ring

omit [Fintype ι] in
private theorem correction_cancel (D : ℝ → ι → ℝ) {J : ℕ}
    (hz : ∀ i, ∑ a ∈ S, p a * D a i = 0)
    (hR : ∀ x i, ∑ a ∈ S, R x a * D a i = x i)
    (h₀ : ∀ a ∈ S, ∀ i f, RegularBump f → ∀ x, G a i 0 f x = D a i * f x)
    (hr : ∀ l ≤ J, ∀ a, RegularBump (correction S G p R l a))
    (l : ℕ) (hl : l ≤ J) (i : ι) (x : ℝ) :
    ∑ a ∈ S, ∑ j ∈ Finset.range (l+1),
      G a i (l-j) (correction S G p R j a) x = 0 := by
  rw [Finset.sum_comm, Finset.sum_range_succ, Nat.sub_self]
  cases l with
  | zero =>
    rw [correction_zero_term S G p R D h₀,hz,zero_mul,Finset.sum_range_zero,zero_add]
  | succ l =>
    let A (i : ι) (j : ℕ) := ∑ a ∈ S,
      G a i (l.succ-j) (correction S G p R j a) x
    let E (i : ι) := -∑ j : Fin (l+1), A i j
    have he (a : ℝ) (ha : a ∈ S) :
        G a i 0 (correction S G p R l.succ a) x = R E a * D a i := by
      rw [h₀ a ha i _ (hr _ hl a),mul_comm,correction]
    rw [Finset.sum_congr rfl he,hR]
    change (∑ j ∈ Finset.range (l+1), A i j) + -(∑ j : Fin (l+1), A i j) = 0
    rw [Fin.sum_univ_eq_sum_range (A i),add_neg_cancel]


/-- `sec:rapid`, F.2. The finite triangular system only needs closure of
the higher coefficients on the regular bump class through the requested order. -/
theorem corrections_finite (J : ℕ) (S : Finset ℝ) (D : ℝ → ι → ℝ)
    (G : ℝ → ι → ℕ → (ℝ → ℝ) → ℝ → ℝ) (p : ℝ → ℝ)
    (R : (ι → ℝ) →ₗ[ℝ] (ℝ → ℝ))
    (hz : ∀ i, ∑ a ∈ S, p a * D a i = 0)
    (hR : ∀ x i, ∑ a ∈ S, R x a * D a i = x i)
    (h₀ : ∀ a ∈ S, ∀ i f, RegularBump f → ∀ x, G a i 0 f x = D a i * f x)
    (hG : ∀ a ∈ S, ∀ i l, 0 < l → l ≤ J → ∀ g, RegularBump g →
      RegularBump (G a i l g)) :
    ∃ f : ℕ → ℝ → ℝ → ℝ, (∀ a x, f 0 a x = p a * bump x) ∧
      (∀ l ≤ J, ∀ a, RegularBump (f l a)) ∧
      ∀ l ≤ J, ∀ i x, ∑ a ∈ S, ∑ j ∈ Finset.range (l+1),
        G a i (l-j) (f j a) x = 0 := by
  have hr := correction_regular S G p R hG
  exact ⟨correction S G p R,fun _ _ => by rw [correction],hr,
    correction_cancel S G p R D hz hR h₀ hr⟩

/-- `sec:rapid`, F.2. The same inverse determines all orders. The
right-hand side at order l uses only profiles of strictly lower order. -/
theorem corrections (S : Finset ℝ) (D : ℝ → ι → ℝ)
    (G : ℝ → ι → ℕ → (ℝ → ℝ) → ℝ → ℝ) (p : ℝ → ℝ)
    (R : (ι → ℝ) →ₗ[ℝ] (ℝ → ℝ))
    (hz : ∀ i, ∑ a ∈ S, p a * D a i = 0)
    (hR : ∀ x i, ∑ a ∈ S, R x a * D a i = x i)
    (h₀ : ∀ a ∈ S, ∀ i f, RegularBump f → ∀ x, G a i 0 f x = D a i * f x)
    (hG : ∀ a ∈ S, ∀ i l, 0 < l → Differential (G a i l)) :
    ∃ f : ℕ → ℝ → ℝ → ℝ, (∀ a x, f 0 a x = p a * bump x) ∧
      (∀ l a, RegularBump (f l a)) ∧
      ∀ l i x, ∑ a ∈ S, ∑ j ∈ Finset.range (l+1),
        G a i (l-j) (f j a) x = 0 := by
  have hr (l : ℕ) := correction_regular S G p R (J:=l)
    (fun a ha i r hp _ _ hf => (hG a ha i r hp).regular hf) l le_rfl
  exact ⟨correction S G p R,fun _ _ => by rw [correction],hr,
    fun l => correction_cancel S G p R D hz hR h₀ (J:=l) (fun j _ => hr j) l le_rfl⟩


/-- `sec:rapid`, F.3. The coordinate omitted at the threshold has leading
profile exactly the bump under the weighted normalization. Its higher-order
terms satisfy the same smoothness and endpoint bounds as the corrections. -/
theorem remaining_term {J : ℕ} (S : Finset ℝ) (d : ℝ → ℝ)
    (G : ℝ → ℕ → (ℝ → ℝ) → ℝ → ℝ) (p : ℝ → ℝ) (f : ℕ → ℝ → ℝ → ℝ)
    (hz : ∑ a ∈ S, p a * d a = 1)
    (hf : ∀ a x, f 0 a x = p a * bump x) (hr : ∀ j ≤ J, ∀ a, RegularBump (f j a))
    (h₀ : ∀ a ∈ S, ∀ g, RegularBump g → ∀ x, G a 0 g x = d a * g x)
    (hG : ∀ a ∈ S, ∀ l, 0 < l → l ≤ J → ∀ g, RegularBump g →
      RegularBump (G a l g)) :
    let A := fun (l : ℕ) (x : ℝ) => ∑ a ∈ S, ∑ j ∈ Finset.range (l+1),
      G a (l-j) (f j a) x
    A 0 = bump ∧ ∀ l ≤ J, RegularBump (A l) := by
  intro A
  constructor
  · ext x
    have h (a : ℝ) (ha : a ∈ S) :
        G a 0 (f 0 a) x = p a * d a * bump x := by
      rw [h₀ a ha _ (hr _ (Nat.zero_le _) a),hf]
      ring
    simp only [A,Nat.zero_add,Finset.sum_range_one,Nat.sub_self]
    rw [Finset.sum_congr rfl h,← Finset.sum_mul,hz,one_mul]
  intro l hl
  apply regular_sum (f:=fun a x => ∑ j ∈ Finset.range (l+1), G a (l-j) (f j a) x)
  intro a ha
  apply regular_sum (f:=fun j => G a (l-j) (f j a))
  intro j hj
  have ht := hr j ((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hl) a
  by_cases he : l-j = 0
  · rw [he,funext (h₀ a ha _ ht)]
    exact ht.const_mul _
  exact hG a ha _ (Nat.pos_of_ne_zero he) ((Nat.sub_le _ _).trans hl) _ ht

end CLRT.Annulus
