module

public import CLRT.SmallAngleShell
import all CLRT.UpperDisagreement
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Summing the shell estimates of `sec:logproof`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology CLRT.Volterra CLRT.FirstOrder
namespace CLRT.Upper
open Rates
variable {k n : ℕ} {α j w l γ : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}


variable {R c : ℝ}

private def peak (l c R : ℝ) := (1+l)*(1+c)/4 + R^2/(1+l)
private def radius (R : ℝ) := ⌈16*R^2⌉₊

private theorem peak_bound (hl : 1 < l) (hc : 0 ≤ c) (hj : 0 ≤ j) (R : ℝ) :
    R*Real.sqrt (j+1+c) - (1+l)*j/4 ≤ peak l c R := by
  have hh := sq_nonneg ((1+l)*Real.sqrt (j+1+c) - 2*R)
  rw [sub_sq,mul_pow,Real.sq_sqrt (by positivity)] at hh
  have ht : 0 < 1+l := by linarith
  unfold peak
  field_simp
  linarith

private theorem peak_tail (hl : 1 < l) (hc : 0 ≤ c) (hj : 0 ≤ j)
    (hr : 16*R^2 ≤ j) :
    R*Real.sqrt (j+1+c) - (1+l)*j/4 ≤ peak l c R + -(1/4)*j := by
  have hs : 4*R ≤ Real.sqrt (j+1+c) :=
    le_of_sq_le_sq (by rw [Real.sq_sqrt (by positivity)]; nlinarith) (Real.sqrt_nonneg _)
  have ht : 0 < 1+l := by linarith
  have hh := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (j+1+c))
  rw [← sq _,Real.sq_sqrt (by positivity)] at hh
  unfold peak
  linarith only [mul_le_mul_of_nonneg_right hl.le hj,hh,
    mul_nonneg (show 0 ≤ l by linarith) (show 0 ≤ 1+c by positivity),
    div_nonneg (sq_nonneg R) ht.le]

private def cost (k : ℕ) (R : ℝ) (i : ℕ) :=
  (Finset.range (radius R) : Set ℕ).indicator (fun j => (1+(j:ℝ))^k) i +
    (1+(i:ℝ))^k * Real.exp (-(1/4)*(i:ℝ))

private theorem sum_majorant (hl : 1 < l) (hc : 0 ≤ c) (B : ℝ) (i k : ℕ) :
    (1+(i:ℝ))^k * Real.exp (B*Real.sqrt (i+1+c) - (1+l)*i/4) ≤
      Real.exp (peak l c B) * cost k B i := by
  unfold cost
  by_cases hi : i ∈ (Finset.range (radius B) : Set ℕ)
  · rw [indicator_of_mem hi,mul_add,mul_comm _ ((1+(i:ℝ))^k)]
    exact le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (peak_bound hl hc (by positivity) B))
        (by positivity)) (by positivity)
  · have ht : radius B ≤ i := by simpa using hi
    have hr := (Nat.le_ceil (16*B^2)).trans (Nat.cast_le.mpr ht)
    rw [indicator_of_notMem hi,zero_add,mul_left_comm,← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (peak_tail hl hc (by positivity) hr))
      (by positivity)


private def tail (k : ℕ) (i : ℕ) := (1+(i:ℝ))^k * Real.exp (-(1/4)*(i:ℝ))
private def total (k : ℕ) := ∑' i, tail k i

private theorem tail_sum (k : ℕ) : Summable (tail k) := by
  have h := (summable_nat_add_iff 1).mpr
    (Real.summable_pow_mul_exp_neg_nat_mul k (by norm_num : (0:ℝ) < 1/4))
  apply (h.mul_right (Real.exp (1/4))).congr
  intro i
  unfold tail
  rw [mul_assoc,← Real.exp_add,Nat.cast_add,Nat.cast_one,
    show -(1/4)*((i:ℝ)+1)+1/4 = -(1/4)*(i:ℝ) by ring,add_comm (i:ℝ)]

private theorem total_nonneg (k : ℕ) : 0 ≤ total k := by
  exact tsum_nonneg fun _ => by unfold tail; positivity

private theorem cost_sum (k : ℕ) (B : ℝ) : Summable (cost k B) ∧
    (∑' i, cost k B i) ≤ (2+16*B^2)^(k+1) + total k := by
  let n := radius B
  let head := (Finset.range n : Set ℕ).indicator (fun j => (1+(j:ℝ))^k)
  have hh (i : ℕ) (hi : i ∉ Finset.range n) : head i = 0 := indicator_of_notMem hi _
  have h : Summable head := summable_of_ne_finset_zero hh
  refine ⟨h.add (tail_sum k),?_⟩
  change (∑' i, (head i + tail k i)) ≤ _
  rw [h.tsum_add (tail_sum k),tsum_eq_sum hh]
  apply add_le_add _ le_rfl
  have hc : (n:ℝ) ≤ 16*B^2 + 1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 16*B^2)).le
  have ht (i) (hi : i ∈ Finset.range n) : head i ≤ (2+16*B^2)^k := by
    unfold head
    rw [indicator_of_mem (show i ∈ (Finset.range n : Set ℕ) from hi)]
    have hle : (i:ℝ) < n := Nat.cast_lt.mpr (Finset.mem_range.mp hi)
    exact pow_le_pow_left₀ (by positivity) (by linarith) k
  refine (Finset.sum_le_card_nsmul _ _ _ ht).trans ?_
  rw [nsmul_eq_mul,Finset.card_range,pow_succ' (2+16*B^2) k]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)


private theorem shell_series {f : Columns k → ℝ} {μ : Measure (Columns k)}
    (h : Integrable f μ) :
    HasSum (fun i : ℕ => ∫ p in shell k i, f p ∂μ) (∫ p, f p ∂μ) := by
  have hm : (⋃ i : ℕ, shell k i) = univ := by
    ext p
    simp only [mem_iUnion,mem_univ,iff_true]
    exact ⟨⌊colSq p.2⌋₊,Nat.floor_le (by unfold colSq; positivity),Nat.lt_floor_add_one _⟩
  have hd : Pairwise (Function.onFun Disjoint (fun i : ℕ => shell k i)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro p hi hj
    have ht (m : ℕ) (hu : p ∈ shell k m) : ⌊colSq p.2⌋₊ = m :=
      Nat.floor_eq_iff (by unfold colSq; positivity) |>.mpr hu
    exact hij ((ht i hi).symm.trans (ht j hj))
  simpa only [hm,setIntegral_univ] using
    hasSum_integral_iUnion (s:=fun i : ℕ => shell k i) (fun i => shell_meas k i) hd
      h.integrableOn

private theorem shifted_shell (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (ψ : Test (Columns (n+2))) {a b R j : ℝ} (hR : 0 < R) (he : a^2+b^2 = R^2)
    (u : Fin (n+2) → ℝ) (hu : colSq u = 1) :
    (∫ p in shell (n+2) j,
      positive n hα ψ p * expPair (a • u) (b • u) p ∂columnsLaw 0 0) ≤
      Real.exp (R*Real.sqrt (j+1+knownCritical n α 0)) *
      ∫ p in shell (n+2) j, positive n hα ψ p ∂columnsLaw 0 0 := by
  have hi := (addition n hα ψ).mul_integrable (pair_integrable (a • u) (b • u))
  have hj := (positive_int n hα ψ (columnsLaw 0 0)).integrableOn (s:=shell (n+2) j)
  rw [← integral_const_mul]
  apply integral_mono_ae hi.integrableOn (hj.const_mul _)
  filter_upwards [ae_restrict_mem (shell_meas _ j)] with p hp
  change positive _ _ _ _ * _ ≤ _
  rw [mul_comm (Real.exp _)]
  by_cases h : positive n hα ψ p = 0
  · simp [h]
  apply mul_le_mul_of_nonneg_left _ (positive_mem n hα ψ p).1
  have ht := (linear_bound hR he u p.1 p.2 hu).trans (acceptance_bound n hα ψ p h)
  apply Real.exp_le_exp.mpr
  apply (div_le_iff₀' hR).mp
  exact (Real.le_sqrt_of_sq_le (ht.trans (add_le_add_left hp.2.le _)))


private theorem peak_shifted (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (ψ : Test (Columns (n+2))) {a b R K : ℝ} (hR : 0 < R) (he : a^2+b^2 = R^2)
    (u : Fin (n+2) → ℝ) (hu : colSq u = 1)
    (hl : 1 < l) (hK : 0 < K)
    (hg : ∀ j : ℝ, 0 ≤ j → (∫ p in shell (n+2) j, positive n hα ψ p ∂columnsLaw 0 0) ≤
      K * (1+j)^(n+2) * Real.exp (-(1+l)*j/4)) :
    (∫ p, positive n hα ψ p * expPair (a • u) (b • u) p ∂columnsLaw 0 0) ≤
      K * Real.exp (peak l (knownCritical n α 0) R) * ((2+16*R^2)^(n+3) + total (n+2)) := by
  let c := knownCritical n α 0
  have hc := (critical_positive n hα 0).le
  have hi : Integrable (fun p => positive n hα ψ p * expPair (a • u) (b • u) p)
      (columnsLaw 0 0) := (addition n hα ψ).mul_integrable (pair_integrable _ _)
  obtain ⟨ht,hh⟩ := cost_sum (n+2) R
  have hsum := shell_series hi
  rw [← hsum.tsum_eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh
    (show 0 ≤ K * Real.exp (peak l c R) by positivity))
  rw [← tsum_mul_left]
  refine hsum.summable.tsum_le_tsum (fun i => ?_) (ht.mul_left _)
  refine (shifted_shell (j:=i) n hα ψ hR he u hu).trans
    ((mul_le_mul_of_nonneg_left (hg i (by positivity)) (Real.exp_pos _).le).trans ?_)
  rw [mul_assoc K (Real.exp _) (cost _ _ _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_majorant hl hc R i (n+2)) hK.le)
  rw [sub_eq_add_neg,Real.exp_add,neg_mul,neg_div]
  exact le_of_eq (by ring)


private theorem shifted_simplify {K : ℝ} (hK : 0 < K) (n : ℕ) (R c l : ℝ) :
    2 * (Real.exp (-(R^2/2)) *
      (K * Real.exp (peak l c R) * ((2+16*R^2)^(n+3) + total (n+2)))) ≤
    (2*K*Real.exp ((1+l)*(1+c)/4)*(1+total (n+2))) * (2+16*R^2)^(n+3) *
      Real.exp ((-1/2+1/(1+l))*R^2) := by
  have hs : (2+16*R^2)^(n+3) + total (n+2) ≤
      (1+total (n+2)) * (2+16*R^2)^(n+3) := by
    have ht : 1 ≤ (2+16*R^2)^(n+3) := one_le_pow₀ (by nlinarith [sq_nonneg R])
    linarith only [mul_le_mul_of_nonneg_right ht (total_nonneg (n+2))]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ K*Real.exp (peak l c R)))
    (Real.exp_pos (-(R^2/2))).le) (by norm_num : (0:ℝ)≤2)) ?_
  unfold peak
  rw [Real.exp_add,show (-1/2+1/(1+l))*R^2 = -(R^2/2) + R^2/(1+l) by ring,Real.exp_add]
  exact le_of_eq (by ring)

/-- `sec:logproof`, J.7. Summing the central shell estimates and completing
the square gives the claimed exponent with an explicit polynomial prefactor.
The bound holds uniformly at every positive radius. -/
theorem LossBound.shell_D {C : Coordinates} (h : LossBound C n hα)
    (hl : l ∈ Ioo (1:ℝ) 2) :
    ∃ M : ℝ, 0 < M ∧ ∀ R : ℝ, 0 < R →
      D C n hα R ≤ M * (2+16*R^2)^(n+3) * Real.exp ((-1/2+1/(1+l))*R^2) := by
  obtain ⟨K,hK,hg⟩ := h.shell_upper hl
  have ht := total_nonneg (n+2)
  let c := knownCritical n α 0
  refine ⟨2*K*Real.exp ((1+l)*(1+c)/4)*(1+total (n+2)),by positivity,?_⟩
  intro R hR
  refine csSup_le (values_nonempty 0 _ _ _ _ (feasible_self C n hα)) ?_
  rintro _ ⟨ψ,hψ,a,b,he,u,hu,rfl⟩
  have hb := peak_shifted n hα ψ hR he u hu hl.1 hK (hg ψ hψ)
  refine (disagreement_le_twice hψ a b u hu).trans ?_
  have hh := pair_tilt (a • u) (b • u) (addition n hα ψ)
  rw [colSq_smul,colSq_smul,hu,mul_one,mul_one,he] at hh
  change 2 * (∫ p, (addition n hα ψ).reject p ∂columnsLaw (a • u) (b • u)) ≤ _
  rw [hh]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le)
    (by norm_num : (0:ℝ)≤2)).trans (shifted_simplify hK n R c l)

end CLRT.Upper
