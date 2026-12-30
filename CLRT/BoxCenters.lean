module

public import CLRT.BoxOscillation
public import CLRT.ComparisonInputs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Metric Filter Set Topology
namespace CLRT.Scale

/-- A true CLRT boundary point satisfying the two size requirements for
the transfer in `eq:swap` and the complex estimate in `eq:tiny`. -/
structure BoxCenter (n : ℕ) (α A η b C : ℝ) (p : Data) : Prop where
  q : p.1.1 ∈ Icc (A^2/2) ((1+η/2)*A^2)
  d : p.2 ∈ Icc (A^2/2) ((1+η/2)*A^2)
  a : p.1.2 / Real.sqrt p.1.1 ∈ Icc 0 C
  rim : (p.1.1+knownCritical n α p.1.1) *
    (1-(p.1.2 / Real.sqrt p.1.1)^2/knownCritical n α p.1.1) = p.2
  inside : Interior p A b

private theorem center_conditions (n : ℕ) {α η b C A X c z : ℝ}
    (hA : 0 < A) (hc : 0 < c) (he : c = knownCritical n α (X-c))
    (hC : 1 ≤ C) (hx : X ∈ Icc (A^2) ((1+η/2)*A^2))
    (hx' : X+1 ≤ (1+b)*A^2) (hu : c ≤ A^2/2)
    (hz : 0 ≤ z) (hz' : z+1 ≤ b*A^2) (hs : z^2/(X-c) ≤ A^2/2)
    (ht : z^2/(X-c) ≤ C) (hbase : A^2 ≤ X-z^2/c) :
    BoxCenter n α A η b C ((X-c,z),X-z^2/c-z^2/(X-c)) := by
  have hq : A^2/2 ≤ X-c := by linarith [hx.1]
  have hp : 0 < X-c := lt_of_lt_of_le (by positivity) hq
  have hy : (z/Real.sqrt (X-c))^2 = z^2/(X-c) := by
    rw [div_pow,Real.sq_sqrt hp.le]
  have hpos : 0 ≤ z/Real.sqrt (X-c) := by positivity
  have hv : z/Real.sqrt (X-c) ≤ C := by nlinarith
  have hd : A^2/2 ≤ X-z^2/c-z^2/(X-c) := by
    linarith
  refine ⟨⟨hq,by linarith [hx.2]⟩,⟨hd,?_⟩,⟨hpos,hv⟩,?_,?_⟩
  · dsimp only
    linarith [hx.2,show 0 ≤ z^2/c by positivity,show 0 ≤ z^2/(X-c) by positivity]
  · dsimp only
    rw [← he,hy]
    field_simp
    ring
  · refine ⟨?_,?_,?_⟩
    · simp only [entryX,sub_add_cancel]
      rw [abs_of_nonneg (by linarith [show 0 ≤ z^2/(X-c) by positivity] : 0 ≤ X-z^2/c)]
      linarith [show 0 ≤ z^2/c by positivity]
    · dsimp only
      rw [abs_of_pos hp]
      linarith
    · dsimp only
      rwa [abs_of_nonneg hz]

/-- The two centers in Appendix C, simultaneously on the whole interval
used for the real comparison. -/
theorem box_centers (n : ℕ) {α η b : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (hη : 0 < η) (hb : 0 < b) :
    ∃ C s : ℝ, 0 < s ∧ ∀ᶠ A : ℝ in atTop, ∀ w ∈ Icc (-s) 0,
      let X := A^2*(1-w)
      let c := axisCut n α X
      let q := X-c
      let z := A*Real.sqrt (-w*c)
      BoxCenter n α A η b C ((q,z),A^2-z^2/q) ∧
      BoxCenter n α A η b C ((q,0),X) := by
  obtain ⟨c₀,⟨hc₀,he₀⟩,_⟩ := Calibration.exists_unique_marginal (chiCalibration n) hα
  let K := c₀+1
  have hK : 1 ≤ K := by unfold K; linarith
  have hK' : 0 < K := zero_lt_one.trans_le hK
  obtain ⟨L,hL⟩ := eventually_atTop.mp ((axisCut_eventually n hα).and
    ((axisCut_limit n hα hc₀ he₀).eventually (gt_mem_nhds (lt_add_one c₀))))
  let s := min 1 (min (η/2) (b/2))
  refine ⟨2*K,s,by unfold s; positivity,?_⟩
  have ht := tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)
  filter_upwards [eventually_ge_atTop (1:ℝ),ht.eventually (eventually_ge_atTop L),
    ht.eventually (eventually_ge_atTop (4*K)),eventually_ge_atTop ((K+1)/b),
    (ht.const_mul_atTop (by positivity : 0 < b/2)).eventually (eventually_ge_atTop 1)]
    with A hA hAL hAK hAz hAb
  intro w hw X c q z
  have ha := zero_lt_one.trans_le hA
  have hw' : -w ≤ s := neg_le.mp hw.1
  have hl : A^2 ≤ X := le_mul_of_one_le_right (sq_nonneg _) (by linarith [hw.2])
  have hx : X ≤ (1+η/2)*A^2 := by
    have h := hw'.trans ((min_le_right _ _).trans (min_le_left _ _))
    unfold X
    linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg A)]
  have hx' : X+1 ≤ (1+b)*A^2 := by
    have h := hw'.trans ((min_le_right _ _).trans (min_le_right _ _))
    change 1 ≤ b/2*A^2 at hAb
    unfold X
    linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg A),hAb]
  obtain ⟨⟨hc,_,_,he⟩,hck⟩ := hL X (hAL.trans hl)
  change c < K at hck
  change 0 < c at hc
  have hu : c ≤ A^2/2 := by linarith
  have hq : A^2/2 ≤ q := by unfold q; linarith
  have hp : 0 < q := lt_of_lt_of_le (by positivity) hq
  have hwc : 0 ≤ -w*c := mul_nonneg (neg_nonneg.mpr hw.2) hc.le
  have hsmall : -w*c ≤ K :=
    (mul_le_of_le_one_left hc.le (hw'.trans (min_le_left _ _))).trans hck.le
  have hz : 0 ≤ z := by unfold z; positivity
  have hz' : z+1 ≤ b*A^2 := by
    have hr : Real.sqrt (-w*c) ≤ K := Real.sqrt_le_iff.mpr ⟨hK'.le,by nlinarith⟩
    have h := mul_le_mul_of_nonneg_left ((div_le_iff₀ hb).mp hAz) ha.le
    unfold z
    linarith only [h,hA,mul_le_mul_of_nonneg_left hr ha.le]
  have hzsq : z^2 = A^2 * (-w*c) := by unfold z; rw [mul_pow,Real.sq_sqrt hwc]
  have hzs : z^2/q ≤ 2*K := by
    rw [div_le_iff₀ hp,hzsq]
    linarith only [mul_le_mul_of_nonneg_left hsmall (sq_nonneg A),
      mul_le_mul_of_nonneg_right hq hK'.le]
  have ht' : X-z^2/c = A^2 := by rw [hzsq]; unfold X; field_simp; ring
  constructor
  · have h := center_conditions n ha hc he (by linarith : 1 ≤ 2*K) ⟨hl,hx⟩ hx' hu
      hz hz' (hzs.trans (by linarith)) hzs ht'.ge
    rw [ht'] at h
    exact h
  · have h := center_conditions n ha hc he (by linarith : 1 ≤ 2*K) ⟨hl,hx⟩ hx' hu
      (z := 0) le_rfl (by linarith) (by simp; positivity) (by simp; positivity) (by simpa)
    simpa using h

end CLRT.Scale
