module

public import CLRT.LocalCompare
public import CLRT.LocalSwap

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace CLRT

theorem critical_continuous (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) :
    Continuous (knownCritical n α) := by
  have hf : Continuous (fun q : ℝ => (α, max q 0)) := by fun_prop
  exact (Calibration.cutoff_joint_continuous (chiCalibration n)).comp_continuous hf
    (fun q => ⟨hα, le_max_right _ _⟩)

theorem critical_positive (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (q : ℝ) :
    0 < knownCritical n α q :=
  (Calibration.cutoff_spec (chiCalibration n) hα (le_max_right q 0)).1

/-- The boundary point in `sec:escape`. The last coordinate is d,
the squared orthogonal component. -/
def rim (q c r : ℝ) : Data :=
  ((q,Real.sqrt c*r), q+c-r^2-(Real.sqrt c*r)^2/q)

def xx (p : Data) : ℝ := p.2 + p.1.2^2/p.1.1

theorem rim_xx (q c r : ℝ) : xx (rim q c r) = q+c-r^2 := by
  simp [xx,rim]

theorem rim_eigenvalue {c : ℝ} (hc : 0 < c) (q r : ℝ) :
    gramMinus (xx (rim q c r)) q (Real.sqrt c*r) = q-r^2 := by
  rw [rim_xx, gramMinus, gramPlus, mul_pow, Real.sq_sqrt hc.le,
    show (q+c-r^2-q)^2+4*(c*r^2) = (c+r^2)^2 by ring,
    Real.sqrt_sq (by positivity)]
  ring

theorem rim_d {q c r : ℝ} (hc : 0 < c) (hr : r^2 < q) :
    0 < (rim q c r).2 := by
  have hq := (sq_nonneg _).trans_lt hr
  simp only [rim, mul_pow, Real.sq_sqrt hc.le]
  rw [sub_pos, div_lt_iff₀ hq]
  nlinarith only [mul_pos (sub_pos.mpr hr) (add_pos hq hc)]

def offset (n : ℕ) (α : ℝ) (p : Data) : ℝ :=
  xx p + p.1.2^2 / knownCritical n α p.1.1 - (p.1.1 + knownCritical n α p.1.1)

theorem offset_rule (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (p : Data) :
    (knownRule n hα).reject p = if 0 < offset n α p then 1 else 0 := by
  have he := not_congr (lr_le_iff (xx p) p.1.1 p.1.2 _ (critical_positive n hα p.1.1))
  rw [not_le, not_le] at he
  change (if knownCritical n α p.1.1 < lrStatistic (xx p) p.1.1 p.1.2 then (1:ℝ) else 0) = _
  simp only [he, offset, sub_pos]

theorem offset_cont (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) {p : Data} (hq : 0 < p.1.1) :
    ContinuousAt (offset n α) p := by
  have h := critical_continuous n hα
  have he := (critical_positive n hα p.1.1).ne'
  unfold offset xx
  fun_prop (disch := first | assumption | exact hq.ne')

private theorem free_near {q c r ξ : ℝ} (hc : 0 < c) (hξ : 0 ≤ ξ) (hr : r^2 < q-ξ) :
    ∀ᶠ p : Data in 𝓝 (rim q c r), p ∉ agreement ξ ∧ 0 < p.1.1 ∧ 0 < p.2 := by
  have hq : 0 < (rim q c r).1.1 := show 0 < q by nlinarith
  have hd := rim_d hc (show r^2 < q by linarith)
  have h : ContinuousAt (fun p : Data => gramMinus (xx p) p.1.1 p.1.2) (rim q c r) := by
    unfold gramMinus gramPlus xx
    fun_prop (disch := exact hq.ne')
  have hh : ξ < gramMinus (xx (rim q c r)) (rim q c r).1.1 (rim q c r).1.2 := by
    rw [show (rim q c r).1.1 = q by rfl, show (rim q c r).1.2 = Real.sqrt c*r by rfl,
      rim_eigenvalue hc]
    linarith
  filter_upwards [h.eventually (lt_mem_nhds hh),
    (continuous_fst.comp continuous_fst).continuousAt.eventually (lt_mem_nhds hq),
    continuous_snd.continuousAt.eventually (lt_mem_nhds hd)] with p hp hq' hd'
  exact ⟨not_le.mpr hp, hq', hd'⟩

/-- `sec:escape`. Every neighborhood of a free rim point contains
an open region on the specified side, meeting the same q slice. -/
theorem rim_box (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    {q r ξ : ℝ} (hξ : 0 ≤ ξ) (hr : r^2 < q-ξ) (hr₀ : 0 ≤ r)
    (F : Data → Prop) (hF : ∀ᶠ p in 𝓝 (rim q (knownCritical n α q) r), F p)
    {s : ℝ} (hs : s ≠ 0) :
    ∃ U : Set Data, IsOpen U ∧
      (∀ p ∈ U, p ∉ agreement ξ ∧ (knownRule n hα).reject p =
        (if 0 < s then 1 else 0) ∧ F p) ∧
      ∃ y ∈ U, coordQ y = q ∧ 0 ≤ y.1.2 ∧ 0 < y.2 := by
  let c := knownCritical n α q
  let p := rim q c r
  have hc : 0 < c := critical_positive n hα q
  have hnear := (free_near hc hξ hr).and hF
  obtain ⟨V,hV,ho,hp⟩ := mem_nhds_iff.mp hnear
  let shift (t : ℝ) : Data := (p.1, p.2 + s*t)
  have hsh : Continuous shift := by unfold shift; fun_prop
  have h0 : shift 0 = p := by simp [shift]
  have hev : ∀ᶠ t in 𝓝 (0:ℝ), shift t ∈ V :=
    hsh.continuousAt.eventually (ho.mem_nhds (h0.symm ▸ hp : shift 0 ∈ V))
  obtain ⟨t,ht,ht₀⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (eventually_mem_nhdsWithin (s := Ioi (0:ℝ)))).exists
  change 0 < t at ht₀
  have hm := hV ht
  have ha : 0 < (shift t).1.1 := hm.1.2.1
  have hb : 0 < (shift t).2 := hm.1.2.2
  have hoff : offset n α (shift t) = s*t := by
    change xx (shift t) + (Real.sqrt c*r)^2 / c - (q+c) = _
    have hxx : xx (shift t) = xx p + s*t := by unfold xx shift; dsimp; ring
    rw [hxx, show xx p = _ from rim_xx q c r, mul_pow, Real.sq_sqrt hc.le]
    field_simp
    ring
  have hh : ∀ᶠ y in 𝓝 (shift t), (0 < offset n α y ↔ 0 < s) := by
    rcases lt_or_gt_of_ne hs with hn|hn
    · have hneg := hoff.trans_lt (mul_neg_of_neg_of_pos hn ht₀)
      filter_upwards [(offset_cont n hα ha).eventually (gt_mem_nhds hneg)] with y hy
      exact iff_of_false (not_lt_of_ge (le_of_lt hy)) (not_lt_of_ge hn.le)
    · have hpos : 0 < offset n α (shift t) := by rw [hoff]; exact mul_pos hn ht₀
      filter_upwards [(offset_cont n hα ha).eventually (lt_mem_nhds hpos)] with y hy
      exact iff_of_true hy hn
  obtain ⟨U,hu,huo,hpu⟩ := mem_nhds_iff.mp (inter_mem (ho.mem_nhds ht) hh)
  refine ⟨U,huo,?_, shift t,hpu,rfl,mul_nonneg (Real.sqrt_nonneg _) hr₀,hb⟩
  intro y hy
  have hm' := hV (hu hy).1
  exact ⟨hm'.1.1, by simp only [offset_rule n hα, show 0 < offset n α y ↔ 0 < s from (hu hy).2], hm'.2⟩

/-- `sec:escape`. The two-box ordering uses one fixed positive-mass
transfer, chosen after a strict gap has been found. -/
theorem rim_order (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    {q r v ξ τ C : ℝ} (hξ : 0 ≤ ξ) (hr : r^2 < q-ξ) (hr₀ : 0 ≤ r)
    (hv : v^2 < q-ξ) (hv₀ : 0 ≤ v) {μ : ℕ → FinitePrior Alt}
    (hb : ∀ j, Scale.Z τ (μ j) ≤ C)
    (hzero : Tendsto (fun j => dualRatio n hα ξ τ (μ j)) atTop (𝓝 0))
    {L M : ℝ}
    (hl : Tendsto (fun y : ℕ × Data => mixAt n (μ y.1) y.2)
      (atTop ×ˢ 𝓝 (rim q (knownCritical n α q) r)) (𝓝 L))
    (hm : Tendsto (fun y : ℕ × Data => mixAt n (μ y.1) y.2)
      (atTop ×ˢ 𝓝 (rim q (knownCritical n α q) v)) (𝓝 M)) : L ≤ M := by
  by_contra! h
  obtain ⟨s,hMs,hs⟩ := exists_between h
  obtain ⟨t,ht,hts⟩ := exists_between hMs
  obtain ⟨A,hA,F,hF,hs'⟩ := eventually_prod_iff.mp (hl.eventually (lt_mem_nhds hs))
  obtain ⟨B,hB,G,hG,ht'⟩ := eventually_prod_iff.mp (hm.eventually (gt_mem_nhds ht))
  obtain ⟨U,ho,hU,p,hp,he,hz,hd⟩ :=
    rim_box n hα hξ hr hr₀ F hF (s := -1) (by norm_num)
  obtain ⟨V,ho',hV,w,hw,he',hz',hd'⟩ :=
    rim_box n hα hξ hv hv₀ G hG (s := 1) one_ne_zero
  have hq : 0 < q := by nlinarith
  obtain ⟨S,hmass,hadd,hrem⟩ := local_swap n hα ξ (hq.trans_eq he.symm) (he.trans he'.symm)
    hz hz' hd hd' ho ho' hp hw
    (fun x hx => ⟨(hU x hx).1, by simpa only [ite_eq_right (by norm_num : ¬ (0:ℝ) < -1)] using (hU x hx).2.1⟩)
    (fun x hx => ⟨(hV x hx).1, by simpa using (hV x hx).2.1⟩)
  apply no_fixed_gap n hα hb hzero S hmass hts
  · filter_upwards [hA] with j hj
    intro y hy
    have hy' : y ∈ U := by_contra fun hny => hy (hadd y hny)
    exact le_of_lt (hs' hj (hU y hy').2.2)
  · filter_upwards [hB] with j hj
    intro y hy
    have hy' : y ∈ V := by_contra fun hny => hy (hrem y hny)
    exact le_of_lt (ht' hj (hV y hy').2.2)

end CLRT
