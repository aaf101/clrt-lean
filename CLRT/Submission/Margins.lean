module

public import CLRT.ABCProfile
import Mathlib.Tactic.Linarith

/-! The simultaneous strict inequalities preceding `eq:tiny-angle` in the supplement. -/

public section
open Set Filter Topology
namespace CLRT.Submission.Supplement

/-- `sec:logproof`, between `eq:ABC` and `eq:tiny-angle`. A single complex disk
works for every sufficiently close earlier real parameter and for both tails.
The two exponents in the bounds are strictly positive on this disk. -/
theorem tail_margins {V : Set ℂ} {s : ℂ → ℂ} {ν v b M N x δ : ℝ}
    {K : ℂ → ℝ → ℝ → ℂ} (h : ABC.Profile V s (fun z => 1-1/z) ν v b M N K)
    (hx : (x : ℂ) ∈ V) (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ l : ℝ in 𝓝[<] x, l < x ∧ (l : ℂ) ∈ V ∧
      ∀ z : ℂ, dist z x < r → z ∈ V ∧
        0 < 1+2*(s z).re-(s l).re ∧ 0 < 1+(s z).re ∧
        (1-1/z).re - (1-1/(l:ℂ)).re < δ*(1+2*(s z).re-(s l).re)/4 ∧
        z.re - l < δ*(1+(s z).re)/4 := by
  let p : ℂ × ℝ := (x,x)
  let f : ℂ → ℂ := fun z => 1-1/z
  have hf : ContinuousAt (fun z => (f z).re) (x:ℂ) :=
    Complex.continuous_re.continuousAt.comp (h.analytic_f _ hx).continuousAt
  have hs : ContinuousAt (fun z => (s z).re) (x:ℂ) :=
    Complex.continuous_re.continuousAt.comp (h.analytic_s _ hx).continuousAt
  have hz : ContinuousAt Prod.fst p := continuous_fst.continuousAt
  have hl : ContinuousAt (fun q : ℂ × ℝ => (q.2:ℂ)) p :=
    (Complex.continuous_ofReal.comp continuous_snd).continuousAt
  have he : 0 < 1+(s x).re := by linarith [(h.strip_s _ hx).1]
  have hd : 0 < 1+2*(s x).re-(s x).re := by linarith
  have ha : ContinuousAt (fun q : ℂ × ℝ => 1+2*(s q.1).re-(s q.2).re) p :=
    (continuousAt_const.add (continuousAt_const.mul (hs.comp_of_eq hz rfl))).sub (hs.comp_of_eq hl rfl)
  have hb : ContinuousAt (fun q : ℂ × ℝ => 1+(s q.1).re) p :=
    continuousAt_const.add (hs.comp_of_eq hz rfl)
  have h₁ : ∀ᶠ q : ℂ × ℝ in 𝓝 p,
      (f q.1).re - (f q.2).re < δ*(1+2*(s q.1).re-(s q.2).re)/4 := by
    apply ((hf.comp_of_eq hz rfl).sub (hf.comp_of_eq hl rfl)).eventually_lt
      ((continuousAt_const.mul ha).div_const 4)
    simpa [p] using div_pos (mul_pos hδ hd) (show (0:ℝ) < 4 by norm_num)
  have h₂ : ∀ᶠ q : ℂ × ℝ in 𝓝 p, q.1.re - q.2 < δ*(1+(s q.1).re)/4 := by
    apply ((Complex.continuous_re.continuousAt.comp hz).sub continuous_snd.continuousAt).eventually_lt
      ((continuousAt_const.mul hb).div_const 4)
    simpa [p] using div_pos (mul_pos hδ he) (show (0:ℝ) < 4 by norm_num)
  have hall := (hz.eventually (h.opened.mem_nhds hx)).and
    ((ha.eventually (lt_mem_nhds hd)).and ((hb.eventually (lt_mem_nhds he)).and (h₁.and h₂)))
  unfold p at hall
  rw [nhds_prod_eq] at hall
  obtain ⟨r,hr,P,hP,hall'⟩ := Metric.eventually_nhds_prod_iff.mp hall
  refine ⟨r,hr,?_⟩
  filter_upwards [self_mem_nhdsWithin, hP.filter_mono nhdsWithin_le_nhds,
    ((Complex.continuous_ofReal.tendsto x).eventually (h.opened.mem_nhds hx)).filter_mono
      nhdsWithin_le_nhds] with l hlt hlP hlV
  exact ⟨hlt,hlV,fun _ hzr => hall' hzr hlP⟩

end CLRT.Submission.Supplement
