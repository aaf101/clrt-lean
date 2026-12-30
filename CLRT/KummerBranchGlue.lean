module

public import CLRT.KummerBranchLocal

/-!
# Gluing the Kummer root charts

Two disks centered on the real axis overlap on a real open interval
whenever they intersect. Real-root uniqueness and the identity theorem
then identify the analytic graphs on the full overlap.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric
namespace CLRT.Kummer

private theorem real_value {U : Set ℂ} {f : ℂ → ℂ} (hf : RootChart U f)
    (t : ℝ) (ht : (t:ℂ) ∈ U) : ((f t).re:ℂ) = f t :=
  Complex.ext rfl (hf.real t ht).symm

private theorem real_overlap
    (h : ∀ x : ℝ, 1/2 < x → ∃! s : ℝ, s ∈ Ioo (-1:ℝ) 0 ∧ M s x = 0)
    {U V : Set ℂ} {f g : ℂ → ℂ} (hf : RootChart U f) (hg : RootChart V g)
    (t : ℝ) (ht : (t:ℂ) ∈ U ∩ V) :
    f t = g t := by
  have hr : (f t).re = (g t).re :=
    (h t (hf.domain _ ht.1)).unique
      ⟨hf.strip _ ht.1,by rw [real_value hf t ht.1,hf.zero _ ht.1]⟩
      ⟨hg.strip _ ht.2,by rw [real_value hg t ht.2,hg.zero _ ht.2]⟩
  exact Complex.ext hr ((hf.real t ht.1).trans (hg.real t ht.2).symm)

private theorem proj_mem {x r : ℝ} {z : ℂ} (hz : z ∈ ball (x:ℂ) r) :
    (z.re:ℂ) ∈ ball (x:ℂ) r := by
  rw [mem_ball,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have h := Complex.abs_re_le_norm (z-(x:ℂ))
  rw [Complex.sub_re,Complex.ofReal_re] at h
  exact h.trans_lt (by simpa only [mem_ball,dist_eq_norm] using hz)

private theorem overlap
    (h : ∀ x : ℝ, 1/2 < x → ∃! s : ℝ, s ∈ Ioo (-1:ℝ) 0 ∧ M s x = 0)
    {x y r R : ℝ} {f g : ℂ → ℂ}
    (hf : RootChart (ball (x:ℂ) r) f) (hg : RootChart (ball (y:ℂ) R) g) (z : ℂ)
    (hx : z ∈ ball (x:ℂ) r) (hy : z ∈ ball (y:ℂ) R) :
    f z = g z := by
  let U := ball (x:ℂ) r ∩ ball (y:ℂ) R
  have ht : (z.re:ℂ) ∈ U := ⟨proj_mem hx,proj_mem hy⟩
  have ho : IsOpen U := isOpen_ball.inter isOpen_ball
  have hc : IsPreconnected U := ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
  have he : ∃ᶠ w : ℂ in 𝓝[≠] (z.re:ℂ), f w = g w := by
    intro hn
    have ht' : Tendsto Complex.ofReal (𝓝[>] z.re) (𝓝[≠] (z.re:ℂ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨(Complex.continuous_ofReal.tendsto _).mono_left nhdsWithin_le_nhds,?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht''
      exact Complex.ofReal_injective.ne (ne_of_gt ht'')
    obtain ⟨t,htn,htU⟩ := (ht'.eventually (hn.and
      (Eventually.filter_mono nhdsWithin_le_nhds (ho.mem_nhds ht)))).exists
    exact htn (real_overlap h hf hg t htU)
  exact (hf.analytic.mono inter_subset_left).eqOn_of_preconnected_of_frequently_eq
    (hg.analytic.mono inter_subset_right) hc ht he ⟨hx,hy⟩

private theorem glue_charts {ι : Type*} (D : ι → Set ℂ) (f : ι → ℂ → ℂ)
    (ho : ∀ i, IsOpen (D i)) (hf : ∀ i, RootChart (D i) (f i))
    (hc : ∀ i j z, z ∈ D i → z ∈ D j → f i z = f j z) :
    ∃ g : ℂ → ℂ, RootChart (⋃ i, D i) g := by
  have ht (z : ℂ) : ∃ w : ℂ, ∀ i, z ∈ D i → f i z = w := by
    by_cases h : z ∈ ⋃ i, D i
    · obtain ⟨j,hj⟩ := mem_iUnion.mp h
      exact ⟨f j z,fun i hi => hc i j z hi hj⟩
    · exact ⟨0,fun i hi => (h (mem_iUnion.mpr ⟨i,hi⟩)).elim⟩
  choose g hg using ht
  refine ⟨g,?_,?_,?_,?_,?_,?_⟩
  · intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    exact ((hf i).analytic z hi).congr (Eventually.mono ((ho i).mem_nhds hi)
      (fun w hw => hg w i hw))
  · intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    exact (hf i).domain z hi
  · intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    rw [← hg z i hi]
    exact (hf i).strip z hi
  · intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    rw [← hg z i hi]
    exact (hf i).zero z hi
  · intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    rw [← hg z i hi]
    exact (hf i).bound z hi
  · intro t ht'
    obtain ⟨i,hi⟩ := mem_iUnion.mp ht'
    rw [← hg _ i hi]
    exact (hf i).real t hi

/-- `lem:angular`. All the simple real roots lie on a single
holomorphic graph over a neighborhood of the whole real ray. -/
theorem chart_on_ray
    (h : ∀ x : ℝ, 1/2 < x → ∃! s : ℝ, s ∈ Ioo (-1:ℝ) 0 ∧ M s x = 0)
    (hs : ∀ s x : ℝ, 1/2 < x → s ∈ Ioo (-1:ℝ) 0 → M s x = 0 →
      deriv (fun r : ℂ => M r x) s ≠ 0) :
    ∃ (U : Set ℂ) (f : ℂ → ℂ), IsOpen U ∧ Complex.ofReal '' Ioi (1/2:ℝ) ⊆ U ∧
      RootChart U f := by
  have hh (x : Ioi (1/2:ℝ)) :
      ∃ (r : ℝ) (f : ℂ → ℂ), 0 < r ∧ RootChart (ball (x.val:ℂ) r) f := by
    obtain ⟨s,hs',he⟩ := (h x x.property).exists
    exact local_chart x.property hs' he (hs _ _ x.property hs' he)
  choose r f hr hf using hh
  let D := fun x : Ioi (1/2:ℝ) => ball (x.val:ℂ) (r x)
  obtain ⟨g,hg⟩ := glue_charts D f (fun _ => isOpen_ball) hf
    (fun i j => overlap h (hf i) (hf j))
  refine ⟨_,g,isOpen_iUnion (fun _ => isOpen_ball),?_,hg⟩
  rintro _ ⟨x,hx,rfl⟩
  exact mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hr _)⟩

end CLRT.Kummer
