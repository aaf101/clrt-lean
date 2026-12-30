module

public import CLRT.FirstAverage
public import CLRT.FirstLimitBound

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology
namespace CLRT.FirstOrder

/-- Membership in the unrestricted level class of `prop:firstorder`. -/
def clrtLevel (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) : LevelTest (n+2) α :=
  ⟨asTest (knownRule n hα) (n+2),fun m => (condSimilar_null (known_clrt_condSimilar n hα) m).le⟩

/-- An integrable upper envelope in the signed first shift, independent
of the second mean and valid before the local change of variables. -/
theorem avg_envelope (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) :
    ∃ K γ : ℝ, 0 < K ∧ 0 < γ ∧ ∀ a b, avgMiss (clrtLevel n hα).1 (a,b) ≤
      K*Real.exp (-γ*a^2) := by
  obtain ⟨K,γ,hK,hγ,h⟩ := miss_bound (n+1) hα
  refine ⟨K,γ,hK,hγ,?_⟩
  intro a b
  have hb : ∀ᵐ u ∂directions (n+2), missAt (clrtLevel n hα).1 (a,b) u ≤ K*Real.exp (-γ*a^2) :=
    (directions_unit 0).mono fun u hu => h a b u hu
  simpa [avgMiss] using integral_mono_ae (missAt_int _ _) (integrable_const _) hb

theorem avg_limit {k : ℕ} (i : Fin k) (C : Coordinates) (ψ : Test (Columns k))
    (z h : ℝ)
    (hl : ∀ u : Fin k → ℝ, colSq u = 1 →
      Tendsto (fun R : ℝ => missAt ψ (h,R*branch C (h/R)) u) atTop (𝓝 (miss z h))) :
    Tendsto (fun R => localMiss C ψ R h) atTop (𝓝 (miss z h)) := by
  have he : (∫ _u, miss z h ∂directions k) = miss z h := by simp
  conv_rhs => rw [← he]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
    (F := fun R => missAt ψ (h,R*branch C (h/R)))
  · exact Eventually.of_forall fun R => (missAt_int _ _).aestronglyMeasurable
  · refine Eventually.of_forall fun R => ae_of_all _ fun u => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (missAt_mem _ _ _).1]
    exact (missAt_mem _ _ _).2
  · exact integrable_const _
  · exact (directions_unit i).mono hl


/-- Integration over directions of an opposite-shift bound. The second
mean is fixed as the sign of the first changes. -/
theorem local_pair {k : ℕ} (i : Fin k) (C : Coordinates) (ψ : Test (Columns k))
    {z h R : ℝ} (hp : ∀ b, ∀ u : Fin k → ℝ, colSq u = 1 →
      2*miss z h ≤ missAt ψ (h,b) u + missAt ψ (-h,b) u) :
    2*miss z h ≤ localMiss C ψ R h + localMiss C ψ R (-h) := by
  have hb : branch C (-h/R) = branch C (h/R) := by rw [neg_div,branch,neg_sq]; rfl
  unfold localMiss avgMiss
  rw [hb,← integral_add (missAt_int _ _) (missAt_int _ _)]
  have he := integral_mono_ae (integrable_const (2*miss z h))
    ((missAt_int ψ (h,R*branch C (h/R))).add (missAt_int ψ (-h,R*branch C (h/R))))
    ((directions_unit i).mono (hp _))
  simpa using he

end CLRT.FirstOrder
