module

public import CLRT.SectorContourJoin
public import CLRT.SectorMiddlePrimitive
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Complex Set

namespace CLRT.Sector

open Contour

/-- Appendix B.1, `eq:continuation-sectors`. Deform the positive half of the
real integral into its two endpoint integrals and three connecting segments.
The same primitive on the conic gives the value of every segment. -/
theorem deform (n : ℕ) (g : ℂ → ℂ) (hg : Differentiable ℂ g) (z w : ℂ)
    {p : ℂ} (hp : ‖p‖ = 1) (hr : 0 ≤ p.re) (hi : p.im ≤ 0) :
    let d := p^2/4
    (∫ t in (0:ℝ)..1, cexp (-(z^2)*(t:ℂ)^2/2) *
      (↑(Real.sqrt (1-t^2)) : ℂ)^(n+1) * g (w^2*(1-(t:ℂ)^2))) =
    firstEdge n g z w p + lastEdge n g z w (I*p) +
      (line (middle n g z w) d (d-I) +
       line (middle n g z w) (d-I) (1+d-I) +
       line (middle n g z w) (1+d-I) (1+d)) := by
  intro d
  obtain ⟨P,hP⟩ := primitive_exists n g hg z w
  have hd : ‖d‖ = 1/4 := join_size hp
  have hs : d.im ≤ 0 := join_im hr hi
  have hp' : ‖I*p‖ = 1 := by simp [hp]
  have hr' : 0 ≤ (I*p).re := by simpa using hi
  have hi' : 0 ≤ (I*p).im := by simpa using hr
  rw [real_edge hg hP, first_edge hg hP hp hi, last_edge hg hP hp' hr' hi',
    middle_line hg hP hd hs (Or.inl ⟨rfl,rfl⟩ : middleEdge d d (d-I)),
    middle_line hg hP hd hs (Or.inr (Or.inl ⟨rfl,rfl⟩) : middleEdge d (d-I) (1+d-I)),
    middle_line hg hP hd hs (Or.inr (Or.inr ⟨rfl,rfl⟩) : middleEdge d (1+d-I) (1+d)),
    join_start hp hr hi (rfl : d = p^2/4), join_final hp hr hi (rfl : d = p^2/4)]
  ring

end CLRT.Sector
