import CriticalFK.P37LogObstruction
import Mathlib.Analysis.Complex.Tietze

noncomputable section
open Set Topology
namespace CriticalFK.P37.LogObstruction

/-- Excision in the form needed here. A logarithm on the frontier allows
the exterior to be filled without zeros. -/
theorem no_zero_section_with_boundary_log
    (U : Set Sphere) (hU : IsOpen U) (g : Sphere → ℂ)
    (hg : ContinuousOn g (closure U)) (x : Sphere) (hx : x ∈ U)
    (hzero : ∀ z ∈ U, g z = 0 → z = x) (hgx : g x = 0)
    (L : frontier U → ℂ) (hL : Continuous L)
    (hexp : ∀ z, Complex.exp (L z) = g z.val)
    (V : Set ℂ) (hV : IsOpen V) (hV0 : 0 ∈ V)
    (s : V → Sphere) (hs : Continuous s) (hsU : ∀ z, s z ∈ U)
    (hsec : ∀ z, g (s z) = z.val) : False := by
  classical
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq isClosed_frontier
    (⟨L, hL⟩ : C(frontier U, ℂ))
  have hGL (z : frontier U) : G z.val = L z := DFunLike.congr_fun hG z
  let F : Sphere → ℂ := fun z => if z ∈ U then g z else Complex.exp (G z)
  have hF : Continuous F := continuous_if (by
      intro z hz
      exact (hexp ⟨z, hz⟩).symm.trans (congrArg Complex.exp (hGL ⟨z, hz⟩).symm))
    hg (Complex.continuous_exp.comp G.continuous).continuousOn
  have hFzero (z : Sphere) (hz : F z = 0) : z = x := by
    by_cases hzU : z ∈ U
    · exact hzero z hzU (by simpa [F, hzU] using hz)
    · exact False.elim (Complex.exp_ne_zero (G z) (by simpa [F, hzU] using hz))
  apply no_unique_zero_open_section F hF x hFzero
    (by simp [F, hx, hgx]) V hV hV0 s hs
  intro z
  simpa [F, hsU z] using hsec z

end CriticalFK.P37.LogObstruction
