import CriticalFK.F06Tilings
import CriticalFK.F06SphereTopology
import CriticalFK.F06Selection

/-!
# The proved assembly from controlled tilings

This file extends controlled tilings and chooses a convergent sequence of homeomorphisms.
The construction of those tilings from uniform lifts is completed in `F06Final`.
-/

namespace CriticalFK.F06

open MoT.Pf.S01_M10

/-- A controlled matching gives a nearby homeomorphism of actual topological spheres.
No extra sphere axioms or chosen metric on the source are hypotheses. -/
theorem close_homeomorph_of_topSphere_tiling {X Y : Type*} [TopologicalSpace X]
    [MetricSpace Y] (hX : IsTopSphere X) (hY : IsTopSphere Y) (G : X → Y)
    (a : Stage X Y) {ε : ℝ}
    (hcontrol : ∀ x y, (x, y) ∈ a.near → dist y (G x) < ε) :
    ∃ H : X ≃ₜ Y, ∀ x, dist (H x) (G x) < ε := by
  have hsX := sphereLike_of_isTopSphere hX
  have hsY := sphereLike_of_isTopSphere hY
  have := hsX.metrizable
  let := TopologicalSpace.metrizableSpaceMetric X
  exact close_homeomorph_of_tiling hsX hsY G a hcontrol

/-- Extension and diagonal selection once controlled matching tilings are available. -/
theorem homeomorphisms_of_controlled_tilings {X : ℕ → Type*}
    [∀ n, TopologicalSpace (X n)] {Y : Type*} [MetricSpace Y] (hY : IsTopSphere Y)
    (hX : ∀ n, IsTopSphere (X n)) (G : ∀ n, X n → Y)
    (htilings : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∃ a : Stage (X n) Y,
      ∀ x y, (x, y) ∈ a.near → dist y (G n x) < ε) :
    ∃ H : ∀ n, X n ≃ₜ Y, UniformlyNear (fun n x => H n x) G := by
  have hne : ∀ n, Nonempty (X n ≃ₜ Y) := by
    intro n
    obtain ⟨e⟩ := hX n
    obtain ⟨f⟩ := hY
    exact ⟨e.trans f.symm⟩
  apply select_near_homeomorphisms G hne
  intro ε hε
  obtain ⟨N, hN⟩ := htilings ε hε
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨a, ha⟩ := hN n hn
  exact close_homeomorph_of_topSphere_tiling (hX n) hY (G n) a ha

end CriticalFK.F06
