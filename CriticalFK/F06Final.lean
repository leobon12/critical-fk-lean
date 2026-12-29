import CriticalFK.F06FineGrid
import CriticalFK.F06CellulationRecovery
import CriticalFK.F06Assembly
import CriticalFK.F06Sequential

/-! # Lemma 5.15: uniform lifts give nearby homeomorphisms

The proof constructs fine rectangular cellulations in a sphere chart, lifts their
boundary graphs, recovers the source faces, extends the resulting tiling match,
and makes one diagonal choice of homeomorphisms. No approximation theorem for
monotone or cell-like maps is assumed.
-/

namespace CriticalFK.F06

open Set Function Topology MoT.Pf.S01_M10

/-- Uniform lifts and dense images recover arbitrarily fine matching sphere tilings. -/
theorem controlled_tilings {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)]
    {Y : Type*} [MetricSpace Y] (hY : IsTopSphere Y)
    (hX : ∀ n, IsTopSphere (X n)) (G : ∀ n, X n → Y)
    (hG : ∀ n, Continuous (G n)) (hdense : DenseImages G) (hlift : UniformLifts G) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∃ a : Stage (X n) Y,
      ∀ x y, (x, y) ∈ a.near → dist y (G n x) < ε := by
  intro ε hε
  obtain ⟨k,hk,⟨D⟩⟩ := Grid.fine_buffered_cellulation hY hε
  let : NeZero k := ⟨by omega⟩
  exact recover_buffered_cellulation hY hX G hG hdense hlift D

/-- At each prescribed accuracy, all sufficiently late maps admit a nearby homeomorphism. -/
theorem sphere_recovery {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)]
    {Y : Type*} [MetricSpace Y] (hY : IsTopSphere Y)
    (hX : ∀ n, IsTopSphere (X n)) (G : ∀ n, X n → Y)
    (hG : ∀ n, Continuous (G n)) (hdense : DenseImages G) (hlift : UniformLifts G)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ H : X n ≃ₜ Y, ∀ x, dist (H x) (G n x) < ε := by
  obtain ⟨N,hN⟩ := controlled_tilings hY hX G hG hdense hlift ε hε
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨a,ha⟩ := hN n hn
  exact close_homeomorph_of_topSphere_tiling (hX n) hY (G n) a ha

/-- Lemma 5.15, with varying source spheres and any compatible metric on the target. -/
theorem lemma_5_15 {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)]
    {Y : Type*} [MetricSpace Y] (hY : IsTopSphere Y)
    (hX : ∀ n, IsTopSphere (X n)) (G : ∀ n, X n → Y)
    (hG : ∀ n, Continuous (G n)) (hdense : DenseImages G) (hlift : UniformLifts G) :
    ∃ H : ∀ n, X n ≃ₜ Y, UniformlyNear (fun n x => H n x) G :=
  homeomorphisms_of_controlled_tilings hY hX G (controlled_tilings hY hX G hG hdense hlift)

end CriticalFK.F06
