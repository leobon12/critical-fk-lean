import CriticalFK.P215Arcs
import CriticalFK.P215FiniteChain

/-! The compact hitting-time argument, with actual finite wall arcs.
The gap hypothesis is explicit: local connections alone do not bridge an
excursion outside a graph ball. -/
noncomputable section
open Set Filter Topology IGBlueprint
namespace CriticalFK.P215
open S10 IGBlueprint.Lib

theorem sdist_le_diameter {A : Region} {x y : Sph}
    (hx : x ∈ A) (hy : y ∈ A) : sdist x y ≤ sDiam A := by
  apply le_csSup _ (show sdist x y ∈ {d | ∃ x ∈ A, ∃ y ∈ A, d = sdist x y}
    from ⟨x, hx, y, hy, rfl⟩)
  exact ⟨Real.pi, fun _ ⟨x, _, y, _, he⟩ => he ▸ CurveBorel.sdist_le_pi x y⟩

/-- A short connection from a point in an open region stays in that region
when its diameter is below a ball contained in the region. -/
theorem shortConnections_within {G : WallGraph} {j : ℕ}
    (h : ShortConnections G j) {N : Region} (hN : IsOpen N)
    {x : Sph} (hx : x ∈ graphBall G j) (hxN : x ∈ N) :
    ∃ δ > 0, ∀ y ∈ graphBall G j, sdist x y < δ → WallJoin G j N x y := by
  obtain ⟨r, hr, hball⟩ := (ST3.spherical_open_iff N).mp hN x hxN
  obtain ⟨δ, hδ, hconn⟩ := h x hx r hr
  refine ⟨δ, hδ, fun y hy hxy => ?_⟩
  obtain ⟨a, ha, has, haf, had⟩ := hconn y hy hxy
  refine ⟨a, ha, has, haf, fun z hz => hball z ?_⟩
  have hax : x ∈ a.trace := has ▸ curve_start_mem a
  exact (sdist_le_diameter hax hz).trans_lt had

/-- Short local connections make finite-joinability classes open in every
continuous family of points of the graph ball. -/
theorem wallJoin_class_open {X : Type*} [TopologicalSpace X]
    {G : WallGraph} {j : ℕ} (h : ShortConnections G j)
    {N : Region} (hN : IsOpen N) {f : X → Sph} (hf : Continuous f)
    (hfball : ∀ x, f x ∈ graphBall G j) (hfN : ∀ x, f x ∈ N) (x : Sph) :
    IsOpen {y | WallJoin G j N x (f y)} := by
  rw [isOpen_iff_forall_mem_open]
  intro y hy
  obtain ⟨δ, hδ, hconn⟩ := shortConnections_within h hN (hfball y) (hfN y)
  refine ⟨f ⁻¹' Metric.ball (f y) δ, ?_, Metric.isOpen_ball.preimage hf, ?_⟩
  · intro z hz
    apply wallJoin_trans hy
    apply hconn (f z) (hfball z)
    change dist (f y) (f z) < δ
    simpa only [mem_preimage, Metric.mem_ball, dist_comm] using hz
  · simpa only [mem_preimage, Metric.mem_ball, dist_self] using hδ

/-- Excursion endpoints plus local connections give a finite concatenation
between any two hitting times. No countability or enumeration of the gaps
is needed. -/
theorem wallJoin_of_excursion_gaps {K : Set ℝ} (hK : IsCompact K)
    {G : WallGraph} {j : ℕ} (h : ShortConnections G j)
    {N : Region} (hN : IsOpen N) {f : K → Sph} (hf : Continuous f)
    (hfball : ∀ x, f x ∈ graphBall G j) (hfN : ∀ x, f x ∈ N)
    (hgap : ∀ x y : K, (x : ℝ) < y → Disjoint (Ioo (x : ℝ) y) K →
      WallJoin G j N (f x) (f y)) :
    ∀ x y, WallJoin G j N (f x) (f y) := by
  exact compact_gap_equivalence hK (fun x y => WallJoin G j N (f x) (f y))
    (fun x => wallJoin_refl (hfball x) (hfN x))
    (fun hxy => wallJoin_symm hxy) (fun hxy hyz => wallJoin_trans hxy hyz)
    (fun x => wallJoin_class_open h hN hf hfball hfN (f x)) hgap

end CriticalFK.P215
