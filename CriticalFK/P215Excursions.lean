import CriticalFK.P215ApproximationFinite
import CriticalFK.P215Times

/-! A deterministic form of the small-active-hole argument in L6.9.
Its geometric hypothesis is explicit and still has to be established for
the canonical sweep; this file makes no probabilistic transfer claim. -/
noncomputable section
open Set Filter Topology IGBlueprint
namespace CriticalFK.P215
open S10 IGBlueprint.Lib

/-- Each excursion lies in a small set with connected reached boundary.
The same diameter bound controls both the excursion and that boundary. -/
def ExcursionMesh (G : WallGraph) (j : ℕ) (a : Curve) (r : ℝ) : Prop :=
  ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 →
    a.run s ∈ graphBall G j → a.run t ∈ graphBall G j →
    (∀ u ∈ Ioo s t, a.run u ∉ graphBall G j) →
    ∃ C : Region, IsPreconnected C ∧ C ⊆ graphBall G j ∧
      a.run s ∈ C ∧ a.run t ∈ C ∧ sDiam (C ∪ a.run '' Icc s t) ≤ r

theorem hitting_times_compact {G : WallGraph} {j : ℕ}
    (hc : IsCompact (graphBall G j)) (a : Curve) :
    IsCompact {t : ℝ | t ∈ Icc 0 1 ∧ a.run t ∈ graphBall G j} :=
  isCompact_Icc.inter_right (hc.isClosed.preimage (N17_2Window.continuous_run a))

/-- On a short portion of the path, the gap argument replaces all possible
excursions by a single finite wall-arc connection. -/
theorem wallJoin_of_mesh_portion {G : WallGraph} {j : ℕ} {a : Curve}
    (hc : IsCompact (graphBall G j)) (hl : ShortConnections G j)
    {r : ℝ} (hr : 0 < r) (hm : ExcursionMesh G j a r)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1)
    (has : a.run s ∈ graphBall G j) (hat : a.run t ∈ graphBall G j)
    {x : Sph} (hsmall : ∀ u ∈ Icc s t, dist (a.run u) x ≤ r) :
    WallJoin G j (Metric.ball x (3 * r)) (a.run s) (a.run t) := by
  let K : Set ℝ := {u | u ∈ Icc s t ∧ a.run u ∈ graphBall G j}
  have hK : IsCompact K :=
    isCompact_Icc.inter_right (hc.isClosed.preimage (N17_2Window.continuous_run a))
  let f : K → Sph := fun u => a.run u
  have hf : Continuous f := (N17_2Window.continuous_run a).comp continuous_subtype_val
  have hfN : ∀ u : K, f u ∈ Metric.ball x (3 * r) := fun u =>
    (hsmall u u.property.1).trans_lt (by linarith)
  apply wallJoin_of_excursion_gaps hK hl Metric.isOpen_ball hf
    (fun u => u.property.2) hfN _ ⟨s, ⟨le_rfl, hst⟩, has⟩ ⟨t, ⟨hst, le_rfl⟩, hat⟩
  intro u v huv hgap
  obtain ⟨C, hC, hCB, huC, hvC, hdiam⟩ := hm u v
    (hs.trans u.property.1.1) huv (v.property.1.2.trans ht)
    u.property.2 v.property.2 (fun w hw hwB => Set.disjoint_left.mp hgap hw
      ⟨⟨u.property.1.1.trans hw.1.le, hw.2.le.trans v.property.1.2⟩, hwB⟩)
  apply wallJoin_of_preconnected hl Metric.isOpen_ball hC hCB _ huC hvC
  intro z hz
  have hd : dist z (a.run u) ≤ r :=
    (sdist_le_diameter (Or.inl hz) (Or.inl huC)).trans hdiam
  have hu' := hsmall u u.property.1
  exact (dist_triangle z (a.run u) x).trans_lt
    ((add_le_add hd hu').trans_lt (by linarith))

end CriticalFK.P215
