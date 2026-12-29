import CriticalFK.P534Embed

/-! P534: **the tree determines the glued sphere**, for single pairs (after `P1700.cells_agree`, `P1701.Gap4_of` and `P1637.treeDetermines_of`). -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal Classical ProbabilityTheory
namespace CriticalFK.P534
open S08 S48 I01 P1637 P1700

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} {μ : Measure (Core Z)}

/-- A pair whose sphere can be read from its tree. -/
structure ReadPair (Φ : FanSpace T Z) (q : Core Z) : Prop where
  pos : 0 < q.2.1
  good : ∀ s, P1700.Good Φ (q.2.2 s)
  sample : ∀ s, P913.SampleGood Φ (q.2.2 s)
  mesh : ∀ s, ∀ ε > 0, {a | ε ≤ diam (Φ.view (q.2.2 s) a '' closedBall 0 1)}.Finite

theorem UnitCore.read [StandardBorelSpace Ω] [StandardBorelSpace Z] (hμ : UnitCore Φ μ) (hM : CriticalFK.S48.FanMesh) (h : IsFan Φ) :
    ∀ᵐ q ∂μ, ReadPair Φ q := by
  filter_upwards [hμ.pos h, hμ.fan h (good_ae hM h), hμ.fan h (P913.sampleGood_ae h), hμ.fan h (hM Ω Z T Φ h)] with q a1 a2 a3 a4
  exact ⟨a1, a2, a3, a4⟩

/-- The cells of two pairs with one tree correspond. -/
theorem read_cells (h0 : Φ.start = none) {q q' : Core Z} (hq : ReadPair Φ q) (hq' : ReadPair Φ q') (ht : coreTree Φ q = coreTree Φ q')
    {e e' : Bool → SphereClosureMap} (w : Welded Φ q.2 e) (u : Upright e) (w' : Welded Φ q'.2 e') (u' : Upright e') :
    ∃ g : ST1.Sphere ≃ₜ ST1.Sphere, Direct g ∧ ∀ A, g '' gluedCell Φ q.2 e A = gluedCell Φ q'.2 e' A := by
  have key := read_tree ht hq.pos hq'.pos (fun s => (hq.good s).step) fun s => (hq'.good s).step
  choose G g1 g2 using fun s => side_homeo P1710.Gap1_of P1711.Gap2_of h0 (hq.good s) (hq'.good s) (key s).1 (key s).2
  have hd : ∀ s, RegularDisk (rootDisk Φ q.2 s) := fun s => ((hq.good s).step []).1.1
  have hd' : ∀ s, RegularDisk (rootDisk Φ q'.2 s) := fun s => ((hq'.good s).step []).1.1
  obtain ⟨g, hg⟩ := glue_homeo h0 hd hd' w w' g1
  exact ⟨g, glue_direct P1712.Gap3_of h0 hd hd' u u' g1 hg,
    glue_cells (fun s a => P660.view_maps (hq.good s).step a []) (fun s a => P660.view_maps (hq'.good s).step a []) g2 hg⟩

/-- **A sphere glued from one pair is glued from every pair with the same tree.** -/
theorem read_glued (h0 : Φ.start = none) {q q' : Core Z} (hq : ReadPair Φ q) (hq' : ReadPair Φ q') (ht : coreTree Φ q = coreTree Φ q')
    (hw : ∃ e, Welded Φ q.2 e ∧ Upright e) {E : EmbeddedPart} (hE : Glued Φ q' E) : Glued Φ q E := by
  obtain ⟨e, b1, b2⟩ := hw
  obtain ⟨e', c1, c2, c3⟩ := hE
  obtain ⟨g, d1, d2⟩ := read_cells h0 hq hq' ht b1 b2 c1 c2
  have k1 := after_welded h0 (fun side => ((hq.good side).step []).1.1) b1 g
  refine ⟨after g e, k1, after_upright b2 d1, ?_⟩
  have k3 : ∀ A, gluedCell Φ q.2 (after g e) A = gluedCell Φ q'.2 e' A := fun A => by
    rw [← d2 A]
    exact after_image g e _ (P660.view_maps (hq.good _).step _ []).image_subset
  have hf := P1701.tree_facts hq.sample hq'.sample ht
  refine P1701.fits_of (q := q.2) (q' := q'.2) (e' := e') ⟨h0, hq.sample, hq'.sample, hq.mesh, hq'.mesh, k1, c1, fun s a => ?_,
    fun s a => (hf s a).1, fun s a => (hf s a).2.1, fun s a => (hf s a).2.2⟩ c3
  have := k3 (sideAddress s a)
  unfold gluedCell at this
  rw [P1701.side_address] at this
  exact this

end CriticalFK.P534
#print axioms CriticalFK.P534.read_glued
