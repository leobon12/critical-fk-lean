import CriticalFK.P1700Read
import CriticalFK.P1700Weld

/-! P1700: `P1637.Gap3` from three pieces: `SoftPictures` (soft topology), `StepDrawn` (one step), `TurnDirect` (orientation). -/
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Classical NNReal ENNReal CriticalFK.P144
namespace CriticalFK.P1700
open S07 S48 P1637

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

theorem turn_root {Φ : FanSpace T Z} (h0 : Φ.start = none) (z : Z) : turnAt Φ z [] = Φ.marks z [] 0 :=
  ite_eq_left (P661.root_fresh h0 z)

/-- One side: two good fans with the same paths and turns. -/
theorem side_homeo (h1 : SoftPictures) (h2 : StepDrawn) {Φ : FanSpace T Z} (h0 : Φ.start = none) {z z' : Z} (hz : Good Φ z)
    (hz' : Good Φ z') (hp : Φ.path z = Φ.path z') (hs : turnAt Φ z = turnAt Φ z') : ∃ G : ClosedDisk ≃ₜ ClosedDisk,
      (∀ t (w : ClosedDisk), w.1 = (Φ.rooted z []).label t → (G w).1 = (Φ.rooted z' []).label t) ∧
      ∀ a (w : ClosedDisk), w.1 ∈ Φ.view z a '' closedBall 0 1 ↔ (G w).1 ∈ Φ.view z' a '' closedBall 0 1 := by
  have f1 := follows_of h2 hz
  have f2 := follows_of h2 hz'
  rw [← hp, ← hs] at f2
  obtain ⟨G, g1, g2⟩ := h1 _ _ _ _ f1 f2
  refine ⟨G, fun t w hw => ?_, fun a w => ?_⟩
  · have r1 : RegularDisk (T.disk (Φ.node z [])) := (hz.step []).1.1
    have r2 : RegularDisk (T.disk (Φ.node z' [])) := (hz'.step []).1.1
    rw [P660.rooted_eq h0, P495.rerootDisk_label r1, ← turn_root h0] at hw
    rw [P660.rooted_eq h0, P495.rerootDisk_label r2, ← turn_root h0]
    have e1 := (h2 Ω T _ (hz.step []).1 (hz.kids [])).1 (-turnAt Φ z [] + t)
    have e2 := (h2 Ω T _ (hz'.step []).1 (hz'.kids [])).1 (-turnAt Φ z [] + t)
    have e3 := g1 [] ((fanCode (Φ.path z) (turnAt Φ z)).rim [] (-turnAt Φ z [] + t)) w (hw.trans e1)
    rw [← hs]
    refine e3.trans (Eq.trans ?_ e2.symm)
    change point T (Φ.node z' []) (occ (Φ.path z []) (rimAt (Φ.path z []) _)) = point T (Φ.node z' []) (occ (Φ.path z' []) (rimAt (Φ.path z' []) _))
    rw [hp]
  · have := g2 a w
    rwa [fanPicture_view, fanPicture_view] at this

/-- **`CellsAgree` from the three pieces.** -/
theorem cells_agree (hM : FanMesh) (h1 : SoftPictures) (h2 : StepDrawn) (h3 : TurnDirect) : CellsAgree := by
  intro Ω Z _ _ _ _ T Φ h h0 Y _ _ μ q q' hq hq' hl hl' ht
  have a1 := fans_both h (good_ae hM h)
  have a2 := length_pos h
  have b1 := a1; have b2 := a2
  rw [← hl] at a1 a2
  rw [← hl'] at b1 b2
  filter_upwards [ht, ae_of_ae_map hq.aemeasurable a1, ae_of_ae_map hq.aemeasurable a2, ae_of_ae_map hq'.aemeasurable b1,
    ae_of_ae_map hq'.aemeasurable b2] with y t1 t2 t3 t4 t5 e e' w u w' u'
  have key := read_tree t1 t3 t5 (fun s => (t2 s).step) fun s => (t4 s).step
  choose G g1 g2 using fun s => side_homeo h1 h2 h0 (t2 s) (t4 s) (key s).1 (key s).2
  have hd : ∀ s, RegularDisk (rootDisk Φ (q y).2 s) := fun s => ((t2 s).step []).1.1
  have hd' : ∀ s, RegularDisk (rootDisk Φ (q' y).2 s) := fun s => ((t4 s).step []).1.1
  obtain ⟨g, hg⟩ := glue_homeo h0 hd hd' w w' g1
  exact ⟨g, glue_direct h3 h0 hd hd' u u' g1 hg,
    glue_cells (fun s a => P660.view_maps (t2 s).step a []) (fun s a => P660.view_maps (t4 s).step a []) g2 hg⟩

end CriticalFK.P1700
#print axioms CriticalFK.P1700.cells_agree
