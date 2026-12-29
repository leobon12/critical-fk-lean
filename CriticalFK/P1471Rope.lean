import CriticalFK.P1471Stop
import CriticalFK.P1665Kids
import CriticalFK.P1160Quiet
import CriticalFK.P947

/-! P1471: chains whose marks avoid the lifetimes (`Rope`), and their late parts (`Line`), where all maps are large and realize the chart.
Changing the root of a disk changes neither its darts nor its cell. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1471
open S08 I01 P1153 P1159 P1163 P560 P1696

theorem reroot_same {n : ℕ+} {M : ST1.Decorated n} (D : EmbeddedDisk M) (hD : P872.Exact D) (i : ℕ) :
    range (D.rerootAt i).dart = range D.dart ∧ (D.rerootAt i).cell = D.cell := by
  by_cases h : ∃ (E : S03.Disk D.filling.1) (e : S03.DiskDart E ≃ S03.DiskDart D.filling.2),
      ∃ r, S03.boundaryDart D.filling.2 i = some r ∧
      (∀ a, e (S03.diskFlip E a) = S03.diskFlip D.filling.2 (e a)) ∧
      (∀ a, e (S03.diskNext E a) = S03.diskNext D.filling.2 (e a)) ∧
      (∀ a, S03.diskCrossed E a ↔ S03.diskCrossed D.filling.2 (e a)) ∧
      ∀ j < D.filling.1, (S03.boundaryDart E j).map e = some ((S03.diskNext D.filling.2)^[j] r)
  swap
  · have h0 : D.rerootAt i = D := by unfold EmbeddedDisk.rerootAt; exact dite_eq_right h
    rw [h0]; exact ⟨rfl, rfl⟩
  obtain ⟨E, h0, hr, hE⟩ : ∃ E : EmbeddedDisk M, D.rerootAt i = E ∧ range E.dart = range D.dart ∧ P872.Exact E ∧
      E.filling.1 = D.filling.1 ∧ E.anchor = D.anchor ∧ E.blue = D.blue := by
    refine ⟨⟨⟨D.filling.1, h.choose⟩, D.dart ∘ h.choose_spec.choose, D.anchor, D.blue⟩, by unfold EmbeddedDisk.rerootAt; exact dite_eq_left h, h.choose_spec.choose.surjective.range_comp _, ?_, rfl, rfl, rfl⟩
    obtain ⟨r, -, h1, h2, h3, -⟩ := h.choose_spec.choose_spec
    refine ⟨fun a => ?_, fun a => (h3 a).trans (hD.2.1 _), fun a ha => ?_⟩
    · exact (congrArg D.dart (h1 a)).trans (hD.1 _)
    · exact (congrArg D.dart (h2 a)).trans (hD.2.2 _ ((h3 a).1 ha))
  obtain ⟨hE, h1, h2, h3⟩ := hE
  rw [h0]
  refine ⟨hr, ?_⟩
  have h4 : E.flags = D.flags := by
    unfold EmbeddedDisk.flags
    rw [(P947.triangles_sub hD hr).antisymm (P947.triangles_sub hE hr.symm)]
  have h5 : E.edgeSkeleton = D.edgeSkeleton := by
    unfold EmbeddedDisk.edgeSkeleton
    rw [← biUnion_range (f := E.dart) (g := tutteSideTrace M), hr, biUnion_range]
  simp only [EmbeddedDisk.cell, h4, h5, h1, h2, h3]

/-- A chain with marks which are not lifetimes. -/
structure Rope (c : FiniteChartCode) (P : ℕ → ℝ) (x : ℕ → PalmSample) (t : S12.PrimaryInput) (m : MosaicMarks) : Prop where
  chain : P1822.Chain c P x t m
  off : P1160.Quiet (limitOf t) m

structure Line (c : FiniteChartCode) (P : ℕ → ℝ) (x : ℕ → PalmSample) (t : S12.PrimaryInput) (H : ∀ j, Placement (x j)) (m : MosaicMarks) :
    Prop where
  good : Good P x t H
  track : P1819.Track c P x t m
  off : P1160.Quiet (limitOf t) m
  real : ∀ j, c.Realized (x j) (P j) m

/-- The late part of a rope is a line. -/
theorem Rope.line {c P x t m} (h : Rope c P x t m) : ∃ N, ∀ H, Line c (fun j => P (j + N)) (fun j => x (j + N)) t H m := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.chain.track.real.and (h.chain.track.scale.eventually_gt_atTop 1))
  have hs : Tendsto (fun j : ℕ => j + N) atTop atTop := tendsto_add_atTop_nat N
  have T : P1819.Track c (fun j => P (j + N)) (fun j => x (j + N)) t m :=
    { scale := h.chain.track.scale.comp hs, tree := h.chain.track.tree, apart := h.chain.track.apart, quiet := h.chain.track.quiet
      node := fun a => (h.chain.track.node a).comp hs, even := fun i => hs.eventually (h.chain.track.even i)
      place := fun j => h.chain.track.place _, seeds := fun j => h.chain.track.seeds _, real := hs.eventually h.chain.track.real }
  refine ⟨N, fun H => ⟨?_, T, h.off, fun j => (hN _ (Nat.le_add_left N j)).1⟩⟩
  have F := T.fit H
  exact ⟨F.base, F.full, h.chain.fine, fun j => (hN _ (Nat.le_add_left N j)).2⟩

section
variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {t : S12.PrimaryInput} {H : ∀ j, Placement (x j)} {m : MosaicMarks}

theorem Line.vals (K : Line c P x t H m) (A : S12.Address) : P1160.Good (P1160.val ((seqData P x t H).limit ()) A) := by
  have h := (K.good.fine.nice A).good
  unfold P1160.val
  rw [P1160.perimeter_start]
  exact h

theorem Line.legal (K : Line c P x t H m) : P1311.Legal (seqData P x t H) () m c.key.requests := .of_forall fun j => (K.real j).1.2.1

end
end CriticalFK.P1471
