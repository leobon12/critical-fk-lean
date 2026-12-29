import CriticalFK.P84Triangle
import CriticalFK.P564FanBorel
import CriticalFK.I01DefsMosaics

/-! P536: cells and stars of the raw pieces are compact sets of the flag sphere. -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CriticalFK.P536
open I01 P564

/-! Cells and stars are compact, also for invalid pieces. -/

theorem flag_continuous {n : ℕ+} (M : ST1.Decorated n) (t : ST1.Flag n) :
    Continuous (ST1.flagInclusion M.1.val t) :=
  continuous_quot_mk.comp (continuous_const.prodMk continuous_id)

theorem side_compact {n : ℕ+} (M : ST1.Decorated n) (a : S03.TutteSide M) :
    IsCompact (tutteSideTrace M a) := by
  have hb (i : Fin 3) : IsCompact {p : ST1.Triangle | ST1.barycentric p i = 0} := by
    refine IsClosed.isCompact ?_
    have : Continuous fun p : ST1.Triangle => ST1.barycentric p i := by
      unfold ST1.barycentric
      fin_cases i <;> simp <;> fun_prop
    exact isClosed_eq this continuous_const
  unfold tutteSideTrace
  split
  · exact (hb 1).image (flag_continuous M _)
  · exact ((hb _).image (flag_continuous M _)).union ((hb _).image (flag_continuous M _))

theorem disk_compact {n : ℕ+} {M : ST1.Decorated n} (C : EmbeddedDisk M) : IsCompact C.cell := by
  refine (IsCompact.union ?_ (isCompact_iUnion fun a => side_compact M _)).union ?_
  · exact (Set.toFinite C.flags).isCompact_biUnion fun t _ => isCompact_range (flag_continuous M t)
  · by_cases h : C.filling.1 = 0 <;> simp [h]

theorem slice_compact {n : ℕ+} {M : ST1.Decorated n} (r : RingPanel M) (lo hi : ℕ) :
    IsCompact (r.slice lo hi) :=
  (Set.toFinite (r.sliceFlags lo hi)).isCompact_biUnion
    fun t _ => isCompact_range (flag_continuous M t)

theorem active_compact {n : ℕ+} {M : ST1.Decorated n} (z : PeelState M) :
    IsCompact (activeEdgeTrace z) := by
  refine isCompact_iUnion fun a => ?_
  by_cases h : sideNumber (z.disk.dart a) = z.frame.active
  · simpa only [h, iUnion_true] using side_compact M _
  · simp [h]

theorem exposed_compact {k : ℕ} (x : FiniteSample k) (z : PeelState (ST1.representative x.1.1))
    (e : PeelEvent (ST1.representative x.1.1)) : IsCompact (exposedOperation x z e) := by
  unfold exposedOperation
  split
  · exact active_compact z
  · exact (slice_compact _ _ _).union (active_compact z)

theorem getD_compact {A X : Type*} [TopologicalSpace X] (o : Option A) (F : A → Set X)
    (h : ∀ a, IsCompact (F a)) : IsCompact ((o.map F).getD ∅) := by
  cases o with
  | none => exact isCompact_empty
  | some a => exact h a

theorem cell_compact {x : PalmSample} (p : MosaicPiece x) : IsCompact p.cell := by
  unfold MosaicPiece.cell
  split
  · exact isCompact_empty
  · exact slice_compact _ _ _
  · exact slice_compact _ _ _
  · exact slice_compact _ _ _
  · exact getD_compact _ _ fun z => disk_compact z.disk
  · exact isCompact_iUnion fun i => (disk_compact _).union
      (getD_compact _ _ fun z => exposed_compact x.2.1 z _)
  · exact getD_compact _ _ active_compact

theorem star_compact {x : PalmSample} (p : MosaicPiece x) : IsCompact p.star := by
  refine isCompact_iUnion fun t => ?_
  by_cases h : ∃ i : Fin 3, ST1.flagInclusion (ST1.representative x.2.1.1.1).1.val t
      (ST1.triangleCorner i) ∈ p.cell
  · simpa only [h, iUnion_true] using isCompact_range (flag_continuous _ t)
  · simp [h]

end CriticalFK.P536
