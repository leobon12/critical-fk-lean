import CriticalFK.P1629Reserve
import CriticalFK.P550Support

/-! P1629: smaller buffers with the same protected sets. The chart code reads the protected sets only, so charts for
the smaller buffers are charts for the given ones, and they have a free piece. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1629
open I01

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {B : ℕ}

/-- The buffers without a closed set `F`. -/
def shrink (b : S12.PrivateBuffers B ST1.Sphere) (F : Set ST1.Sphere) : S12.PrivateBuffers B ST1.Sphere :=
  ⟨b.inner, b.protection, fun a => b.buffer a \ F⟩

theorem shrink_separated {b : S12.PrivateBuffers B ST1.Sphere} (hb : b.Separated) {F : Set ST1.Sphere}
    (hF : IsClosed F) (hd : F ⊆ reserveRegion b) : (shrink b F).Separated := by
  refine ⟨fun a => ?_, fun a a' h => (hb.2 a a' h).mono sdiff_subset sdiff_subset⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hb.1 a
  exact ⟨h1, h2, h3.sdiff hF, h4, fun x hx => ⟨h5 hx, fun hxF => hd hxF (mem_iUnion.mpr ⟨a, hx⟩)⟩⟩

theorem shrink_clean {b : S12.PrivateBuffers B ST1.Sphere} {F : Set ST1.Sphere} (h : CleanAt p b ω) :
    CleanAt p (shrink b F) ω := h

/-- An open set whose closure lies in the free region. -/
theorem exists_free (b : S12.PrivateBuffers B ST1.Sphere) (h : (interior (reserveRegion b)).Nonempty) :
    ∃ U : Set ST1.Sphere, IsOpen U ∧ U.Nonempty ∧ closure U ⊆ reserveRegion b := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨W, ⟨hxW, hW⟩, hWU⟩ := (hasBasis_opens_closure x).mem_iff.mp (isOpen_interior.mem_nhds hx)
  exact ⟨W, hW, ⟨x, hxW⟩, hWU.trans interior_subset⟩

/-- Charts for the smaller buffers serve the given ones, with a free piece. -/
theorem add_reservoir (H : Room p ω) {b : S12.PrivateBuffers B ST1.Sphere} {U : Set ST1.Sphere} (hU : IsOpen U)
    (hne : U.Nonempty) {R : FiniteChartCode → Prop} (h : P550.SupportedCharts p (shrink b (closure U)) ω R) :
    P550.SupportedCharts p b ω fun c => R c ∧ c.HasReservoir := by
  obtain ⟨h, E, hE, hpos, hc⟩ := h
  have mono : ∀ r : S12.Retention B ST1.Sphere, r.Complete (shrink b (closure U)) → r.Complete b :=
    fun r hr => ⟨hr.1, fun i a hi => (hr.2 i a hi).trans sdiff_subset⟩
  refine ⟨h, E, hE, hpos, fun m hm => ?_⟩
  obtain ⟨c, h1, h2, h3, h4⟩ := hc m hm
  refine ⟨c, ⟨h1, ?_⟩, mono _ h2, h3, h4.mono fun j hj => ⟨mono _ hj.1, hj.2.1, hj.2.2.1, hj.2.2.2⟩⟩
  exact H.reservoir (b := shrink b (closure U)) hU hne
    (fun a => disjoint_left.mpr fun x hx hxU => hx.2 (subset_closure hxU))
    (h4.mono fun j hj => ⟨hj.1, hj.2.2.1, hj.2.2.2⟩)

#print axioms add_reservoir
end CriticalFK.P1629
