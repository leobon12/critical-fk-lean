import CriticalFK.P1995Read
import CriticalFK.P1996Plan

/-! P2068, part 5: what a good chart shows of its own surface: every sweep of the block is the span of a spot, every terminal the rest of a spot; all pieces are valid from some size on and lie in the window. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2068
open I01 P701 P1621 P1622 P598 P1998 P1995 P1996

section
variable {Ω : Type} [MeasurableSpace Ω]

structure Seen (x : RawSurfaceData Ω) (e : LocalChartType) (W : Set ℂ) (p : Ω × MosaicMarks) : Prop where
  valid : ∀ i r, (mosaicRequests e.1.key.requests)[i]? = some r →
    ∀ᶠ j in atTop, (readMosaicPiece (x.primary.finite j p.1) (x.primary.scale j) (mosaicRequests e.1.key.requests) p.2 i r).Valid (x.primary.scale j) (mosaicRequests e.1.key.requests) p.2
  sweep : ∀ i ∈ e.1.groups.getD e.2.val [], ∀ A t t', (mosaicRequests e.1.key.requests)[i]? = some (.sweep A t t') →
    ∃ l : Spot, IsSpan (surfaceInput x p.1) l ∧ pieceAt x e.1.key.requests p i = span (surfaceInput x p.1) l.1 l.2.1 l.2.2
  terminal : ∀ i ∈ e.1.groups.getD e.2.val [], ∀ A t, (mosaicRequests e.1.key.requests)[i]? = some (.terminal A t) →
    ∃ l : Spot, IsRest (surfaceInput x p.1) l ∧ HasRim (surfaceInput x p.1) l.1 ∧ pieceAt x e.1.key.requests p i = rest .marks (surfaceInput x p.1) l.1 l.2.1
  inside : ∀ i ∈ e.1.groups.getD e.2.val [], pieceAt x e.1.key.requests p i ⊆ pt '' W

theorem cut_zero (s t : ℝ≥0) : cutTime s t 0 = s := by simp [cutTime]
theorem cut_one {s t : ℝ≥0} (h : s ≤ t) : cutTime s t 1 = t := by simp [cutTime, add_tsub_cancel_of_le h]

theorem seen_ae (h1 : S48.TreeExists) (h3 : S48.FanTheorem) (g : P1996.Gap1) {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x) (hm : ∀ c bound, NullMeasurableSet (stableChartEvent x.primary c bound) (x.primary.law.prod mosaicMarkLaw))
    (e : LocalChartType) (K W : Set ℂ) : ∀ᵐ p ∂x.primary.law.prod mosaicMarkLaw, Good .marks x K W e p → Seen x e W p := by
  have sf := P599.marks_sfinite
  have hn : NullMeasurableSet (⋃ bound, stableChartEvent x.primary e.1 bound) (x.primary.law.prod mosaicMarkLaw) := NullMeasurableSet.iUnion fun bound => hm _ bound
  have a1 := (ae_restrict_iff'₀ hn).1 (Locates_of h1 h3 κ Ω x hx e.1)
  have a2 := (ae_restrict_iff'₀ hn).1 (P1867.real_ae h1 h3 (P599.marked_of_surface κ x hx) e.1)
  have a3 : ∀ᵐ p ∂x.primary.law.prod mosaicMarkLaw, _ := Measure.quasiMeasurePreserving_fst.ae (g κ Ω x hx)
  filter_upwards [a1,a2,a3] with p a1 a2 a3 hp
  have hc : p ∈ ⋃ bound, stableChartEvent x.primary e.1 bound := mem_iUnion.2 hp.1.2.1
  obtain ⟨l,L⟩ := a1 hc e.2
  have R := a2 hc
  have at_k : ∀ i ∈ e.1.groups.getD e.2.val [], ∃ k, (e.1.groups.getD e.2.val [])[k]? = some i ∧ wholePiece x e.1 e.2 p k = pieceAt x e.1.key.requests p i := fun i hi => by
    obtain ⟨k,hk⟩ := List.getElem?_of_mem hi
    exact ⟨k,hk,by rw [whole_piece, hk]; rfl⟩
  have kind : ∀ {k i r}, (e.1.groups.getD e.2.val [])[k]? = some i → (mosaicRequests e.1.key.requests)[i]? = some r → kindAt e.1 e.2 k = some (requestKind r) := fun h h' => by
    simp only [kindAt, P1823.pieceRequest, h, Option.bind_some, h', Option.map_some]
  refine ⟨fun i r hr => ?_,fun i hi A t t' hr => ?_,fun i hi A t hr => ?_,fun i hi => ?_⟩
  · exact P1311.Legal.at (R.mono fun j hj => hj.1.2.1) hr
  · obtain ⟨k,k1,k2⟩ := at_k i hi
    obtain ⟨s1,s2⟩ := L.sweep k (kind k1 hr)
    refine ⟨l k,s1,?_⟩
    have := (a3 _ _ _ _).1 (s2 0 1 (by norm_num))
    have hle : (l k).2.1 ≤ (l k).2.2 := by obtain ⟨-,-,h,-⟩ := s1; exact h.le
    rw [min_self, cut_zero, cut_one hle] at this
    rw [← k2, ← limit_whole]; exact this
  · obtain ⟨k,k1,k2⟩ := at_k i hi
    obtain ⟨s1,s2,s3⟩ := L.terminal k (kind k1 hr)
    refine ⟨l k,s1,s2,?_⟩
    rw [← k2, ← limit_whole]; exact (a3 _ _ _ 0).2 s3
  · obtain ⟨k,k1,k2⟩ := at_k i hi
    rw [← k2]; exact (inside_of hp.2.2).1 k
end

end CriticalFK.P2068
