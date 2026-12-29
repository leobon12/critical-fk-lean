import CriticalFK.P1343Count
import CriticalFK.P1343Bound
import CriticalFK.P1343Limit
import CriticalFK.P1341Base
import CriticalFK.P1115
import CriticalFK.P1117Final

/-! P1343: `P880.Gap1`. At almost every retained sample every local ring slice has, at some finite size, an inner slot
which is no named end; its counts of ring slices are a unit vector and its row counts are at most two. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1343
open I01 S03 P880

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}

/-- A finite list without repetition, longer than the list of named ends, has a regular member. -/
theorem exists_regular {l d : List ℕ} (h : l.Nodup) (hl : d.length < l.length) : ∃ s ∈ l, s ∉ d := by
  by_contra hn
  push Not at hn
  exact absurd (h.subperm hn).length_le (by omega)

/-- One retained sample. -/
theorem sample {ω : Ω} {m : MosaicMarks} (g : P1374.Base p ω) (hS : SliceBalance p ω)
    (hcut : ∀ j, (∃ pair, embeddedCut (markedLoop (p.finite j ω)) = some pair) ∧ 0 < palmBlue (p.finite j ω))
    {c : FiniteChartCode} (hR : ∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m) (a : Fin c.key.schema.chunks) :
    ∃ n s, c.Realized (p.finite n ω) (p.scale n) m ∧ RegularSlot c (p.finite n ω) (p.scale n) m s ∧
      atomE c (p.finite n ω) (p.scale n) m s = Pi.single a 1 ∧
      ∀ q, |rowCount c (p.finite n ω) (p.scale n) m s q| ≤ 2 := by
  have piece : ∀ j, c.Realized (p.finite j ω) (p.scale j) m → ∃ i r, (mosaicRequests c.key.requests)[i]? = some r ∧
      r.isChunk = true ∧ pieceWithChunk (finiteMosaicPieces (p.finite j ω) (p.scale j) c.key.requests m) a =
        some (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests c.key.requests) m i r) := by
    intro j hj
    obtain ⟨w, h1⟩ := P1117.chunk_exists (x := p.finite j ω) (P := p.scale j) (m := m) c.key.requests a
    obtain ⟨i, r, hi, hr, h⟩ := chunk_piece h1
    exact ⟨i, r, hi, hr, h1.trans (congrArg some h)⟩
  -- finitely many places in the list of requests; at every one all large sizes give long slices
  have large : ∀ᶠ j in atTop, ∀ i ∈ Finset.range (mosaicRequests c.key.requests).length, ∀ r,
      (mosaicRequests c.key.requests)[i]? = some r → r.isChunk = true → ends c <
        (chunkSlots (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests c.key.requests) m i r) false).length := by
    refine (Finset.eventually_all _).2 fun i _ => ?_
    cases hi : (mosaicRequests c.key.requests)[i]? with
    | none => exact Eventually.of_forall fun j r h => by cases h
    | some r =>
      by_cases hr : r.isChunk = true
      · filter_upwards [chunk_grows g hS hcut hr (hR.mono fun j hj => (P865.fine_of hj.1).valid i r hi) (ends c)]
          with j hj r' h _
        cases h; exact hj
      · exact Eventually.of_forall fun j r' h h' => by cases h; exact absurd h' hr
  obtain ⟨n, hn, hL⟩ := (hR.and large).exists
  obtain ⟨i, r, hi, hr, hp⟩ := piece n hn
  have A := P865.fine_of hn.1
  have hlong := hL i (Finset.mem_range.2 (List.getElem?_eq_some_iff.1 hi).1) r hi hr
  have hnd : (chunkSlots (readMosaicPiece (p.finite n ω) (p.scale n) (mosaicRequests c.key.requests) m i r) false).Nodup :=
    slots_nodup (chunk_tidy hr (A.valid i r hi)) _ _ _
  obtain ⟨s, hs, hreg⟩ := exists_regular hnd ((distinguished_le hn).trans_lt hlong)
  exact ⟨n, s, hn, hreg, atomE_single hn.1 a hp hs, rowCount_le A hreg⟩

/-- **`P880.Gap1`.** -/
theorem Gap1_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P880.Gap1 := by
  intro Ω _ p B buffers _ hp k
  by_cases hc : (chartIndex k).1.Compilable
  swap
  · have h0 : compiledChartLaw p buffers k = 0 := ite_eq_right hc
    rw [h0]; exact ae_zero.symm ▸ Filter.eventually_bot
  have : IsProbabilityMeasure p.law := hp.1.2.2.1.1
  have := P657.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have hg : ∀ᵐ ω ∂p.law, P1374.Base p ω ∧ SliceBalance p ω ∧
      ∀ j, (∃ pair, embeddedCut (markedLoop (p.finite j ω)) = some pair) ∧ 0 < palmBlue (p.finite j ω) := by
    filter_upwards [P1341.tame_ae h1 h3 hp, P872.mesh_of_marked hp, P872.finite_ae hp.1 P872.palm_ae] with ω a b d
    exact ⟨a.base, b.2.2.2.2, d⟩
  have h4 : ∀ᵐ z ∂p.law.prod mosaicMarkLaw, _ := Measure.quasiMeasurePreserving_fst.ae hg
  have hE : MeasurableSet (stableChartEvent p (chartIndex k).1 (chartIndex k).2) := by
    have : stableChartEvent p (chartIndex k).1 (chartIndex k).2 =
        ⋃ N, ⋂ j ≥ N, finiteChartEvent p (chartIndex k).1 (chartIndex k).2 j := by
      ext z; simp [stableChartEvent, eventually_atTop]
    rw [this]
    exact .iUnion fun N => .iInter fun j => .iInter fun _ => P1115.event_measurable p _ _ j (hp.1.2.1 j).2.1
  rw [compiledChartLaw_of p buffers k hc]
  refine ae_restrict_of_ae ?_
  unfold limitChartMeasure
  filter_upwards [ae_restrict_of_ae h4, ae_restrict_mem hE] with z ⟨g, hS, hcut⟩ hz
  intro c b a _
  obtain ⟨n, s, e1, e2, e3, e4⟩ := sample g hS hcut (hz.mono fun j hj => hj.2) a
  exact ⟨n, s, e1, e2, e3, fun i => e4 _⟩

end CriticalFK.P1343
#print axioms CriticalFK.P1343.Gap1_of
