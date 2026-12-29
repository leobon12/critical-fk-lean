import CriticalFK.P2137Users
import CriticalFK.P1997Terminal

/-! P2031, part 3: `P2137.part_ae` with one more clause (`parent`): the ring at d belongs to a child of the address e which the request of the piece follows (central ring: d = e = []). The proof is the one of P2137.
`apart_ae`: different addresses have different finite callers, so e is unique. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2031
open I01 P1153 P1374 P1823 P2137
open K13 (Data Visit)
open P1481 (FaceLike)
open P1867 (Seen RingRun panelAt cutAt partShape)
open P2067 (Toured ringPath turned)

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}

/-- Different addresses have different finite callers. -/
theorem apart_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {κ : SurfaceKind} {T : CostUnits} {F : LocalReaders} {L : BlockLimits Ω} (hx : IsSurfaceBlocks κ x T F L)
    {c : FiniteChartCode} (hc : c.Separable) : ∀ᵐ z ∂allChartMeasure x.primary c, ∀ n a b, P873.Follows x.primary z.1 n a → P873.Follows x.primary z.1 n b → a = b := by
  filter_upwards [P1997.ready_ae h1 h3 hx hc] with z ⟨N, R⟩ n a b ha hb
  exact P1772.same R.run ((tendsto_add_atTop_nat N).eventually ((ha.and hb).mono fun j hj => hj.1.symm.trans hj.2)).frequently

/-- d belongs to the address e. -/
def Parent (e d : S12.Address) : Prop := (e = [] ∧ d = []) ∨ ∃ n, d = P598.kid e n

/-- **All parts of all ring pieces of a chart**: for almost every point there is, for every ring piece, one address d (the child, or [] for the central ring), so that for every exploration the part between the fractions s and t is the
arc of the ring of d between the corresponding positions. A whole ring has the positions 0 and 1. -/
theorem part_parent (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {κ : SurfaceKind} (hx : IsSurface κ x) (c : FiniteChartCode) :
    ∀ᵐ z ∂allChartMeasure x.primary c, ∀ (b : Fin c.blocks) (k : ℕ) (r : MosaicRequest), pieceRequest c b k = some r → isRing r = true →
      0 ≤ (spotOf z.2 r).1 ∧ (spotOf z.2 r).1 < (spotOf z.2 r).2 ∧ (spotOf z.2 r).2 ≤ 1 ∧ ∃ d, (d = [] ↔ r.isJump = false) ∧ Own (x.primary.limit z.1).tree d ∧ (∃ e, P873.Follows x.primary z.1 r.address e ∧ Parent e d) ∧
        ∀ D V, Toured (surfaceInput x z.1) D V → ∀ s t : ℚ, P1996.limitOf P1856.part x c b z (.inr (k,s,t)) =
          if cutAt (spotOf z.2 r).1 (spotOf z.2 r).2 s < cutAt (spotOf z.2 r).1 (spotOf z.2 r).2 (min t 1) ∧ cutAt (spotOf z.2 r).1 (spotOf z.2 r).2 s < 1 then
            ringPath (surfaceInput x z.1) D V d '' Icc (cutAt (spotOf z.2 r).1 (spotOf z.2 r).2 s) (min (cutAt (spotOf z.2 r).1 (spotOf z.2 r).2 (min t 1)) 1) else ∅ := by
  have hp := P599.marked_of_surface κ x hx
  have := P599.Cut.markLaw_sfinite
  filter_upwards [P1867.real_ae h1 h3 hp c, ae_restrict_of_ae (P1867.good_ae h1 h3 hp),
    ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae (P1860.fit_ae h1 h3 hx))] with z hc hgood hfit b k r hb hr
  obtain ⟨-, -, hf⟩ := hgood
  obtain ⟨S, S'⟩ := hfit
  obtain ⟨i, hk, hi⟩ := P1867.request_of hb
  have hl : P1311.Legal x.primary z.1 z.2 c.key.requests := hc.mono fun j hj => hj.1.2.1
  have hv := hl.at hi
  have hcell : ∀ (s t : ℚ) j, P1996.refinedCell P1856.part c b (x.primary.finite j z.1) (x.primary.scale j) z.2 (.inr (k,s,t)) =
      P1856.part (readMosaicPiece (x.primary.finite j z.1) (x.primary.scale j) (mosaicRequests c.key.requests) z.2 i r) s (min t 1) := fun s t j => by
    have : blockPiece c b (x.primary.finite j z.1) (x.primary.scale j) z.2 k = some (readMosaicPiece (x.primary.finite j z.1) (x.primary.scale j) (mosaicRequests c.key.requests) z.2 i r) := by
      unfold blockPiece; rw [hk]; exact P1179.pieces_get hi
    simp [P1996.refinedCell, this]
  rcases P1867.ring_cases hr with ⟨n, κ, hF⟩ | ⟨T, U, rfl⟩
  · have hread := hv.mono fun j hj => P1481.face_read hF hj
    obtain ⟨hκ, -, -, -⟩ := hread.exists.choose_spec
    obtain ⟨a, m, v, I, τ, hfo, hav, hI, h0, hk'⟩ := finite_pick S (A := n) hκ (rank := z.2.2[i]?.getD 0) (hread.mono fun j h => h.2.1)
      (hread.mono fun j ⟨_, _, _, l, _, _, _, _, h, _⟩ => by rw [h]; rfl).frequently
    obtain ⟨H, -⟩ := step_run (h := c.key.requests) (i := i) (u := z.2) S S' hF hfo hav hI h0 hk'
    have hd : P598.kid a m ≠ [] := by rw [show P598.kid a m = P873.child a m from P1860.kid_child a m]; exact (P1696.child_ne a m).1
    have hout := P1867.outer_ends hl hi hF
    rcases hF with rfl | ⟨T, U, rfl⟩
    · refine ⟨le_rfl, one_pos, le_rfl, P598.kid a m, by simp [hd, MosaicRequest.isJump], H.sign, ⟨a, hfo, .inr ⟨m, rfl⟩⟩, fun D V T₀ s t => ?_⟩
      unfold P1996.limitOf
      simp only [hcell]
      refine part_set S S' T₀ le_rfl zero_le_one (H.part (start := fun _ => 0) (stop := fun j => (panelAt x.primary z.1 z.2 c.key.requests i (.face n κ) j).outer) le_rfl one_pos
        (fun h => ⟨rfl, ?_⟩) (.of_forall fun j => by simp) (.of_forall fun j => by simp) (.of_forall fun j => ?_))
      · have h' : max (s : ℝ) 0 = 1 := by simpa [cutAt] using h
        rcases max_choice (s : ℝ) 0 with h'' | h'' <;> rw [h''] at h'
        · exact_mod_cast h'
        · exact absurd h' zero_ne_one
      · have e : (readMosaicPiece (x.primary.finite j z.1) (x.primary.scale j) (mosaicRequests c.key.requests) z.2 i (.face n κ)).request = .face n κ := P562.readMosaicPiece_request ..
        simp [P1856.part, e]
    · obtain ⟨j, hj, hcj, ho⟩ := (hv.and (hc.and hout)).exists
      have hj' := hj.2.2.2
      rw [P562.readMosaicPiece_request] at hj'
      obtain ⟨-, i1, i2, i3, i4, i5, i6, i7, -⟩ := hj'
      rw [ho.1, ho.2] at i7
      have i8 := P1867.lt_of_floor (Nat.cast_nonneg _) i7
      refine ⟨i5, i8, i6, P598.kid a m, by simp [hd, MosaicRequest.isJump], H.sign, ⟨a, hfo, .inr ⟨m, rfl⟩⟩, fun D V T₀ s t => ?_⟩
      unfold P1996.limitOf
      simp only [hcell]
      refine part_set S S' T₀ i5 i8.le (H.part (start := fun j => (readMosaicPiece (x.primary.finite j z.1) (x.primary.scale j) (mosaicRequests c.key.requests) z.2 i (.chunk n κ T U)).outerStart)
        (stop := fun j => (readMosaicPiece (x.primary.finite j z.1) (x.primary.scale j) (mosaicRequests c.key.requests) z.2 i (.chunk n κ T U)).outerStop) i5 i8
        (P1867.fair_cut hf hi rfl hcj i1 i2 i3 i4 i5 i6 i8) (hout.mono fun j hj => hj.1) (hout.mono fun j hj => hj.2) (.of_forall fun j => ?_))
      have e : (readMosaicPiece (x.primary.finite j z.1) (x.primary.scale j) (mosaicRequests c.key.requests) z.2 i (.chunk n κ T U)).request = .chunk n κ T U := P562.readMosaicPiece_request ..
      simp [P1856.part, MosaicPiece.part, e]
  · obtain ⟨H, hblue⟩ := central_run S'
    obtain ⟨j, hj, hcj⟩ := (hv.and hc).exists
    obtain ⟨-, -, -, i1, i2, i3, i4, i5, i6, i7, -⟩ := hj
    have i8 : mosaicTime z.2 T < mosaicTime z.2 U := P1867.lt_of_floor (Nat.cast_nonneg (palmBlue (x.primary.finite j z.1))) i7
    refine ⟨i5, i8, i6, [], by simp [MosaicRequest.isJump], .inl rfl, ⟨[], .of_forall fun _ => rfl, .inl ⟨rfl, rfl⟩⟩, fun D V T₀ s t => ?_⟩
    unfold P1996.limitOf
    simp only [hcell]
    exact part_set S S' T₀ i5 i8.le (H.part (start := fun j => ⌊(palmBlue (x.primary.finite j z.1) : ℝ) * mosaicTime z.2 T⌋₊) (stop := fun j => ⌊(palmBlue (x.primary.finite j z.1) : ℝ) * mosaicTime z.2 U⌋₊)
      i5 i8 (P1867.fair_cut hf hi rfl hcj i1 i2 i3 i4 i5 i6 i8) (hblue.mono fun j hj => by rw [hj]) (hblue.mono fun j hj => by rw [hj]) (.of_forall fun j => rfl))

end CriticalFK.P2031
