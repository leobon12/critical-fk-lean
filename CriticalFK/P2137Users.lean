import CriticalFK.P2137
import CriticalFK.P1996Plan
import CriticalFK.P2068Defs

/-! P2137, for the three statements which wait for it.
* `slice_set`: a slice between any two positions, with the empty case; `chunk_arcs`, `central_arcs`: the clauses `arc` and `none` of `P2068.ShowsArcs`, from finite data (no tree names), for ALL seeds.
* `part_ae`: the parts `limitOf P1856.part` of all ring pieces of a chart, for `P1996.Gap4` and `P1996.Gap5`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2137
open I01 P1153 P1374 P1823
open K13 (Data Visit)
open P1481 (FaceLike)
open P1867 (Seen RingRun panelAt cutAt partShape)
open P2067 (Toured ringPath turned)

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω} {D : Data} {V : S12.Address → Visit}

theorem limit_empty {A : Parts x.primary ω} (h : ∀ᶠ j in atTop, A j = ∅) : spatialUpperLimit (fun j => gaugePlacement .marks x ω j '' A j) = ∅ := by
  refine subset_empty_iff.1 ((P1848.of_upper (U := ∅) fun ε _ => ?_).trans closure_empty.subset)
  filter_upwards [h] with j hj
  rw [hj, image_empty]
  exact fun y hy => hy.elim

/-- **A slice between the positions T and T'**, for all T ≥ 0 and all T'. -/
theorem slice_set (S : P1860.Fit x ω) (S' : Seen x.primary ω) (T₀ : Toured (surfaceInput x ω) D V) {b : S12.Address} {ρ : ℝ} {R : ∀ j, RingPanel (ST1.representative (x.primary.finite j ω).2.1.1.1)}
    (H : RingRun x.primary ω b (turned (surfaceInput x ω) b) ρ R) {T T' : ℝ} (h0 : 0 ≤ T) {A : Parts x.primary ω}
    (hA : ∀ᶠ j in atTop, A j = (R j).slice ⌊((R j).outer : ℝ) * T⌋₊ ⌊((R j).outer : ℝ) * T'⌋₊) :
    spatialUpperLimit (fun j => gaugePlacement .marks x ω j '' A j) = if T < min T' 1 then ringPath (surfaceInput x ω) D V b '' Icc T (min T' 1) else ∅ := by
  split_ifs with h
  · obtain ⟨h1, h2⟩ := lt_min_iff.1 h
    exact run_set S S' T₀ H (floor_end H.outer_top h0) (floor_end H.outer_top (h0.trans h1.le)) h0 h2 h1 hA
  · refine limit_empty ?_
    filter_upwards [hA, H.base] with j hj hb
    rw [hj]
    refine P1867.slice_none fun i a1 a2 => ?_
    rcases min_le_iff.1 (not_lt.1 h) with h | h
    · exact absurd (a1.trans_lt a2) (not_lt.2 (Nat.floor_le_floor (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))))
    · refine absurd (hb i) (not_lt.2 (le_trans (Nat.le_floor ?_) a1))
      exact le_mul_of_one_le_right (Nat.cast_nonneg _) h

/-- The child which finite data pick: the caller at A exists from some size on, and the jump with the rank ρ exists for infinitely many sizes. -/
theorem finite_pick (S : P1860.Fit x ω) {A : S12.Address} {κ : ℚ} (hκ : 0 < κ) {rank : ℕ} (h1 : ∀ᶠ j in atTop, ∃ c, mosaicCaller (x.primary.finite j ω) A = some c)
    (h2 : ∃ᶠ j in atTop, ((mosaicJumpIndices (x.primary.finite j ω) A (x.primary.scale j) κ true)[rank]?).isSome) :
    ∃ b n v I τ, P873.Follows x.primary ω A b ∧ (x.primary.limit ω).tree b = .inr v ∧ At x.primary ω b v I τ ∧ G (path v) τ ≠ 0 ∧
      ∀ᶠ j in atTop, (jumpIndices (x.primary.finite j ω) b (x.primary.scale j) κ true)[rank]? = some (I j) ∧ ∃ e c, (requestTrace (x.primary.finite j ω) b)[I j]? = some e ∧
        finiteCaller (x.primary.finite j ω) b = some c ∧ finiteCaller (x.primary.finite j ω) (P873.child b n) = some (detachedCaller (x.primary.finite j ω).2.1 c e) := by
  have g := S.sam.fine.base
  obtain ⟨b, v, hv, hf⟩ := P1374.follow g A h1
  obtain ⟨I, τ, hτ, h0, hI, hs⟩ := P1374.jump_selected g hv hκ (f := true) (r := rank) ((h2.and_eventually hf).mono fun j ⟨q1, q2⟩ => by rwa [P1374.jumps_same q2] at q1)
  obtain ⟨I', n, hI', hn⟩ := P1374.jump_kid g hv hτ h0
  refine ⟨b, n, v, I, τ, hf, hv, hI, h0, ?_⟩
  filter_upwards [hs, hn, hI.same g hv hI'] with j q1 q2 q3
  exact ⟨q1, q3 ▸ q2⟩

/-- **`P2068.ShowsArcs`, clauses `arc` and `none`, for a face or a chunk**: one child d for all seeds w with the ranks l. The last clause gives `child`: from some size on the disk behind the jump is the finite caller at d. -/
theorem chunk_arcs (S : P1860.Fit x ω) (S' : Seen x.primary ω) {h i : ℕ} {l : List ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) {A : S12.Address} {κ : ℚ} (hr : FaceLike r A κ) (hκ : 0 < κ)
    (h1 : ∀ᶠ j in atTop, ∃ c, mosaicCaller (x.primary.finite j ω) A = some c)
    (h2 : ∃ᶠ j in atTop, ((mosaicJumpIndices (x.primary.finite j ω) A (x.primary.scale j) κ true)[l[i]?.getD 0]?).isSome) :
    ∃ b n, P873.Follows x.primary ω A b ∧ Own (x.primary.limit ω).tree (P598.kid b n) ∧
      (∀ D V, Toured (surfaceInput x ω) D V → ∀ w : Seeds, 0 ≤ (P1481.ends (w,l) r).1 → P1995.pieceAt x h (ω,(w,l)) i =
        if (P1481.ends (w,l) r).1 < min (P1481.ends (w,l) r).2 1 then ringPath (surfaceInput x ω) D V (P598.kid b n) '' Icc (P1481.ends (w,l) r).1 (min (P1481.ends (w,l) r).2 1) else ∅) ∧
      ∀ᶠ j in atTop, ∃ I e c, (mosaicJumpIndices (x.primary.finite j ω) A (x.primary.scale j) κ true)[l[i]?.getD 0]? = some I ∧ (mosaicTrace (x.primary.finite j ω) A)[I]? = some e ∧
        mosaicCaller (x.primary.finite j ω) A = some c ∧ finiteCaller (x.primary.finite j ω) (P598.kid b n) = some (detachedCaller (x.primary.finite j ω).2.1 c e) := by
  obtain ⟨b, n, v, I, τ, hf, hv, hI, h0, hk⟩ := finite_pick S hκ h1 h2
  have run := fun w : Seeds => step_run (h := h) (i := i) (u := (w,l)) S S' hr hf hv hI h0 hk
  refine ⟨b, n, hf, (run fun _ => 0).1.sign, fun D V T w hw => ?_, ?_⟩
  · rw [piece_cell hi]
    exact slice_set S S' T (run w).1 hw (run w).2
  · filter_upwards [hf, hk] with j q1 ⟨q2, e, c, q3, q4, q5⟩
    exact ⟨I j, e, c, by rw [P1374.jumps_same q1]; exact q2, by rw [P1374.trace_same q1]; exact q3, q1.trans q4, by rw [show P598.kid b n = P873.child b n from P1860.kid_child b n]; exact q5⟩

/-- The central ring at one sample. -/
theorem central_run (S' : Seen x.primary ω) : RingRun x.primary ω [] (turned (surfaceInput x ω) []) ((x.primary.limit ω).perimeter []) (fun j => centralPanel (x.primary.finite j ω)) ∧
    ∀ᶠ j in atTop, (centralPanel (x.primary.finite j ω)).outer = palmBlue (x.primary.finite j ω) := by
  refine ⟨S'.central_run, ?_⟩
  filter_upwards [S'.typ.conv.caller []] with j ⟨c, hc, _⟩
  unfold finiteCaller at hc
  obtain ⟨pair, h1, -⟩ := Option.bind_eq_some_iff.mp hc
  exact P1867.outer_blue h1

/-- **`P2068.ShowsArcs`, clauses `arc` and `none`, for the central ring** (b = []). -/
theorem central_arcs (S : P1860.Fit x ω) (S' : Seen x.primary ω) (T : Toured (surfaceInput x ω) D V) {h i : ℕ} {t t' : MosaicTime} (hi : (mosaicRequests h)[i]? = some (.central t t')) (u : MosaicMarks)
    (h0 : 0 ≤ mosaicTime u t) : P1995.pieceAt x h (ω,u) i =
      if mosaicTime u t < min (mosaicTime u t') 1 then ringPath (surfaceInput x ω) D V [] '' Icc (mosaicTime u t) (min (mosaicTime u t') 1) else ∅ := by
  rw [piece_cell hi]
  exact slice_set S S' T (central_run S').1 h0 ((central_run S').2.mono fun j hj => by rw [hj]; rfl)

/-- The path of P2068 is the one of P2067. -/
theorem same_path (v : SurfaceInput) (b : S12.Address) : P2068.ringPath D (V b).caller (V b).touch (P2068.leftOf v b) = ringPath v D V b := rfl

/-- The two positions of a ring request (a face is the whole ring). -/
def spotOf (u : MosaicMarks) : MosaicRequest → ℝ × ℝ
  | .chunk _ _ t t' | .central t t' => (mosaicTime u t,mosaicTime u t')
  | _ => (0,1)

/-- **All parts of all ring pieces of a chart**: for almost every point there is, for every ring piece, one address d (the child, or [] for the central ring), so that for every exploration the part between the fractions s and t is the
arc of the ring of d between the corresponding positions. A whole ring has the positions 0 and 1. -/
theorem part_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {κ : SurfaceKind} (hx : IsSurface κ x) (c : FiniteChartCode) :
    ∀ᵐ z ∂allChartMeasure x.primary c, ∀ (b : Fin c.blocks) (k : ℕ) (r : MosaicRequest), pieceRequest c b k = some r → isRing r = true →
      0 ≤ (spotOf z.2 r).1 ∧ (spotOf z.2 r).1 < (spotOf z.2 r).2 ∧ (spotOf z.2 r).2 ≤ 1 ∧ ∃ d, (d = [] ↔ r.isJump = false) ∧ Own (x.primary.limit z.1).tree d ∧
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
    · refine ⟨le_rfl, one_pos, le_rfl, P598.kid a m, by simp [hd, MosaicRequest.isJump], H.sign, fun D V T₀ s t => ?_⟩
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
      refine ⟨i5, i8, i6, P598.kid a m, by simp [hd, MosaicRequest.isJump], H.sign, fun D V T₀ s t => ?_⟩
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
    refine ⟨i5, i8, i6, [], by simp [MosaicRequest.isJump], .inl rfl, fun D V T₀ s t => ?_⟩
    unfold P1996.limitOf
    simp only [hcell]
    exact part_set S S' T₀ i5 i8.le (H.part (start := fun j => ⌊(palmBlue (x.primary.finite j z.1) : ℝ) * mosaicTime z.2 T⌋₊) (stop := fun j => ⌊(palmBlue (x.primary.finite j z.1) : ℝ) * mosaicTime z.2 U⌋₊)
      i5 i8 (P1867.fair_cut hf hi rfl hcj i1 i2 i3 i4 i5 i6 i8) (hblue.mono fun j hj => by rw [hj]) (hblue.mono fun j hj => by rw [hj]) (.of_forall fun j => rfl))

end CriticalFK.P2137
#print axioms CriticalFK.P2137.chunk_arcs
#print axioms CriticalFK.P2137.central_arcs
#print axioms CriticalFK.P2137.part_ae
