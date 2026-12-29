import CriticalFK.P1686Count
import CriticalFK.P865Affine

/-! P1686: `P1630.Gap5`. A ring slice which is retained from some size on has more and more outer and inner slots, while
the number of slots with a role is bounded by the code; so both sides have a free slot, and `straddle` applies. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical
namespace CriticalFK.P1686
open I01 S03 P872 P873 P865 P1343
open P880 (chunkSlots)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

/-- The outer slots of a slice, counted. -/
theorem outer_length {n : ℕ+} {M : ST1.Decorated n} {r : RingPanel M} {rev k l f g} (H : P1646.Ring r rev k l f g) {lo hi : ℕ}
    (h1 : lo ≤ hi) (h2 : hi ≤ k) : (P1343.slots r lo hi true).length = hi - lo := by
  unfold P1343.slots
  rw [H.outer h1 h2]
  split_ifs <;> simp

/-- The outer side of a ring of a caller. -/
theorem ring_outer (g : P1374.Base p ω) {q : MosaicRequests} {m : MosaicMarks} {i : ℕ} {r : MosaicRequest} (hr : isRing r = true)
    (hv : ∀ᶠ j in atTop, (readMosaicPiece (p.finite j ω) (p.scale j) q m i r).Valid (p.scale j) q m) (K : ℕ) :
    ∀ᶠ j in atTop, K < (chunkSlots (readMosaicPiece (p.finite j ω) (p.scale j) q m i r) true).length := by
  obtain ⟨a, v, -, hf⟩ := P1374.follow g r.address (hv.mono fun j h => by
    obtain ⟨c, -, -, -, -, -, hc, -⟩ := ring_data hr h
    exact ⟨c, hc⟩)
  obtain ⟨hκ, hd⟩ : 0 < cut r ∧ 0 < (P1481.ends m r).2 - max (P1481.ends m r).1 0 := by
    obtain ⟨j, hj⟩ := hv.exists
    obtain ⟨c, l, z, e, side, runs, -, -, -, -, -, -, -, h1, h2, h3, -, h4, -⟩ := ring_data hr hj
    rw [h1, h2] at h3
    exact ⟨h4, gap_pos (Nat.cast_nonneg _) h3⟩
  have hκ' : (0:ℝ) < cut r := by exact_mod_cast hκ
  generalize hD : (P1481.ends m r).2 - max (P1481.ends m r).1 0 = d at hd
  filter_upwards [hv, hf, g.ring a (cut r / 2) (by positivity),
    lin_large g.scale (show 0 < (cut r:ℝ) / 2 * d by positivity) K, g.scale.eventually_gt_atTop 0] with j h1 h2 h3 h5 h6
  obtain ⟨c, l, z, e, side, runs, hc, hz, he, hs, -, -, hP, ho, hu, hlt, hle, -, hbig⟩ := ring_data hr h1
  have hmem : e ∈ requestTrace (p.finite j ω) a := P1374.trace_same h2 ▸ List.mem_of_getElem? he
  have b1 := abs_lt.1 (h3 e hmem side runs hs)
  obtain ⟨z', hz', hpe, -⟩ := step_data hc he
  cases hz.symm.trans hz'
  obtain ⟨-, f, f', H⟩ := face_tidy hpe hs
  rw [chunkSlots_eq, hP, outer_length H hlt.le hle]
  have h8 := floor_gap (Nat.cast_nonneg runs.length) (P1481.ends m r).1 (P1481.ends m r).2
  rw [hD, ← ho, ← hu, ← Nat.cast_sub hlt.le] at h8
  have h9 : (cut r:ℝ) / 2 * p.scale j ≤ runs.length := by
    rw [Nat.cast_max] at hbig
    rcases lt_max_iff.1 hbig with h | h
    · nlinarith
    · linarith [b1.1]
  have h10 : (cut r:ℝ) / 2 * p.scale j * d ≤ runs.length * d := mul_le_mul_of_nonneg_right h9 hd.le
  have h12 : (K:ℝ) < _ := lt_of_lt_of_le (by linarith) h8
  exact_mod_cast h12

/-- Both sides of the central ring. (`P1343.central_grows` asks for the cut at all sizes; here only from some size on.) -/
theorem central_both (g : P1374.Base p ω) (hS : SliceBalance p ω) {q : MosaicRequests} {m : MosaicMarks} {i : ℕ} {t u : MosaicTime}
    (hv : ∀ᶠ j in atTop, (readMosaicPiece (p.finite j ω) (p.scale j) q m i (.central t u)).Valid (p.scale j) q m) (K : ℕ) (o : Bool) :
    ∀ᶠ j in atTop, K < (chunkSlots (readMosaicPiece (p.finite j ω) (p.scale j) q m i (.central t u)) o).length := by
  have hd : 0 < mosaicTime m u - max (mosaicTime m t) 0 := by
    obtain ⟨j, hj⟩ := hv.exists
    obtain ⟨-, h1, h2, h3, -⟩ := central_data hj
    rw [h1, h2] at h3
    exact gap_pos (Nat.cast_nonneg _) h3
  generalize hD : mosaicTime m u - max (mosaicTime m t) 0 = d at hd
  have hL := g.len
  generalize hLL : (p.limit ω).perimeter [] = L at hL
  have hb := g.blue
  rw [hLL] at hb
  filter_upwards [hv, (hS (L * d / 8) (by positivity)).1, hb.eventually (lt_mem_nhds (show L / 2 < L by linarith)),
    lin_large g.scale (show 0 < L * d / 4 by positivity) K, g.scale.eventually_gt_atTop 0] with j h1 h2 h3 h4 h5
  obtain ⟨pair, hpair⟩ := cut_exists h1 rfl
  obtain ⟨hP, ho, hu, hlt, hle⟩ := central_data h1
  have hk : 0 < palmBlue (p.finite j ω) := by omega
  obtain ⟨-, ⟨f, f', H⟩, -⟩ := central_tidy hpair
  have h7 := inner_length H hle hk (lo := (readMosaicPiece (p.finite j ω) (p.scale j) q m i (.central t u)).outerStart)
  have h7o := outer_length H hlt.le hle
  rw [chunkSlots_eq, hP]
  have h8 := floor_gap (Nat.cast_nonneg (palmBlue (p.finite j ω))) (mosaicTime m t) (mosaicTime m u)
  rw [hD, ← ho, ← hu] at h8
  generalize (readMosaicPiece (p.finite j ω) (p.scale j) q m i (.central t u)).outerStart = lo at *
  generalize (readMosaicPiece (p.finite j ω) (p.scale j) q m i (.central t u)).outerStop = hi at *
  have h9 : L / 2 * p.scale j ≤ palmBlue (p.finite j ω) := ((lt_div_iff₀ h5).1 h3).le
  have h10 := mul_le_mul_of_nonneg_right h9 hd.le
  have h13 : 0 < L * d * p.scale j := by positivity
  cases o with
  | true =>
    rw [h7o]
    rw [← Nat.cast_sub hlt.le] at h8
    have h12 : (K:ℝ) < ((hi - lo : ℕ) : ℝ) := by linarith
    exact_mod_cast h12
  | false =>
    have a1 := abs_lt.1 (h2 0 hi (Nat.zero_le _) hle)
    have a2 := abs_lt.1 (h2 0 lo (Nat.zero_le _) (hlt.le.trans hle))
    rw [P1681.inner_central hpair hle] at a1
    rw [P1681.inner_central hpair (hlt.le.trans hle)] at a2
    push_cast at a1 a2
    have h11 : (P965.innerBefore (centralPanel (p.finite j ω)) hi : ℝ) ≤
        ((P1343.slots (centralPanel (p.finite j ω)) lo hi false).length : ℝ) + P965.innerBefore (centralPanel (p.finite j ω)) lo := by
      exact_mod_cast Nat.sub_le_iff_le_add.1 h7
    have h12 : (K:ℝ) < ((P1343.slots (centralPanel (p.finite j ω)) lo hi false).length : ℝ) := by linarith [a1.1, a2.2]
    exact_mod_cast h12

theorem slice_grows (g : P1374.Base p ω) (hS : SliceBalance p ω) {q : MosaicRequests} {m : MosaicMarks} {i : ℕ} {r : MosaicRequest}
    (hr : r.isChunk = true)
    (hv : ∀ᶠ j in atTop, (readMosaicPiece (p.finite j ω) (p.scale j) q m i r).Valid (p.scale j) q m) (K : ℕ) (o : Bool) :
    ∀ᶠ j in atTop, K < (chunkSlots (readMosaicPiece (p.finite j ω) (p.scale j) q m i r) o).length := by
  rcases isChunk_cases hr with h | ⟨t, u, rfl⟩
  · cases o with
    | true => exact ring_outer g h hv K
    | false => exact ring_grows g hS h hv K
  · exact central_both g hS hv K o

/-- One retained sample. -/
theorem sample_straddles (g : P1374.Base p ω) (hS : SliceBalance p ω) {m : MosaicMarks} {c : FiniteChartCode}
    (hR : ∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m) :
    ∀ᶠ j in atTop, P1630.Straddles c (p.finite j ω) (p.scale j) m 0 := by
  have large : ∀ᶠ j in atTop, ∀ i ∈ Finset.range (mosaicRequests c.key.requests).length, ∀ r,
      (mosaicRequests c.key.requests)[i]? = some r → r.isChunk = true → ∀ o : Bool, few c <
        (chunkSlots (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests c.key.requests) m i r) o).length := by
    refine (Finset.eventually_all _).2 fun i _ => ?_
    cases hi : (mosaicRequests c.key.requests)[i]? with
    | none => exact Eventually.of_forall fun j r h => by cases h
    | some r =>
      by_cases hr : r.isChunk = true
      · have := eventually_all.2 fun o => slice_grows g hS hr (hR.mono fun j hj => (fine_of hj.1).valid i r hi) (few c) o
        filter_upwards [this] with j hj r' h _
        cases h; exact hj
      · exact Eventually.of_forall fun j r' h h' => by cases h; exact absurd h' hr
  filter_upwards [hR, large] with n hx hL i hi
  have A := fine_of hx.1
  obtain ⟨j, hj⟩ : ∃ j, c.key.schema.first[i] = .outer j := by
    cases h : c.key.schema.first[i] with
    | outer j => exact ⟨j, rfl⟩
    | _ => rw [h] at hi; simp [P553.coordinateFamily] at hi
  obtain ⟨w, hw⟩ : ∃ w, pieceWithChunk (finiteMosaicPieces (p.finite n ω) (p.scale n) c.key.requests m) j = some w := by
    have h1 : c.key.schema.first[i] ∈ c.key.schema.first := List.getElem_mem i.isLt
    rw [hj] at h1
    rcases List.mem_append.1 h1 with h | h
    · obtain ⟨⟨r, i0⟩, h2, h3⟩ := List.mem_flatMap.1 (List.mem_filter.1 h).1
      have h2 := List.mem_zipIdx_iff_getElem?.1 h2
      have h4 : r.isChunk = true ∧ j = chunkRank (mosaicRequests c.key.requests) i0 := by
        cases r <;> simp_all [requestCoordinates, MosaicRequest.isChunk]
      rw [h4.2]
      exact ⟨_, outer_value h2 h4.1⟩
    · simp at h
  obtain ⟨i0, r, hi0, hr, hwr⟩ := chunk_piece hw
  have hlong := hL i0 (Finset.mem_range.2 (List.getElem?_eq_some_iff.1 hi0).1) r hi0 hr
  have T := chunk_tidy hr (A.valid i0 r hi0)
  rw [← hwr] at hlong T
  obtain ⟨a, ha, hna⟩ := exists_free hx (l := chunkSlots w true) (slots_nodup T _ _ _) (hlong true)
  obtain ⟨b, hb, hnb⟩ := exists_free hx (l := chunkSlots w false) (slots_nodup T _ _ _) (hlong false)
  exact straddle hx hj hw ha hb hna hnb

/-- **`P1630.Gap5`.** -/
theorem Gap5_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P1630.Gap5 := by
  intro Ω _ p hp B b _ c bound
  have := hp.prob
  have hsf : SFinite mosaicMarkLaw := by
    have := P551.seeds_probability
    unfold mosaicMarkLaw; infer_instance
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hp.base h1 h3),
    Measure.quasiMeasurePreserving_fst.ae hp.mesh] with z g hM hs
  exact sample_straddles g hM.2.2.2.2 (hs.2.1.mono fun j hj => hj.2)

end CriticalFK.P1686
#print axioms CriticalFK.P1686.Gap5_of
