import CriticalFK.P2103Times
import CriticalFK.P2110Names
import CriticalFK.P2110Env

/-! P2103: `P2068.Gap1`, clocks are read from the pieces (`ClockRead`), one good sample, ALL lists of requests and ALL marks. By `spot_read` the births of the spot are those whose steps are in the piece for infinitely many sizes.
Births are dense, so an end with a limit time T stands at the end of the spot (`start_time`, `stop_time`, `rest_time`). Nothing is asked of the other end of a sweep: it may be a designated jump which is missing or has a cutoff ≤ 0. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2103
open I01 P1587 P2111 P1153 P1374 P2078 P2080
open P598 (core rest kid BornAt nodeAt lifeOf)
open P2036 (nd)
open P1847 (Kid)
open P1996 (Spot IsSpan IsRest span)
open P2068 (ClockRead)

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω}

/-! ### Pieces -/

/-- The cell of the piece number i at the size j. -/
abbrev cellOf (x : RawSurfaceData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (i : ℕ) : P1823.Parts x.primary ω := fun j =>
  (((finiteMosaicPieces (x.primary.finite j ω) (x.primary.scale j) h m)[i]?).map (·.cell)).getD ∅

theorem cellOf_eq {h : ℕ} {m : MosaicMarks} {i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r) (j : ℕ) :
    cellOf x ω h m i j = (readMosaicPiece (x.primary.finite j ω) (x.primary.scale j) (mosaicRequests h) m i r).cell := by
  unfold cellOf; rw [P1159.piece_at hr]; rfl

theorem piece_raw (h : ℕ) (m : MosaicMarks) (i : ℕ) : P1995.pieceAt x h (ω, m) i = Φ x ω '' lim x ω (cellOf x ω h m i) :=
  P591.gaugePlacement_image ..

/-- A sweep, valid or not, is a cut of its caller. -/
theorem sweep_cut {h : ℕ} {m : MosaicMarks} {i : ℕ} {n a : S12.Address} {t u : MosaicTime} (hr : (mosaicRequests h)[i]? = some (.sweep n t u)) (hf : P873.Follows x.primary ω n a) :
    Cut x ω a (cellOf x ω h m i) fun j k => requestStep (x.primary.finite j ω) (x.primary.scale j) (mosaicRequests h) m n t ≤ k ∧
      k < requestStep (x.primary.finite j ω) (x.primary.scale j) (mosaicRequests h) m n u where
  sub := hf.mono fun j hs c hc => by
    rw [cellOf_eq hr]; exact (sweep_sub hs).trans (window_sub hs hc)
  inn := hf.mono fun j hs k e hk he => by
    rw [cellOf_eq hr]; exact sweep_child hs hk.1 hk.2 he
  out := hf.mono fun j hs k e hk he d L hd hsub y hy => by
    rw [cellOf_eq hr] at hy; exact window_clear hs hk he hd hsub y (sweep_sub hs hy)

/-- A terminal, valid or not, is a cut of its caller. -/
theorem terminal_cut {h : ℕ} {m : MosaicMarks} {i : ℕ} {n a : S12.Address} {t : MosaicTime} (hr : (mosaicRequests h)[i]? = some (.terminal n t)) (hf : P873.Follows x.primary ω n a) :
    Cut x ω a (cellOf x ω h m i) fun j k => requestStep (x.primary.finite j ω) (x.primary.scale j) (mosaicRequests h) m n t ≤ k where
  sub := hf.mono fun j hs c hc => by
    rw [cellOf_eq hr, terminal_mem hs]
    cases hy : requestState (x.primary.finite j ω) a (requestStep (x.primary.finite j ω) (x.primary.scale j) (mosaicRequests h) m n t) with
    | none => exact empty_subset _
    | some y => exact state_sub hs hy hc
  inn := hf.mono fun j hs k e hk he => by
    rw [cellOf_eq hr, terminal_mem hs]
    obtain ⟨c, hc⟩ := trace_caller hs he
    obtain ⟨z, hz, -⟩ := P1484.child_sub hs (Nat.zero_le k) (y := P873.birth _ c) (by simp [requestState, ← hs, hc, P873.birth]) he
    obtain ⟨y, hy⟩ := state_earlier hk hz
    obtain ⟨z', -, h1, h2⟩ := P1484.child_sub hs hk hy he
    rw [hy]; exact h1.trans h2
  out := hf.mono fun j hs k e hk he d L hd hsub y hy => by
    rw [cellOf_eq hr, terminal_mem hs] at hy
    cases hz : requestState (x.primary.finite j ω) a (requestStep (x.primary.finite j ω) (x.primary.scale j) (mosaicRequests h) m n t) with
    | none => rw [hz] at hy; exact hy.elim
    | some z => rw [hz] at hy; exact state_clear hs (not_le.1 hk) hz he hd hsub y hy

/-- If the limit of a sweep or a terminal has a point, its name leads to a caller. -/
theorem named (O : Ok x ω) {h : ℕ} {m : MosaicMarks} {i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r) (hk : (∃ n t u, r = .sweep n t u) ∨ ∃ n t, r = .terminal n t)
    (hne : (lim x ω (cellOf x ω h m i)).Nonempty) : ∃ a, P873.Follows x.primary ω r.address a := by
  obtain ⟨a, ha, -⟩ := P2110.names_often O.fit r.address ((P2110.often_nonempty hne).mono fun j hj => by
    cases hc : mosaicCaller (x.primary.finite j ω) r.address with
    | some c => exact ⟨c, rfl⟩
    | none =>
      exfalso
      obtain ⟨-, y, hy, -⟩ := hj
      rw [cellOf_eq hr] at hy
      rcases hk with ⟨n, t, u, rfl⟩ | ⟨n, t, rfl⟩
      · obtain ⟨i', hy⟩ := mem_iUnion.1 (show y ∈ ⋃ i' : Fin _, _ from hy)
        have h1 : i'.1 < (((mosaicTrace (x.primary.finite j ω) n).drop _).take _).length := i'.2
        simp [mosaicTrace, show mosaicCaller (x.primary.finite j ω) n = none from hc] at h1
      · change y ∈ ((mosaicState (x.primary.finite j ω) n _).map (·.disk.cell)).getD ∅ at hy
        simp [mosaicState, show mosaicCaller (x.primary.finite j ω) n = none from hc] at hy)
  exact ⟨a, ha⟩

theorem kids_nonempty (O : Ok x ω) {a : S12.Address} {Q : ℝ≥0 → Prop} (h : (born x ω a Q).Nonempty) : (closure (kidsRaw x ω a Q)).Nonempty := by
  obtain ⟨i, k, τ, h1, h2⟩ := h
  obtain ⟨y, hy⟩ := core_nonempty O.fit (kid a i)
  exact ⟨y, subset_closure (mem_iUnion₂.2 ⟨i, ⟨k, τ, h1, h2⟩, hy⟩)⟩

/-- **One good sample.** -/
theorem clock_of (O : Ok x ω) : ClockRead x ω where
  sweep h m i n t t' l hr ht ht' hl hp lo hi k := by
    obtain ⟨a', s, s'⟩ := l
    obtain ⟨p, h1, h2, h3⟩ := hl
    obtain rfl := node_nd O h1
    dsimp only at h2 h3 hp ⊢
    have hT := born_nontrivial O a' (Q := fun τ => s < τ ∧ τ < s') h2 h3 fun _ h h' => ⟨h, h'⟩
    change _ = kids (surfaceInput x ω) a' (fun τ => s < τ ∧ τ < s') at hp
    rw [piece_raw, kids_chart] at hp
    have hL := (Φ x ω).injective.image_injective hp
    obtain ⟨a, ha⟩ := named O hr (.inl ⟨_, _, _, rfl⟩) (hL ▸ kids_nonempty O hT.nonempty)
    obtain ⟨u, hu, hu'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h3
    obtain ⟨i₀, k₀, τ₀, b1, b2, -⟩ := birth O a' (ENNReal.coe_lt_coe.1 hu) hu'
    obtain ⟨rfl, R⟩ := spot_read O (sweep_cut hr ha) hT hL (.inl ⟨i₀, k₀, τ₀, b1, fun h => (h.2.trans b2).false⟩)
    refine ⟨?_, ?_⟩
    · rintro rfl
      obtain ⟨T, e, hT⟩ := mark_time O (q := mosaicRequests h) (n := n) ht
      rw [← e, start_time O R h2 h3 hT]
    · rintro rfl
      obtain ⟨T, e, hT⟩ := mark_time O (q := mosaicRequests h) (n := n) ht'
      rw [← e, stop_time O R h2 h3 hT]
  terminal h m i n t l hr ht hl hp lo hi k := by
    obtain ⟨a', s, s'⟩ := l
    obtain ⟨p, h1, h3⟩ := hl
    obtain rfl := node_nd O h1
    dsimp only at h3 hp ⊢
    obtain ⟨u, hu, hu'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h3
    have hT := born_nontrivial O a' (Q := fun τ => s < τ) (ENNReal.coe_lt_coe.1 hu) hu' fun _ h _ => h
    change _ = kids (surfaceInput x ω) a' (fun τ => s < τ) at hp
    rw [piece_raw, kids_chart] at hp
    have hL := (Φ x ω).injective.image_injective hp
    obtain ⟨a, ha⟩ := named O hr (.inr ⟨_, _, rfl⟩) (hL ▸ kids_nonempty O hT.nonempty)
    obtain ⟨rfl, R⟩ := spot_read O (terminal_cut hr ha) hT hL (.inr fun j k k' h h' => h'.trans h)
    rintro rfl
    obtain ⟨T, e, hT⟩ := mark_time O (q := mosaicRequests h) (n := n) ht
    rw [← e, rest_time O R h3 hT]

/-- **`P2068.Gap1`.** -/
theorem Gap1_of (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) (hC : CriticalFK.S02.T1_1) (h9 : CriticalFK.S08.P5_9) : CriticalFK.P2068.Gap1 := by
  intro κ Ω _ x hx
  filter_upwards [ok_ae hT hF hC h9 hx] with ω O using clock_of O

end CriticalFK.P2103
#print axioms CriticalFK.P2103.Gap1_of
