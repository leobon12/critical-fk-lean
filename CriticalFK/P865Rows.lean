import CriticalFK.P865Affine
import CriticalFK.P550Support

/-! P865: in a schedule in normal form all size rows are affine on EVERY realization of the code. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P865
open I01 S03 P873 P872

variable {x : PalmSample} {P : ℝ} {m : MosaicMarks}

/-- All jumps of one chain together. -/
theorem jump_total {h : ℕ} (A : Adm x P (mosaicRequests h) m) {a : S12.Address} {S J}
    (hS : Served (mosaicRequests h) a S J) :
    (J.map (jumpAt x P m (mosaicRequests h) a)).sum =
      - (∑ j ∈ bridgesOf (mosaicRequests h) J, cutAt x P m h j) +
        ∑ i ∈ rings (mosaicRequests h) a, outerAt x P m (mosaicRequests h) i - 2 * J.length := by
  set q := mosaicRequests h
  obtain ⟨i0, t0, hi0, hch⟩ := hS
  obtain ⟨finj, -, hnd, -⟩ := first_inj A.toFine hch
  obtain ⟨-, h2, h3, -, hJ, -⟩ := chain_ledger A.toFine hch
  obtain ⟨c, hc, -⟩ := A.darts hi0
  -- every designated step
  have data : ∀ j ∈ J, ∃ r, ∃ e : PeelEvent (ST1.representative x.2.1.1.1), q[j]? = some r ∧ r.address = a ∧
      r.isJump = true ∧ (mosaicTrace x a)[firstAt x P m q j]? = some e ∧
      (readMosaicPiece x P q m j r).events = [e] := by
    intro j hj
    obtain ⟨r, hr, hju, ha⟩ := hJ j hj
    obtain ⟨-, e, h1, h2⟩ := jump_step hr hju (A.valid j r hr)
    exact ⟨r, e, hr, ha, hju, ha ▸ h2, h1⟩
  let R := J.toFinset.filter fun j => j ∈ rings q a
  have hB : bridgesOf q J = J.toFinset.filter fun j => ¬ j ∈ rings q a := by
    ext j
    simp only [bridgesOf, List.mem_toFinset, List.mem_filter, Finset.mem_filter]
    refine and_congr_right fun hj => ?_
    obtain ⟨r, e, hr, ha, hju, he, -⟩ := data j hj
    simp only [hr, Option.map_some, Option.getD_some, mem_rings, Option.some.injEq]
    rcases jump_kind A hr hju ha he with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
    · simp [h1, h2]
    · simp [h1, h2, ha]
  have hsum : (J.map (jumpAt x P m q a)).sum = ∑ j ∈ J.toFinset, jumpAt x P m q a j :=
    (List.sum_toFinset _ hnd).symm
  have hbr : ∑ j ∈ bridgesOf q J, jumpAt x P m q a j = ∑ j ∈ bridgesOf q J, (- cutAt x P m h j - 2) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨hj, hb⟩ := List.mem_filter.mp (List.mem_toFinset.mp hj)
    obtain ⟨r, e, hr, ha, hju, he, hev⟩ := data j hj
    simp only [hr, Option.map_some, Option.getD_some] at hb
    rcases jump_kind A hr hju ha he with ⟨⟨s, k, hs⟩, -⟩ | ⟨-, h1, -⟩
    · rw [jumpAt_eq hc he, cutAt_eq hr hev hs, hs]
    · rw [h1] at hb; cases hb
  have hrg : ∑ j ∈ R, jumpAt x P m q a j = ∑ j ∈ R, ((∑ i ∈ (rings q a).filter
      (fun i => firstAt x P m q i = firstAt x P m q j), outerAt x P m q i) - 2) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨hj, hb⟩ := Finset.mem_filter.mp hj
    obtain ⟨r, e, hr, ha, hju, he, -⟩ := data j (List.mem_toFinset.mp hj)
    obtain ⟨r', hr', hrr, -⟩ := mem_rings.mp hb
    obtain rfl := Option.some.inj (hr.symm.trans hr')
    rcases jump_kind A hr hju ha he with ⟨-, -, h1⟩ | ⟨⟨s, runs, hs⟩, -⟩
    · rw [hrr] at h1; cases h1
    · rw [jumpAt_eq hc he, (ring_lengths A hb he hs).1, hs]
  have hpart : ∑ j ∈ R, ∑ i ∈ (rings q a).filter (fun i => firstAt x P m q i = firstAt x P m q j),
      outerAt x P m q i = ∑ i ∈ rings q a, outerAt x P m q i := by
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr (Finset.ext fun i => ?_) fun _ _ => rfl
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      refine ⟨fun ⟨_, _, h, _⟩ => h, fun hi => ?_⟩
      obtain ⟨r, hr, hrr, ha⟩ := mem_rings.mp hi
      obtain ⟨-, e, z, side, runs, -, he, -, -, hlast, hs, -⟩ := ring_read hrr (A.valid i r hr)
      subst ha
      have hne : i ≠ i0 := by
        rintro rfl; rw [Option.some.inj (hr.symm.trans hi0)] at hrr; cases hrr
      obtain ⟨-, k2, -⟩ := compete A.toFine hr hrr hi0 rfl hne.symm
      have k3 := k2 ⟨t0, rfl⟩
      change _ ≤ requestStep x P q m r.address t0 at k3
      rw [hlast] at k3
      obtain ⟨j, hj, hjl⟩ : ∃ j ∈ J, firstAt x P m q j = (readMosaicPiece x P q m i r).first := by
        rcases h2 (readMosaicPiece x P q m i r).first (by omega) with ⟨j, hj, u, v, hq, h4, h5⟩ | h
        · exfalso
          have hji : j ≠ i := by
            rintro rfl; rw [Option.some.inj (hr.symm.trans hq)] at hrr; cases hrr
          rcases (compete A.toFine hr hrr hq rfl hji).1 ⟨u, v, rfl⟩ with k | k <;> omega
        · exact h
      obtain ⟨r', e', hr', ha', hju', he', -⟩ := data j hj
      rw [hjl] at he'
      obtain rfl := Option.some.inj (he.symm.trans he')
      refine ⟨j, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hj, mem_rings.mpr ⟨r', hr', ?_, ha'⟩⟩, hi, ?_⟩
      · rcases jump_kind A hr' hju' ha' (hjl ▸ he) with ⟨⟨_, _, h⟩, -⟩ | ⟨-, -, h⟩
        · rw [hs] at h; cases h
        · exact h
      · rw [firstAt_eq hr, hjl]
    · intro j hj j' hj' hne
      refine Finset.disjoint_left.mpr fun i hi hi' => hne (finj ?_ ?_ ?_)
      · exact List.mem_toFinset.mp (Finset.mem_filter.mp hj).1
      · exact List.mem_toFinset.mp (Finset.mem_filter.mp hj').1
      · exact (Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hi').2
  have hcard : R.card + (bridgesOf q J).card = J.length := by
    rw [hB, Finset.card_filter_add_card_filter_not, List.toFinset_card_of_nodup hnd]
  rw [hsum, ← Finset.sum_filter_add_sum_filter_not _ (fun j => j ∈ rings q a), ← hB, hbr]
  change ∑ j ∈ R, _ + _ = _
  rw [hrg, Finset.sum_sub_distrib, hpart, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← hcard]
  simp only [Finset.sum_const, nsmul_eq_mul]
  push_cast; ring

/-- One terminal for one caller. -/
theorem terminal_unique {q : MosaicRequests} (A : Adm x P q m) {a : S12.Address} {i i' : ℕ} {t t' : MosaicTime}
    (h : q[i]? = some (MosaicRequest.terminal a t)) (h' : q[i']? = some (MosaicRequest.terminal a t')) : i = i' := by
  have key : ∀ {i i' : ℕ} {t t' : MosaicTime}, q[i]? = some (MosaicRequest.terminal a t) →
      q[i']? = some (MosaicRequest.terminal a t') → requestStep x P q m a t ≤ requestStep x P q m a t' → i = i' := by
    intro i i' t t' h h' hle
    by_contra hne
    obtain ⟨c, hc, -⟩ := A.darts h
    obtain ⟨z, hz, -⟩ := A.alive i a t h
    obtain ⟨z', hz', hp⟩ := A.alive i' a t' h'
    have hd := Set.disjoint_left.mp (A.apart i _ i' _ h h' hne).1
    refine @hd (z'.disk.dart (P656.slotDart z'.disk hp 0)) ?_ ?_
    · unfold MosaicPiece.ownedDarts; rw [request_eq]; simp only [hz]
      exact (state_anti hc hle hz hz').2 ⟨_, rfl⟩
    · unfold MosaicPiece.ownedDarts; rw [request_eq]; simp only [hz']
      exact ⟨_, rfl⟩
  rcases le_total (requestStep x P q m a t) (requestStep x P q m a t') with hl | hl
  · exact key h h' hl
  · exact (key h' h hl).symm

variable {c : FiniteChartCode}

theorem terminal_row (hC : Chains c) (hB : Births c) {i : ℕ} {a : S12.Address} {t : MosaicTime}
    (hi : (reqs c)[i]? = some (MosaicRequest.terminal a t)) : ∃ e, RowCompiles c (.terminal i) e := by
  obtain ⟨S, J, hS⟩ := hC a (occurs_terminal hi .refl)
  by_cases hex : ∃ x P m, c.Realized x P m
  swap
  · exact ⟨.unit 0, fun x P m h => (hex ⟨x, P, m, h⟩).elim⟩
  obtain ⟨x0, P0, m0, h0⟩ := hex
  have hJ : ∀ j ∈ bridgesOf (reqs c) J, ∃ n ε, (reqs c)[j]? = some (.bridge n ε) := by
    intro j hj
    have hb := (List.mem_filter.mp (List.mem_toFinset.mp hj)).2
    cases hr : (reqs c)[j]? with
    | none => simp [hr] at hb
    | some r => cases r <;> simp_all [isBridge]
  have hSw : ∀ j ∈ S.toFinset, ∃ r, (reqs c)[j]? = some r ∧ r.isSweep = true := by
    have key : ∀ {t S J}, Chained (reqs c) a t S J → ∀ j ∈ S, ∃ r, (reqs c)[j]? = some r ∧ r.isSweep = true := by
      intro t S J h
      induction h with
      | nil => simp
      | sweep _ h ih =>
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact ⟨_, h, rfl⟩
        · exact ih j hj
      | jump _ _ _ _ ih => exact ih
    obtain ⟨_, _, _, h⟩ := hS
    exact fun j hj => key h j (List.mem_toFinset.mp hj)
  -- the sweeps of a chain may be summed with multiplicity
  have hsw : Aff c fun x P m => (S.map (sweepAt x P m (reqs c))).sum := by
    have : ∀ T : List ℕ, (∀ j ∈ T, j ∈ S.toFinset) → Aff c fun x P m => (T.map (sweepAt x P m (reqs c))).sum := by
      intro T
      induction T with
      | nil => exact fun _ => by simpa using Aff.const 0
      | cons j T ih =>
        intro h
        obtain ⟨r, hr, hr'⟩ := hSw j (h j List.mem_cons_self)
        simp only [List.map_cons, List.sum_cons]
        exact (aff_sweep hr hr').add (ih fun k hk => h k (List.mem_cons_of_mem _ hk))
    exact this S fun j hj => List.mem_toFinset.mpr hj
  have hbr : Aff c fun x P m => ∑ j ∈ bridgesOf (reqs c) J, cutAt x P m c.key.requests j :=
    Aff.sum _ fun j hj => aff_bridge (hJ j hj).choose_spec.choose_spec
  have hrg : Aff c fun x P m => ∑ j ∈ rings (reqs c) a, outerAt x P m (reqs c) j :=
    Aff.sum _ fun j hj => by
      obtain ⟨r, h1, h2, -⟩ := mem_rings.mp hj
      exact aff_outer h1 (chunk_of_ring h2)
  obtain ⟨e, he⟩ := ((aff_birth hB hi).add hsw).add ((hbr.neg.add hrg).add (Aff.const (-(2 * (J.length : ℤ)))))
  refine ⟨e, fun x P m hR => ?_⟩
  have A : Adm x P (reqs c) m := adm_of hR.1
  rw [← he x P m hR]
  obtain ⟨i', t', hi', hch⟩ := id hS
  -- the terminal of the chain is the given one
  have htt : i' = i := terminal_unique A hi' hi
  subst htt
  obtain rfl : t' = t := by
    have := Option.some.inj (hi'.symm.trans hi); injection this
  obtain ⟨d, D, hd, hD, hsize⟩ := terminal_size A.toFine hi hch
  have h3 : slotRowValue c.key x P m (.terminal i') = some (D.1 : ℤ) := by
    simp only [slotRowValue, pieces_get, pieceAt, show (mosaicRequests c.key.requests)[i']? = _ from hi,
      Option.map_some, Option.bind_some]
    rw [show (readMosaicPiece x P (mosaicRequests c.key.requests) m i' (MosaicRequest.terminal a t')).terminalDisk =
      some D from hD]
    rfl
  rw [h3, hsize, jump_total A hS]
  simp only [hd, Option.map_some, Option.getD_some]
  congr 1

/-- **All size rows compile.** -/
theorem size_rows (hC : Chains c) (hN : Names c) (hL : Links c) : P550.SizeRows c := by
  have hB := births_of hC hN hL
  intro b i
  by_cases hex : ∃ x P m, c.Realized x P m
  swap
  · split
    · trivial
    · trivial
    · exact ⟨.unit 0, fun x P m h => (hex ⟨x, P, m, h⟩).elim⟩
  obtain ⟨x0, P0, m0, h0⟩ := hex
  -- a row is a transport row or a row of one piece
  have hrow : (∃ s t rev k, c.rows[b][i] = .transport s t rev k ∨ c.rows[b][i] = .threshold s t rev k) ∨
      ∃ j, c.rows[b][i] ∈ pieceRows c.key.requests j := by
    have h1 : c.rows[b] ∈ c.rows := List.getElem_mem _
    have h2 : c.rows[b][i] ∈ c.rows[b] := List.getElem_mem _
    generalize c.rows[b][i] = r at h2 ⊢
    generalize c.rows[b] = l at h1 h2
    have h3 := congrArg FiniteChartCode.rows h0.2
    rw [← h3] at h1
    obtain ⟨g, -, rfl⟩ := List.mem_map.mp h1
    rcases List.mem_append.mp (List.mem_dedup.mp h2) with h | h
    · obtain ⟨j, -, hj⟩ := List.mem_flatMap.mp h
      exact .inr ⟨j, hj⟩
    · left
      obtain ⟨s, -, h⟩ := List.mem_flatMap.mp h
      obtain ⟨t, -, h⟩ := List.mem_flatMap.mp h
      obtain ⟨k, -, h⟩ := List.mem_flatMap.mp h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      exact ⟨s, t, _, k, h⟩
  rcases hrow with ⟨s, t, rev, k, h | h⟩ | ⟨j, h⟩
  · rw [h]; trivial
  · rw [h]; trivial
  unfold pieceRows at h
  cases hr : (mosaicRequests c.key.requests)[j]? with
  | none => rw [hr] at h; cases h
  | some r =>
    rw [hr] at h
    simp only [List.mem_append] at h
    rcases h with (h | h) | h
    · split_ifs at h with hc
      · rw [List.mem_singleton.mp h]
        obtain ⟨e, he⟩ := aff_outer (c := c) hr hc
        refine ⟨e, fun x P m hR => ?_⟩
        rw [← he x P m hR]
        simp [slotRowValue, outer_value hr hc, outerAt, pieceAt, hr]
      · cases h
    · split_ifs at h with hc
      · obtain ⟨⟨e, he⟩, e', he'⟩ := aff_sides (c := c) hr hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h
        · rw [h]
          refine ⟨e, fun x P m hR => ?_⟩
          rw [← he x P m hR]
          simp [slotRowValue, sweep_value hr hc]
        · rw [h]
          refine ⟨e', fun x P m hR => ?_⟩
          rw [← he' x P m hR]
          simp [slotRowValue, sweep_value hr hc]
      · cases h
    · split_ifs at h with hc
      · rw [List.mem_singleton.mp h]
        unfold retainedTerminal at hc
        rw [hr] at hc
        cases r with
        | terminal a t => exact terminal_row hC hB hr
        | _ => cases hc
      · cases h

end CriticalFK.P865
