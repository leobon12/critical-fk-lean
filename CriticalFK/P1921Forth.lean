import CriticalFK.P1921Equal

/-! P1921: key, hidden data and nuisance data determine everything which the chart sees. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1921
open I01 P1302 P1598 S03 P873 P872 P865

variable {c : FiniteChartCode} {x y : PalmSample} {P : ℝ} {m : MosaicMarks}

/-- The step of a child which exists. -/
theorem born_at (G : St c P m x) {b : S12.Address} (hb : b ∈ callers c) (h1 : b ≠ []) (h2 : b ≠ [0]) :
    ∃ (l : ℕ) (e : PeelEvent (ST1.representative x.2.1.1.1)), childStep x b = some l ∧ (mosaicTrace x b.dropLast)[l]? = some e ∧
      l < stopStep c x P m b.dropLast ∧ b.dropLast ∈ callers c := by
  obtain ⟨d, hd⟩ := G.caller hb
  obtain ⟨u, hu⟩ := P1596.child_of h1 h2
  obtain ⟨d', l, e, h3, h4, h5, h6⟩ := P1596.child_exists (n := b.dropLast) (s := u) (by rw [← hu]; exact hd)
  rw [← hu] at h4
  exact ⟨l, e, h4, h5, P1597.entered_lt (P1596.mem_entered.2 ⟨b, hb, ⟨h1, h2, rfl⟩, h4⟩), P1596.drop_mem hb h1 h2⟩

theorem entered_congr (h : ∀ b ∈ callers c, b ≠ [] → b ≠ [0] → childStep x b = childStep y b) (a : S12.Address) :
    entered c x a = entered c y a := by
  unfold entered
  refine List.filterMap_congr fun b hb => ?_
  split_ifs with h'
  · exact h b hb h'.1 h'.2.1
  · rfl

/-- The same steps, the same births. -/
theorem born_congr (Gx : St c P m x) (Gy : St c P m y) (hZ : palmBlue x = palmBlue y)
    (hs : ∀ a ∈ callers c, stopStep c x P m a = stopStep c y P m a)
    (hstep : ∀ a ∈ callers c, ∀ t < stopStep c x P m a, ∀ e e', (mosaicTrace x a)[t]? = some e → (mosaicTrace y a)[t]? = some e' →
      e.step = e'.step) : ∀ b ∈ callers c, b ≠ [] → b ≠ [0] → childStep x b = childStep y b := by
  intro b hb h1 h2
  obtain ⟨l, e, h3, h4, h5, h6⟩ := born_at Gx hb h1 h2
  rw [h3]
  refine (pick h1 h2 hZ h3 h4 ?_ fun f u _ t ht e₁ e₂ he₁ he₂ => ?_).symm
  · exact lt_of_lt_of_le (hs _ h6 ▸ h5) (Gy.stop_le h6)
  · rw [hstep _ h6 t (lt_of_le_of_lt ht h5) e₁ e₂ he₁ he₂]

/-- A code is put together from its parts. -/
theorem code_parts {k : ℕ} {w : FiniteSample k} {u : FanCaller (ST1.representative w.1.1)} {L E p q} : codeOf w u L E p q =
    ⟨u.disk.filling.1, if p = true ∧ u.fresh = true then some u.sourceIndex else none,
      if q = true then (targetIndex w u).map fun j =>
        (u.originalRim.length, j, ((u.targetAt w j).map u.originalRim.idxOf).getD 0) else none,
      (codeOf w u L E false false).steps, (codeOf w u L E false false).rest, E⟩ := rfl

theorem steps_congr (Gx : St c P m x) (Gy : St c P m y) {a : S12.Address} (ha : a ∈ callers c)
    (hs : stopStep c x P m a = stopStep c y P m a) (h : ∀ t < stopStep c x P m a, stepAt c x a t = stepAt c y a t) {d d'}
    (hd : mosaicCaller x a = some d) (hd' : mosaicCaller y a = some d') {p q p' q'} :
    (codeOf x.2.1 d (stopStep c x P m a) (entered c x a) p q).steps = (codeOf y.2.1 d' (stopStep c y P m a) (entered c y a) p' q').steps := by
  refine List.ext_getElem? fun t => ?_
  rw [code_steps hd, code_steps hd', ← hs]
  split_ifs with ht
  · obtain ⟨e, he⟩ := Gx.step_get ha ht
    obtain ⟨e', he'⟩ := Gy.step_get ha (hs ▸ ht)
    have h1 := h t ht
    rw [stepAt_eq he, stepAt_eq he'] at h1
    rw [he, he', Option.map_some, Option.map_some, h1]
  · rfl

namespace Near
variable (N : Near c P m x y) (hn : P1751.npart c P m x = P1751.npart c P m y)
include N hn

theorem items (i : Fin c.key.schema.sweeps) : sweepItems c x P m i = sweepItems c y P m i := by
  by_cases h : c.sweepRetained i.val
  · exact (share_sweep N.key i).1 h
  · have h1 := congrFun (congrArg Prod.fst hn) i
    simp only [P1751.npart, h, ite_false, actual_items, List.map_map, Function.comp_def, List.map_id'] at h1
    exact h1

theorem runs_all (j : Fin c.key.schema.chunks) : actualChunkRuns x P c.key.requests m j = actualChunkRuns y P c.key.requests m j := by
  by_cases h : c.chunkRetained j
  · exact (share_discrepancy N.key N.left.real N.right.real j).2.2 h
  · have h1 := congrFun (congrArg (fun q : P1751.NPart c => q.2.1) hn) j
    simpa only [P1751.npart, h, ite_false] using h1

theorem disk_all {q : ℕ} {a t} (hq : (rq c)[q]? = some (MosaicRequest.terminal a t)) : termDisk c x P m q = termDisk c y P m q := by
  by_cases h : termKept c q
  · exact share_term N.key h
  · have hf : P1751.FreeTerminal c q := ⟨by unfold retainedTerminal; rw [hq], h⟩
    have h1 := congrFun (congrArg (fun q : P1751.NPart c => q.2.2) hn) ⟨q, (List.getElem?_eq_some_iff.1 hq).1⟩
    simp only [P1751.npart, hf, ite_true, (N.left.rest_terminal hq).2.2, (N.right.rest_terminal hq).2.2, Option.some.injEq] at h1
    exact h1

theorem jump_full {a : S12.Address} {t : ℕ} (h : AtJump c x P m a t) {e e'} (he : (mosaicTrace x a)[t]? = some e)
    (he' : (mosaicTrace y a)[t]? = some e') : e.step = e'.step := by
  rcases N.jump h he he' with ⟨s, j, q1, q2⟩ | ⟨s, r, r', q1, q2, -, -⟩
  · rw [q1, q2]
  · obtain ⟨i, r₀, hi, hj, rfl, rfl⟩ := h
    have hc : r₀.isChunk = true := by
      by_contra hc
      obtain ⟨a, ε, rfl⟩ : ∃ a ε, r₀ = .bridge a ε := by
        cases r₀ <;> simp_all [MosaicRequest.isJump, MosaicRequest.isChunk]
      obtain ⟨f, s, j, h3, h4, -, h5⟩ := bridge_kind (N.left.adm.valid i _ hi)
      change (mosaicTrace x a)[(pc c x P m i (.bridge a ε)).first]? = _ at h5
      change (mosaicTrace x a)[(pc c x P m i (.bridge a ε)).first]? = _ at he
      rw [he] at h5; cases h5
      rw [q1] at h4; cases h4
    obtain ⟨j, hj1, hj2⟩ := chunk_of_piece (x := x) (P := P) (m := m) hi hc
    have hmem : j ∈ ringAt c x P m r₀.address (pc c x P m i r₀).first :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hj2]; exact hj, by rw [hj2], by rw [hj1]⟩
    obtain ⟨f, s, runs, h3, h4, T⟩ := N.left.face_tiles hmem
    obtain ⟨f', s', runs', h3', h4', T'⟩ := N.right.face_tiles (N.ring_eq _ _ ▸ hmem)
    rw [he] at h3; cases h3
    rw [he'] at h3'; cases h3'
    rw [← N.ring_eq] at T'
    have h5 := T.word_eq T' N.left.real N.right.real (fun j _ => N.outer j) fun j _ => N.runs_all hn j
    rw [q1] at h4; rw [q2] at h4'
    cases h4; cases h4'
    rw [q1, q2, h5]

theorem at_full {a : S12.Address} (ha : a ∈ callers c) {t : ℕ} (ht : t < stopStep c x P m a) : stepAt c x a t = stepAt c y a t := by
  rcases N.left.covered ha ht with ⟨i, hi⟩ | h
  · have h1 := N.left.sweep_item hi
    have h2 := N.right.sweep_item (N.in_sweep hi)
    rw [← (N.sweep i).1, ← N.items hn i, h1] at h2
    exact Option.some.inj h2
  · obtain ⟨e, e', h1, h2, -⟩ := N.get ha ht
    rw [stepAt_eq h1, stepAt_eq h2, codeItem, codeItem, ite_eq_left h, ite_eq_left ((N.entered_same ha).1 h),
      N.jump_full hn ((N.left.entered_iff ha).1 h) h1 h2]

theorem full_eq : H22.full c P m x = H22.full c P m y := by
  have T := N.twin
  refine Prod.ext ?_ (List.map_congr_left fun b hb => N.pools b hb)
  have hR : centralRuns x = centralRuns y := N.left.central_tiles.word_eq N.right.central_tiles N.left.real N.right.real
    (fun j _ => N.outer j) fun j _ => N.runs_all hn j
  refine Prod.ext hR (List.map_congr_left fun a ha => ?_)
  have hE : ∀ a, entered c x a = entered c y a := entered_congr (born_congr N.left N.right N.blue (fun _ h => N.stop h)
    fun a ha t ht e e' he he' => by
      have := congrArg Prod.fst (N.at_full hn ha ht)
      rwa [stepAt_eq he, stepAt_eq he'] at this)
  obtain ⟨d, hd⟩ := N.left.caller ha
  obtain ⟨d', hd'⟩ := N.right.caller ha
  rw [hd, hd', Option.map_some, Option.map_some]
  congr 1
  have hf : d.fresh = d'.fresh := by
    rw [Bool.eq_iff_iff, fresh_iff N.left ha hd, fresh_iff N.right ha hd']
    exact ⟨T.self ha, T.symm.self ha⟩
  have hsize : d.disk.filling.1 = d'.disk.filling.1 := by
    have := N.size ha
    rwa [perim_zero hd, perim_zero hd'] at this
  have hsrc : (if (decide ((a,0) ∈ c.key.marks)) = true ∧ d.fresh = true then some d.sourceIndex else none) =
      if (decide ((a,0) ∈ c.key.marks)) = true ∧ d'.fresh = true then some d'.sourceIndex else none := by
    by_cases hm : (a,0) ∈ c.key.marks
    · have h3 := share_mark N.key hm
      simp only [birthMarkValue, hd, hd', Nat.cast_inj] at h3
      rw [hf, h3]
    · simp [hm]
  have htgt : (if (decide (readsTarget c a)) = true then (targetIndex x.2.1 d).map fun j =>
      (d.originalRim.length, j, ((d.targetAt x.2.1 j).map d.originalRim.idxOf).getD 0) else none) =
      if (decide (readsTarget c a)) = true then (targetIndex y.2.1 d').map fun j =>
      (d'.originalRim.length, j, ((d'.targetAt y.2.1 j).map d'.originalRim.idxOf).getD 0) else none := by
    by_cases hr : readsTarget c a
    · simp only [hr, decide_true, ite_true]; exact T.target ha hr hd hd'
    · simp [hr]
  have hst := steps_congr N.left N.right ha (N.stop ha) (fun t ht => N.at_full hn ha ht) hd hd' (p := false) (q := false) (p' := false)
    (q' := false)
  have hre : (codeOf x.2.1 d (stopStep c x P m a) (entered c x a) false false).rest =
      (codeOf y.2.1 d' (stopStep c y P m a) (entered c y a) false false).rest := by
    obtain ⟨q, t, hq⟩ := N.left.term ha
    have h1 := (N.left.rest_terminal hq).2.1
    have h2 := (N.right.rest_terminal hq).2.1
    rw [N.disk_all hn hq, ← h2] at h1
    simpa only [restOf, hd, hd', Option.map_some, Option.getD_some] using h1
  rw [code_parts, hsize, hsrc, htgt, hst, hre, hE a]
  exact code_parts.symm

end Near
end CriticalFK.P1921
