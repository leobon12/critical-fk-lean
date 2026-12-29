import CriticalFK.P1921Rings
import CriticalFK.P1921Index

/-! P1921: what two whole charts with the same key and the same hidden data share. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1921
open I01 P1302 P1598 S03 P873 P872 P865

variable {c : FiniteChartCode} {x y : PalmSample} {P : ℝ} {m : MosaicMarks}

/-- Two whole charts with the same key and the same hidden data. -/
structure Near (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x y : PalmSample) : Prop where
  left : St c P m x
  right : St c P m y
  key : rawChartKey c x P m = rawChartKey c y P m
  hid : H22.hidden c P m x = H22.hidden c P m y

/-- Steps of the same kind and the same size. -/
def Same (a b : F14.Step) : Prop := (∃ s j, a = .bridge s j ∧ b = .bridge s j) ∨
  ∃ s r r', a = .face s r ∧ b = .face s r' ∧ r.length = r'.length ∧ r.sum = r'.sum

theorem Same.move {a b : F14.Step} (h : Same a b) : S08.forgetStep a = S08.forgetStep b := by
  rcases h with ⟨s, j, rfl, rfl⟩ | ⟨s, r, r', rfl, rfl, h, -⟩
  · rfl
  · simp only [S08.forgetStep, F14.Step.side, F14.Step.increment, h]

theorem Same.child {a b : F14.Step} (h : Same a b) : a.child = b.child := by
  rcases h with ⟨s, j, rfl, rfl⟩ | ⟨s, r, r', rfl, rfl, -, h⟩
  · rfl
  · exact h

theorem event_at {a : S12.Address} {t : ℕ} {e} (h : (mosaicTrace x a)[t]? = some e) : ∃ z, IsPeelEvent x.2.1 z e := by
  obtain ⟨d, hd⟩ := P1118.caller_of_trace h
  obtain ⟨z, -, hv, -⟩ := step_data hd h
  exact ⟨z, hv⟩

/-- What counts for the number of a jump. -/
def vis (f : Bool) (u : ℝ) : F14.Step → Bool
  | .bridge _ j => !f ∧ u < j
  | .face _ runs => f ∧ u < max runs.length runs.sum

theorem indices_eq (x : PalmSample) (a : S12.Address) (Z : ℝ) (κ : ℚ) (f : Bool) : mosaicJumpIndices x a Z κ f =
    (List.range ((mosaicTrace x a).map fun e => vis f (κ * Z) e.step).length).filter
      fun i => (((mosaicTrace x a).map fun e => vis f (κ * Z) e.step)[i]?).getD false := by
  unfold mosaicJumpIndices
  rw [List.length_map]
  refine List.filter_congr fun i _ => ?_
  rw [List.getElem?_map]
  cases (mosaicTrace x a)[i]? with
  | none => simp
  | some e => cases h : e.step <;> simp [h, vis]

/-- The number of the step of a child, from what is visible before it. -/
theorem pick {b : S12.Address} (h1 : b ≠ []) (h2 : b ≠ [0]) (hZ : palmBlue x = palmBlue y) {l : ℕ} (h : childStep x b = some l) {e}
    (he : (mosaicTrace x b.dropLast)[l]? = some e) (hl : l < (mosaicTrace y b.dropLast).length)
    (hv : ∀ f u, vis f u e.step = true → ∀ t ≤ l, ∀ e₁ e₂, (mosaicTrace x b.dropLast)[t]? = some e₁ →
      (mosaicTrace y b.dropLast)[t]? = some e₂ → vis f u e₁.step = vis f u e₂.step) : childStep y b = some l := by
  obtain ⟨s, hs⟩ := P1596.child_of h1 h2
  rw [hs, P1596.child_step] at h ⊢
  obtain ⟨⟨f, κ, r⟩, h3, h4⟩ := Option.bind_eq_some_iff.1 h
  rw [h3, Option.bind_some]
  dsimp only at h4 ⊢
  split_ifs at h4 ⊢ with h5
  rw [indices_eq] at h4 ⊢
  rw [← hZ]
  have hlx : l < (mosaicTrace x b.dropLast).length := (List.getElem?_eq_some_iff.1 he).1
  have h6 : vis f (κ * palmBlue x) e.step = true := by
    have := (List.mem_filter.1 (List.mem_of_getElem? h4)).2
    simpa [List.getElem?_map, he] using this
  refine P1404.pick_prefix (fun o : Option Bool => o.getD false) (l := l) ?_ (by rw [List.length_map]; exact hlx) h4
  refine List.ext_getElem? fun t => ?_
  rw [List.getElem?_take, List.getElem?_take]
  split_ifs with ht
  · rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem (show t < (mosaicTrace x b.dropLast).length by omega),
      List.getElem?_eq_getElem (show t < (mosaicTrace y b.dropLast).length by omega)]
    simp only [Option.map_some, Option.some.injEq]
    exact (hv f _ h6 t (by omega) _ _ (List.getElem?_eq_getElem _) (List.getElem?_eq_getElem _)).symm
  · rfl

namespace Near
variable (N : Near c P m x y)
include N

theorem symm : Near c P m y x := ⟨N.right, N.left, N.key.symm, N.hid.symm⟩

theorem lay {i r} (hi : (rq c)[i]? = some r) : (pc c x P m i r).first = (pc c y P m i r).first ∧
    (r.isJump = true → ((pc c x P m i r).events.map fun e => e.step.side) = (pc c y P m i r).events.map fun e => e.step.side) := by
  have h := congrArg (fun h : P1751.Hidden => h.1[i]?) N.hid
  simp only [H22.hidden, H22.layout, List.getElem?_map] at h
  rw [show (P1751.piecesOf c P m x)[i]? = _ from pc_get hi, show (P1751.piecesOf c P m y)[i]? = _ from pc_get hi] at h
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
  refine ⟨h.2, fun hj => ?_⟩
  simpa only [pc_request, hj, ite_true] using h.1

theorem pools (b : S12.Address) (hb : b ∈ callers c) : H22.pool c x b = H22.pool c y b := by
  have h := congrArg Prod.snd N.hid
  exact List.map_inj_left.1 h b hb

theorem stop {a : S12.Address} (ha : a ∈ callers c) : stopStep c x P m a = stopStep c y P m a := by
  obtain ⟨j, t, hj⟩ := N.left.term ha
  rw [N.left.stop_terminal hj, N.right.stop_terminal hj]
  exact (N.lay hj).1

theorem sweep (i : Fin c.key.schema.sweeps) : (sw c x P m i).first = (sw c y P m i).first ∧ (sw c x P m i).last = (sw c y P m i).last := by
  have h1 : (sw c x P m i).first = (sw c y P m i).first := (N.lay (s_spec i).1).1
  have h2 := congrArg List.length (share_sweep N.key i).2
  rw [List.length_map, List.length_map, (N.left.sweep_data i).2.2.1, (N.right.sweep_data i).2.2.1] at h2
  have h3 := (N.left.sweep_data i).1
  have h4 := (N.right.sweep_data i).1
  exact ⟨h1, by omega⟩

theorem in_sweep {a : S12.Address} {t : ℕ} {i} (h : InSweep c x P m a t i) : InSweep c y P m a t i := by
  obtain ⟨h1, h2⟩ := N.sweep i
  exact ⟨h.1, h1 ▸ h.2.1, h2 ▸ h.2.2⟩

theorem ring_eq (a : S12.Address) (t : ℕ) : ringAt c x P m a t = ringAt c y P m a t := by
  refine Finset.filter_congr fun j _ => ?_
  rw [show (sl c x P m j).first = (sl c y P m j).first from (N.lay (c_spec j).1).1]

theorem runs (j : Fin c.key.schema.chunks) :
    (actualChunkRuns x P c.key.requests m j).length = (actualChunkRuns y P c.key.requests m j).length ∧
      (actualChunkRuns x P c.key.requests m j).sum = (actualChunkRuns y P c.key.requests m j).sum := by
  refine ⟨?_, share_sum N.key N.left.real N.right.real j⟩
  rw [chunk_count, chunk_count, sl_get, sl_get]
  exact (share_discrepancy N.key N.left.real N.right.real j).2.1

theorem blue : palmBlue x = palmBlue y := by
  rw [← central_length x, ← central_length y]
  exact (N.left.central_tiles.same N.right.central_tiles N.left.real N.right.real fun j _ => N.runs j).1

/-- The jumps are the same up to the cut of their rings. -/
theorem jump {a : S12.Address} {t : ℕ} (h : AtJump c x P m a t) {e e'} (he : (mosaicTrace x a)[t]? = some e)
    (he' : (mosaicTrace y a)[t]? = some e') : Same e.step e'.step := by
  obtain ⟨i, r, hi, hj, rfl, rfl⟩ := h
  obtain ⟨g1, g2⟩ := N.lay hi
  obtain ⟨e₁, h1, h2, -⟩ := N.left.jump_data hi hj
  obtain ⟨e₂, h1', h2', -⟩ := N.right.jump_data hi hj
  rw [he] at h2; cases h2
  rw [← g1, he'] at h2'; cases h2'
  have hs := g2 hj
  rw [h1, h1'] at hs
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hs
  by_cases hc : r.isChunk = true
  · obtain ⟨j, hj1, hj2⟩ := chunk_of_piece (x := x) (P := P) (m := m) hi hc
    have hmem : j ∈ ringAt c x P m r.address (pc c x P m i r).first :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hj2]; exact hj, by rw [hj2], by rw [hj1]⟩
    obtain ⟨f, s, runs, h3, h4, T⟩ := N.left.face_tiles hmem
    obtain ⟨f', s', runs', h3', h4', T'⟩ := N.right.face_tiles (N.ring_eq _ _ ▸ hmem)
    rw [he] at h3; cases h3
    rw [he'] at h3'; cases h3'
    rw [← N.ring_eq] at T'
    obtain ⟨h5, h6⟩ := T.same T' N.left.real N.right.real fun j _ => N.runs j
    rw [h4, h4'] at hs
    cases hs
    exact .inr ⟨s, runs, runs', h4, h4', h5, h6⟩
  · obtain ⟨a, ε, rfl⟩ : ∃ a ε, r = .bridge a ε := by
      cases r <;> simp_all [MosaicRequest.isJump, MosaicRequest.isChunk]
    obtain ⟨f, s, j, h3, h4, -⟩ := bridge_kind (N.left.adm.valid i _ hi)
    obtain ⟨f', s', j', h3', h4', -⟩ := bridge_kind (N.right.adm.valid i _ hi)
    change (pc c x P m i (.bridge a ε)).events = _ at h3
    change (pc c y P m i (.bridge a ε)).events = _ at h3'
    rw [h1] at h3; rw [h1'] at h3'
    cases h3; cases h3'
    have h5 := share_bridge N.key hi
    have val : ∀ {z : PalmSample} {e : PeelEvent (ST1.representative z.2.1.1.1)} {s j}, (pc c z P m i (.bridge a ε)).events = [e] →
        e.step = .bridge s j → mosaicFirstValue z P c.key.requests m (.bridge i) = j := by
      intro z e s j h1 h2
      simp only [mosaicFirstValue]
      rw [pc_get hi]
      simp [h1, h2]
    rw [val h1 h4, val h1' h4'] at h5
    rw [h4, h4'] at hs
    cases hs
    exact .inl ⟨s, j, h4, by rw [h4', show j' = j by exact_mod_cast h5.symm]⟩

theorem get {a : S12.Address} (ha : a ∈ callers c) {t : ℕ} (ht : t < stopStep c x P m a) :
    ∃ e e', (mosaicTrace x a)[t]? = some e ∧ (mosaicTrace y a)[t]? = some e' ∧ S08.forgetStep e.step = S08.forgetStep e'.step := by
  obtain ⟨e, he⟩ := N.left.step_get ha ht
  obtain ⟨e', he'⟩ := N.right.step_get ha (N.stop ha ▸ ht)
  refine ⟨e, e', he, he', ?_⟩
  rcases N.left.covered ha ht with ⟨i, hi⟩ | h
  · have h1 := N.left.sweep_item hi
    have h2 := N.right.sweep_item (N.in_sweep hi)
    rw [← (N.sweep i).1] at h2
    have h3 := congrArg (fun l : List S08.RawMove => l[t - (sw c x P m i).first]?) (share_sweep N.key i).2
    simp only [List.getElem?_map, h1, h2, Option.map_some, Option.some.injEq, stepAt_eq he, stepAt_eq he', codeItem] at h3
    exact h3
  · exact (N.jump ((N.left.entered_iff ha).1 h) he he').move

theorem moves_eq {a : S12.Address} (ha : a ∈ callers c) :
    moves x a (stopStep c x P m a) = moves y a (stopStep c y P m a) := by
  unfold moves
  refine List.ext_getElem? fun t => ?_
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_take, List.getElem?_take, ← N.stop ha]
  split_ifs with ht
  · obtain ⟨e, e', h1, h2, h3⟩ := N.get ha ht
    rw [h1, h2, Option.map_some, Option.map_some, h3]
  · rfl

theorem kid {b : S12.Address} (hb : b ∈ callers c) (h : Kid x b) : childStep x b = childStep y b := by
  obtain ⟨h1, h2, l, e, sd, j, h3, h4, h5⟩ := h
  have hp := P1596.drop_mem hb h1 h2
  have hl : l < stopStep c x P m b.dropLast := P1597.entered_lt (P1596.mem_entered.2 ⟨b, hb, ⟨h1, h2, rfl⟩, h3⟩)
  rw [h3]
  refine (pick h1 h2 N.blue h3 h4 ?_ fun f u hf t ht e₁ e₂ he₁ he₂ => ?_).symm
  · exact lt_of_lt_of_le (N.stop hp ▸ hl) (N.right.stop_le hp)
  · obtain rfl : f = false := by rw [h5] at hf; simpa [vis] using (by simpa [vis] using hf : f = false ∧ _).1
    obtain ⟨e₁', e₂', g1, g2, g3⟩ := N.get hp (lt_of_le_of_lt ht hl)
    rw [he₁] at g1; rw [he₂] at g2; cases g1; cases g2
    obtain ⟨z₁, hz₁⟩ := event_at he₁
    obtain ⟨z₂, hz₂⟩ := event_at he₂
    rcases forget_cases (fun _ _ => runs_pos hz₁) (fun _ _ => runs_pos hz₂) g3 with ⟨s, j, q1, q2⟩ | ⟨s, r, r', q1, q2, -⟩
    · rw [q1, q2]
    · rw [q1, q2]; simp [vis]

/-- **The two charts are twins.** -/
theorem twin : Twin c P m x y where
  left := N.left
  right := N.right
  stop := fun _ ha => N.stop ha
  moves := fun _ ha => N.moves_eq ha
  born := fun b hb h => h.elim (N.kid hb) fun h => (N.symm.kid hb h).symm
  pools := N.pools

theorem entered_same {a : S12.Address} (ha : a ∈ callers c) {t : ℕ} : t ∈ entered c x a ↔ t ∈ entered c y a := by
  rw [N.left.entered_iff ha, N.right.entered_iff ha]
  unfold AtJump
  refine exists_congr fun i => exists_congr fun r => and_congr_right fun hi => ?_
  rw [(N.lay hi).1]

end Near
end CriticalFK.P1921
