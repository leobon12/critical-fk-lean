import CriticalFK.P1921Desig

/-! P1921: everything which the chart sees determines the places of all pieces, the key and the nuisance data. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1921
open I01 P1302 P1598 S03 P873 P872 P865

variable {c : FiniteChartCode} {x y : PalmSample} {P : ℝ} {m : MosaicMarks}

/-- Two whole charts with the same data. -/
structure Full (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x y : PalmSample) : Prop where
  left : St c P m x
  right : St c P m y
  eq : H22.full c P m x = H22.full c P m y

namespace Full
variable (F : Full c P m x y)
include F

theorem symm : Full c P m y x := ⟨F.right, F.left, F.eq.symm⟩

theorem central : centralRuns x = centralRuns y := congrArg (fun o : H22.FullCode => o.1.1) F.eq
theorem blue : palmBlue x = palmBlue y := by rw [← central_length x, F.central, central_length]
theorem pools (b : S12.Address) (hb : b ∈ callers c) : H22.pool c x b = H22.pool c y b :=
  List.map_inj_left.1 (congrArg Prod.snd F.eq) b hb

theorem code {a : S12.Address} (ha : a ∈ callers c) {d d'} (hd : mosaicCaller x a = some d) (hd' : mosaicCaller y a = some d') :
    codeOf x.2.1 d (stopStep c x P m a) (entered c x a) (decide ((a,0) ∈ c.key.marks)) (decide (readsTarget c a)) =
    codeOf y.2.1 d' (stopStep c y P m a) (entered c y a) (decide ((a,0) ∈ c.key.marks)) (decide (readsTarget c a)) := by
  have h := List.map_inj_left.1 (congrArg (fun o : H22.FullCode => o.1.2) F.eq) a ha
  simpa only [hd, hd', Option.map_some, Option.some.injEq] using h

theorem stop {a : S12.Address} (ha : a ∈ callers c) : stopStep c x P m a = stopStep c y P m a := by
  obtain ⟨d, hd⟩ := F.left.caller ha
  obtain ⟨d', hd'⟩ := F.right.caller ha
  have h := congrArg (fun o => o.steps.length) (F.code ha hd hd')
  rwa [code_length hd, code_length hd', min_eq_left (F.left.stop_le ha), min_eq_left (F.right.stop_le ha)] at h

theorem at_eq {a : S12.Address} (ha : a ∈ callers c) {t : ℕ} (ht : t < stopStep c x P m a) : stepAt c x a t = stepAt c y a t := by
  obtain ⟨d, hd⟩ := F.left.caller ha
  obtain ⟨d', hd'⟩ := F.right.caller ha
  have h := congrArg (fun o => o.steps[t]?) (F.code ha hd hd')
  obtain ⟨e, he⟩ := F.left.step_get ha ht
  obtain ⟨e', he'⟩ := F.right.step_get ha (F.stop ha ▸ ht)
  simp only [code_steps hd, code_steps hd', ← F.stop ha, ht, ite_true, he, he', Option.map_some, Option.some.injEq] at h
  rw [stepAt_eq he, stepAt_eq he', h]

theorem step {a : S12.Address} (ha : a ∈ callers c) {t : ℕ} (ht : t < stopStep c x P m a) {e e'} (he : (mosaicTrace x a)[t]? = some e)
    (he' : (mosaicTrace y a)[t]? = some e') : e.step = e'.step := by
  have h := congrArg Prod.fst (F.at_eq ha ht)
  rwa [stepAt_eq he, stepAt_eq he'] at h

theorem rest {a : S12.Address} (ha : a ∈ callers c) : restOf c x P m a = restOf c y P m a := by
  obtain ⟨d, hd⟩ := F.left.caller ha
  obtain ⟨d', hd'⟩ := F.right.caller ha
  have h := congrArg (fun o => o.rest) (F.code ha hd hd')
  simp only [restOf, hd, hd', Option.map_some, Option.getD_some]
  exact h

theorem twin : Twin c P m x y where
  left := F.left
  right := F.right
  stop := fun _ ha => F.stop ha
  moves := fun a ha => by
    unfold moves
    refine List.ext_getElem? fun t => ?_
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_take, List.getElem?_take, ← F.stop ha]
    split_ifs with ht
    · obtain ⟨e, he⟩ := F.left.step_get ha ht
      obtain ⟨e', he'⟩ := F.right.step_get ha (F.stop ha ▸ ht)
      rw [he, he', Option.map_some, Option.map_some, F.step ha ht he he']
    · rfl
  born := fun b hb h => born_congr F.left F.right F.blue (fun _ h => F.stop h) (fun _ ha _ ht _ _ he he' => F.step ha ht he he') b hb
    (h.elim (·.1) (·.1)) (h.elim (·.2.1) (·.2.1))
  pools := F.pools

theorem desig_some {a : S12.Address} {i l : ℕ} (h : designatedStep x P (rq c) m a i = some l) : designatedStep y P (rq c) m a i = some l := by
  obtain ⟨r, ε, f, hi, hj, rfl, h1, h2⟩ := desig_piece F.left h
  obtain ⟨e, -, h3, h4, h5, ha⟩ := F.left.jump_data hi hj
  rw [h1] at h3 h4
  have hl : l < stopStep c x P m r.address := by omega
  rw [h2] at h ⊢
  rw [indices_eq] at h ⊢
  refine P1404.pick_prefix (fun o : Option Bool => o.getD false) (l := l) ?_ (by rw [List.length_map]; exact (List.getElem?_eq_some_iff.1 h3).1) h
  refine List.ext_getElem? fun t => ?_
  rw [List.getElem?_take, List.getElem?_take]
  split_ifs with ht
  · obtain ⟨e₁, he₁⟩ := F.left.step_get ha (show t < stopStep c x P m r.address by omega)
    obtain ⟨e₂, he₂⟩ := F.right.step_get ha (show t < stopStep c y P m r.address by rw [← F.stop ha]; omega)
    rw [List.getElem?_map, List.getElem?_map, he₁, he₂, Option.map_some, Option.map_some, F.step ha (by omega) he₁ he₂]
  · rfl

theorem desig (a : S12.Address) (i : ℕ) : designatedStep x P (rq c) m a i = designatedStep y P (rq c) m a i := by
  cases h : designatedStep x P (rq c) m a i with
  | some l => exact (F.desig_some h).symm
  | none =>
    cases h' : designatedStep y P (rq c) m a i with
    | none => rfl
    | some l => rw [F.symm.desig_some h'] at h; exact h.symm

theorem time (a : S12.Address) {t : MosaicTime} (ht : t ≠ .stop) : requestStep x P (rq c) m a t = requestStep y P (rq c) m a t := by
  cases t with
  | stop => exact absurd rfl ht
  | start => rfl
  | beforeJump i => simp only [requestStep, F.desig a i]
  | afterJump i => simp only [requestStep, F.desig a i]
  | mark lo hi k => rfl

theorem place {i : ℕ} {r : MosaicRequest} (hi : (rq c)[i]? = some r) : (pc c x P m i r).first = (pc c y P m i r).first ∧
    (r.isSweep = true → (pc c x P m i r).last = (pc c y P m i r).last) := by
  by_cases hj : r.isJump = true
  · refine ⟨?_, fun h => by cases r <;> simp [MosaicRequest.isJump, MosaicRequest.isSweep] at hj h⟩
    have h1 := piece_desig F.left hi hj
    rw [F.desig, piece_desig F.right hi hj] at h1
    exact (Option.some.inj h1).symm
  · have hv := (F.left.adm.valid i r hi).2.2.2
    rw [P562.readMosaicPiece_request] at hv
    cases r with
    | bridge | face | chunk => simp [MosaicRequest.isJump] at hj
    | fresh | central => exact ⟨rfl, fun h => by simp [MosaicRequest.isSweep] at h⟩
    | terminal a t => exact ⟨F.time a hv.1.2.1, fun h => by simp [MosaicRequest.isSweep] at h⟩
    | sweep a t u => exact ⟨F.time a hv.1.2.1, fun _ => F.time a hv.2.1.2.1⟩

theorem layout_eq : H22.layout c P m x = H22.layout c P m y := by
  unfold H22.layout
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_map, List.getElem?_map]
  cases hi : (rq c)[i]? with
  | none =>
    have : ∀ z : PalmSample, (P1751.piecesOf c P m z)[i]? = none := fun z => by
      unfold P1751.piecesOf; rw [P865.pieces_get, P865.pieceAt, hi]; rfl
    rw [this, this]; rfl
  | some r =>
    rw [show (P1751.piecesOf c P m x)[i]? = _ from pc_get hi, show (P1751.piecesOf c P m y)[i]? = _ from pc_get hi]
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, pc_request, (F.place hi).1, and_true]
    split_ifs with hj
    · obtain ⟨e, h1, h2, h3, h4, ha⟩ := F.left.jump_data hi hj
      obtain ⟨e', h1', h2', -⟩ := F.right.jump_data hi hj
      rw [← (F.place hi).1] at h2'
      rw [h1, h1', List.map_singleton, List.map_singleton, F.step ha (by omega) h2 h2']
    · rfl

theorem items (i : Fin c.key.schema.sweeps) : sweepItems c x P m i = sweepItems c y P m i := by
  obtain ⟨h1, h2⟩ := F.place (s_spec i).1
  change (sw c x P m i).first = (sw c y P m i).first at h1
  have h2 : (sw c x P m i).last = (sw c y P m i).last := h2 (s_spec i).2.1
  obtain ⟨g1, g2, g3, g4⟩ := F.left.sweep_data i
  obtain ⟨-, -, g3', -⟩ := F.right.sweep_data i
  refine List.ext_getElem? fun k => ?_
  by_cases hk : k < (sw c x P m i).last - (sw c x P m i).first
  · have e1 := F.left.sweep_item (a := (sR c i).address) (t := (sw c x P m i).first + k) (i := i) ⟨rfl, by omega, by omega⟩
    have e2 := F.right.sweep_item (a := (sR c i).address) (t := (sw c x P m i).first + k) (i := i) ⟨rfl, by omega, by omega⟩
    rw [Nat.add_sub_cancel_left] at e1
    rw [← h1, Nat.add_sub_cancel_left] at e2
    rw [e1, e2, F.at_eq g4 (by omega)]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

theorem sweeps (i : ℕ) : actualSweep x P c.key.requests m i = actualSweep y P c.key.requests m i := by
  by_cases h : i < c.key.schema.sweeps
  · rw [actual_items, actual_items, F.items ⟨i, h⟩]
  · rw [no_sweep x h, no_sweep y h]

theorem ring (j : Fin c.key.schema.chunks) : ringRuns (sl c x P m j) = ringRuns (sl c y P m j) := by
  rcases chunk_cases (c_spec j).2.1 with ⟨t, u, hr⟩ | hj
  · rw [ring_central ⟨t, u, by rw [sl_request, hr]⟩, ring_central ⟨t, u, by rw [sl_request, hr]⟩, F.central]
  · obtain ⟨e, s, runs, g1, g2, g3, g4, -⟩ := chunk_face F.left.real.1 (c_spec j).1 (c_spec j).2.1 hj
    obtain ⟨e', s', runs', g1', g2', g3', g4', -⟩ := chunk_face F.right.real.1 (c_spec j).1 (c_spec j).2.1 hj
    obtain ⟨-, -, -, h3, h4, ha⟩ := F.left.jump_data (c_spec j).1 hj
    rw [← (F.place (c_spec j).1).1] at g3'
    have h := F.step ha (by omega) g3 g3'
    rw [g2, g2'] at h
    cases h
    exact g4.trans g4'.symm

theorem cuts (j : Fin c.key.schema.chunks) : (sl c x P m j).outerStart = (sl c y P m j).outerStart ∧
    (sl c x P m j).outerStop = (sl c y P m j).outerStop := by
  have h1 := cut_place F.left j
  rw [F.ring, ← cut_place F.right j, Prod.mk.injEq] at h1
  exact h1

theorem runs (j : Fin c.key.schema.chunks) : actualChunkRuns x P c.key.requests m j = actualChunkRuns y P c.key.requests m j := by
  rw [(slice_runs F.left.real.1 j).1, (slice_runs F.right.real.1 j).1, F.ring, (F.cuts j).1, (F.cuts j).2]

theorem counts (j : Fin c.key.schema.chunks) : ((pieceWithChunk (finiteMosaicPieces x P c.key.requests m) j).map (·.outerCount)).getD 0 =
    ((pieceWithChunk (finiteMosaicPieces y P c.key.requests m) j).map (·.outerCount)).getD 0 := by
  rw [← chunk_count, ← chunk_count, F.runs]

theorem disk {q : ℕ} {a t} (hq : (rq c)[q]? = some (MosaicRequest.terminal a t)) : termDisk c x P m q = termDisk c y P m q := by
  obtain ⟨ha, h1, -⟩ := F.left.rest_terminal hq
  rw [← h1, F.rest ha, (F.right.rest_terminal hq).2.1]

theorem mark {b : BirthMark} (hb : b ∈ c.key.marks) : birthMarkValue x b = birthMarkValue y b := by
  obtain ⟨a, ha, hr, h1, h2⟩ := mark_source F.left.real hb
  obtain ⟨d, hd⟩ := F.left.caller ha
  obtain ⟨d', hd'⟩ := F.right.caller ha
  have hbirth := (F.twin.rel _ rfl ha hd hd').2
  obtain ⟨b, n⟩ := b
  dsimp only at h1 h2
  rcases h2 with rfl | ⟨j, h2, rfl⟩
  · obtain ⟨g1, D, e, g2, -⟩ := birth_data F.left.real ha hd
    obtain ⟨-, D', e', g2', -⟩ := birth_data F.right.real ha hd'
    rw [← h1] at g1 g2
    rw [← hbirth, ← h1] at g2'
    have h := congrArg (fun o => o.source) (F.code g1 g2 g2')
    have hm : decide ((b, 0) ∈ c.key.marks) = true := decide_eq_true hb
    simp only [codeOf, hm, true_and] at h
    rw [ite_eq_left (show (freshCaller x.2.1 D e).fresh = true from rfl), ite_eq_left (show (freshCaller y.2.1 D' e').fresh = true from rfl),
      Option.some.injEq] at h
    simp only [birthMarkValue, g2, g2', h]
  · have h := F.twin.target ha hr hd hd'
    have hi := F.twin.index ha (.inl hr)
    rw [index_eq hd, index_eq hd', ← hi, h2] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and] at h
    have e1 := target_value F.left.real ha hd j
    have e2 := target_value F.right.real ha hd' j
    rw [← hbirth, ← h1] at e2
    rw [← h1] at e1
    rw [← e1, ← e2, h.2]

theorem first (q : S12.CoordinateKey) (hq : q ∈ c.key.schema.first) (hn : ∀ a j, q ≠ .freshMark a j) :
    mosaicFirstValue x P c.key.requests m q = mosaicFirstValue y P c.key.requests m q := by
  have hq' : q ∈ (mosaicSchema (mosaicRequests c.key.requests)).first := by
    rcases List.mem_append.1 hq with h | h
    · exact (List.mem_filter.1 h).1
    · obtain ⟨b, -, rfl⟩ := List.mem_map.1 h; exact absurd rfl (hn _ _)
  obtain ⟨⟨r, i⟩, hi, hq'⟩ := List.mem_flatMap.1 hq'
  have hi : (rq c)[i]? = some r := List.mem_zipIdx_iff_getElem?.1 hi
  have hside : ∀ s, r.isSweep = true → s = sweepRank (rq c) i →
      ((pieceWithSweep (finiteMosaicPieces x P c.key.requests m) s).map (·.sideChange)) =
      (pieceWithSweep (finiteMosaicPieces y P c.key.requests m) s).map (·.sideChange) := by
    rintro s hs rfl
    have e1 := P865.sweep_value (x := x) (P := P) (m := m) hi hs
    have e2 := P865.sweep_value (x := y) (P := P) (m := m) hi hs
    have f1 := P1117.sweep_endpoint F.left.real e1
    have f2 := P1117.sweep_endpoint F.right.real e2
    rw [F.sweeps, f2] at f1
    exact (congrArg (Option.map _) e1).trans ((congrArg some f1.symm).trans (congrArg (Option.map _) e2).symm)
  have hout : r.isChunk = true → ((pieceWithChunk (finiteMosaicPieces x P c.key.requests m) (chunkRank (rq c) i)).map (·.outerCount)) =
      (pieceWithChunk (finiteMosaicPieces y P c.key.requests m) (chunkRank (rq c) i)).map (·.outerCount) := by
    intro hc
    obtain ⟨j, -, hj2⟩ := chunk_of_piece (x := x) (P := P) (m := m) hi hc
    have hj : chunkRank (rq c) i < c.key.schema.chunks := by
      have h4 := (List.getElem?_eq_some_iff.1 (P865.outer_value (x := x) (P := P) (m := m) hi hc)).1
      have e := congrArg (fun l => (l.filter MosaicRequest.isChunk).length) (P562.finiteMosaicPieces_requests x P c.key.requests m)
      simp only [List.filter_map, List.length_map, Function.comp_def] at e
      rw [e] at h4
      exact h4
    have h1 := F.counts ⟨_, hj⟩
    have e1 := sl_get (x := x) (P := P) (m := m) ⟨_, hj⟩
    have e2 := sl_get (x := y) (P := P) (m := m) ⟨_, hj⟩
    rw [e1, e2] at h1
    simp only [] at e1 e2
    rw [e1, e2]
    exact congrArg some h1
  cases r with
  | terminal a t => simp [requestCoordinates] at hq'
  | fresh a =>
    simp only [requestCoordinates, List.mem_singleton] at hq'
    exact absurd hq' (hn _ _)
  | central t u | face a ε | chunk a ε t u =>
    simp only [requestCoordinates, List.mem_singleton] at hq'
    subst hq'
    simp only [mosaicFirstValue]
    have h1 := congrArg (Option.map fun n : ℕ => (n : ℤ)) (hout rfl)
    rw [Option.map_map, Option.map_map] at h1
    exact congrArg (fun o => o.getD 0) h1
  | sweep a t u =>
    have h := hside _ rfl rfl
    simp only [requestCoordinates, List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with rfl | rfl
    · have := congrArg (Option.map Prod.fst) h
      rw [Option.map_map, Option.map_map] at this
      exact congrArg (fun o => o.getD 0) this
    · have := congrArg (Option.map Prod.snd) h
      rw [Option.map_map, Option.map_map] at this
      exact congrArg (fun o => o.getD 0) this
  | bridge a ε =>
    simp only [requestCoordinates, List.mem_singleton] at hq'
    subst hq'
    obtain ⟨e, h1, h2, h3, h4, ha⟩ := F.left.jump_data hi rfl
    obtain ⟨e', h1', h2', -⟩ := F.right.jump_data hi rfl
    rw [← (F.place hi).1] at h2'
    have h := F.step ha (by omega) h2 h2'
    simp only [mosaicFirstValue]
    rw [pc_get hi, pc_get hi]
    simp [h1, h1', h]

theorem coords : (chartCoordinates c.key x P m).Y = (chartCoordinates c.key y P m).Y ∧
    (chartCoordinates c.key x P m).e = (chartCoordinates c.key y P m).e := by
  constructor
  · funext i
    have hmem : c.key.schema.first[i] ∈ c.key.schema.first := List.getElem_mem _
    simp only [chartCoordinates]
    split
    · rename_i a j h
      rw [h] at hmem
      rcases List.mem_append.1 hmem with h1 | h1
      · have := (List.mem_filter.1 h1).2; simp at this
      · obtain ⟨b, hb, h2⟩ := List.mem_map.1 h1
        cases h2
        rw [Encodable.encodek, Option.getD_some]
        exact F.mark hb
    · rename_i h
      exact F.first _ hmem h
  · funext j
    rw [← P1117.chunk_discrepancy F.left.real, ← P1117.chunk_discrepancy F.right.real, F.runs, F.counts]

theorem key_eq : rawChartKey c x P m = rawChartKey c y P m := by
  have h1 : actualSweep x P c.key.requests m = actualSweep y P c.key.requests m := funext F.sweeps
  obtain ⟨h2, h3⟩ := F.coords
  unfold rawChartKey
  refine Prod.ext (funext fun b => ?_) ?_
  · unfold actualBlockAtom
    refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_)
    · change rawOf c b (actualSweep x P c.key.requests m)
          (fun j => ((pieceWithChunk (finiteMosaicPieces x P c.key.requests m) j).map (·.outerCount)).getD 0)
          (fun j => actualChunkRuns x P c.key.requests m j) = rawOf c b (actualSweep y P c.key.requests m)
          (fun j => ((pieceWithChunk (finiteMosaicPieces y P c.key.requests m) j).map (·.outerCount)).getD 0)
          (fun j => actualChunkRuns y P c.key.requests m j)
      rw [h1, show (fun j : Fin c.key.schema.chunks => ((pieceWithChunk (finiteMosaicPieces x P c.key.requests m) j).map (·.outerCount)).getD 0) =
        fun j : Fin c.key.schema.chunks => ((pieceWithChunk (finiteMosaicPieces y P c.key.requests m) j).map (·.outerCount)).getD 0 from
          funext F.counts, show (fun j : Fin c.key.schema.chunks => actualChunkRuns x P c.key.requests m j) =
        fun j : Fin c.key.schema.chunks => actualChunkRuns y P c.key.requests m j from funext F.runs]
    · rw [h2, h3]
    · obtain ⟨a, t, hq⟩ := kept_terminal F.left.real ⟨b, List.getElem_mem i.isLt⟩
      exact F.disk hq
  · rw [h1, h2, h3]

theorem npart_eq : P1751.npart c P m x = P1751.npart c P m y := by
  unfold P1751.npart
  refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun j => ?_) (funext fun i => ?_))
  · simp only [F.sweeps]
  · simp only [F.runs]
  · dsimp only
    split_ifs with h
    · have h1 := h.1
      unfold retainedTerminal at h1
      split at h1
      · rename_i a t hq
        rw [(F.left.rest_terminal hq).2.2, (F.right.rest_terminal hq).2.2, F.disk hq]
      · cases h1
    · rfl

theorem hidden_eq : H22.hidden c P m x = H22.hidden c P m y := Prod.ext F.layout_eq (congrArg (fun o : H22.FullCode => o.2) F.eq)

end Full
end CriticalFK.P1921
