import CriticalFK.P1972Flags
import CriticalFK.P1972Ports
import CriticalFK.P1972Marks

/-! P1972: the pieces, the chart code and the admissibility go over. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1972
open I01 S03 S08 S48 P656 P659
open P1302 (callers codeOf)

variable {x y : PalmSample} (T : Twin x y) {h : ℕ} {P : ℝ} {m : MosaicMarks}

/-- All callers in front of the requests have a boundary in both maps. -/
def Reach (T : Twin x y) (h : ℕ) : Prop := ∀ r ∈ mosaicRequests h, ∀ j, Here T.W (r.address.take j)

theorem Reach.here {T : Twin x y} (H : Reach T h) {r} (hr : r ∈ mosaicRequests h) : Here T.W r.address := by
  simpa using H r hr r.address.length

include T

/-- The pieces of the two maps. -/
theorem Twin.pieces (H : Reach T h) : List.Forall₂ (PcR T.W) (finiteMosaicPieces x P h m) (finiteMosaicPieces y P h m) := by
  unfold finiteMosaicPieces
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  rintro ⟨q, i⟩ hq
  exact T.piece P _ m i q (H.here (List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.1 hq)))

omit T in
theorem request_mem {v : PalmSample} {p : MosaicPiece v} (hp : p ∈ finiteMosaicPieces v P h m) : p.request ∈ mosaicRequests h := by
  obtain ⟨i, hi, -⟩ := P1302.piece_read hp
  exact List.mem_of_getElem? hi

theorem Twin.interface (H : Reach T h) (hv : ∀ p ∈ finiteMosaicPieces x P h m, p.Valid P (mosaicRequests h) m) (q : BoundaryPort) :
    chartInterface y P h m q = rename T.W.names (chartInterface x P h m q) := by
  unfold chartInterface
  have h1 := forall₂_get (T.pieces (P := P) (m := m) H) q.1
  cases h2 : (finiteMosaicPieces x P h m)[q.1]? with
  | none =>
    rw [h2] at h1
    cases h3 : (finiteMosaicPieces y P h m)[q.1]? with
    | none => rfl
    | some p' => rw [h3] at h1; cases h1
  | some p =>
    rw [h2] at h1
    cases h3 : (finiteMosaicPieces y P h m)[q.1]? with
    | none => rw [h3] at h1; cases h1
    | some p' =>
      rw [h3] at h1
      cases h1 with
      | some h1 =>
        have key : ∀ (L : List (List (ℕ × ℕ))), (((L.map (rename T.W.names))[q.2.2]?).getD []) = rename T.W.names ((L[q.2.2]?).getD []) := by
          intro L
          rw [List.getElem?_map]
          cases L[q.2.2]? <;> rfl
        dsimp only
        rw [T.inputs h1, T.outputs h1 ?_]
        · split_ifs <;> exact key _
        · intro s u hr
          obtain ⟨-, -, -, h4⟩ := hv p (List.mem_of_getElem? h2)
          rw [hr] at h4
          exact ⟨h4.2.2.2.2.2.2.1.le, h4.2.2.2.2.2.2.2⟩

/-- **The chart code does not see the difference.** -/
theorem Twin.chart (H : Reach T h) (hv : ∀ p ∈ finiteMosaicPieces x P h m, p.Valid P (mosaicRequests h) m) (g : List (List ℕ)) :
    finiteChartCode y P h m g = finiteChartCode x P h m g := by
  have h1 := T.interface H hv
  have h2 : ∀ s t rev, transportValues (chartInterface y P h m s) (chartInterface y P h m t) rev =
      transportValues (chartInterface x P h m s) (chartInterface x P h m t) rev := fun s t rev => by rw [h1, h1, values_rename]
  have h3 : ∀ s t, transportReversed (chartInterface y P h m s) (chartInterface y P h m t) =
      transportReversed (chartInterface x P h m s) (chartInterface x P h m t) := fun s t => by unfold transportReversed; rw [h2, h2]
  have h4 : ∀ L : List BoundaryPort, L.map (fun q => (chartInterface y P h m q).map Prod.fst) =
      (L.map fun q => (chartInterface x P h m q).map Prod.fst).map (List.map T.W.names) := by
    intro L
    rw [List.map_map]
    refine List.map_congr_left fun q _ => ?_
    rw [h1]; simp [rename]
  unfold finiteChartCode chartKey transportRows transportSignature
  simp only [h2, h3, h4, ports_rename, T.marks H]

theorem Twin.valid (H : Reach T h) {p : MosaicPiece x} {p' : MosaicPiece y} (hp : PcR T.W p p') (hr : p.request ∈ mosaicRequests h)
    (hv : p.Valid P (mosaicRequests h) m) : p'.Valid P (mosaicRequests h) m := by
  obtain ⟨h0, h1, h2, h3⟩ := hv
  have some_of : ∀ {b b'}, Option.Rel (StR T.W) b b' → b.isSome → b'.isSome := by
    intro b b' hb h; cases hb with
    | none => exact h
    | some => rfl
  refine ⟨h0, some_of hp.before h1, some_of hp.after h2, ?_⟩
  have e1 := hp.first
  have e2 := hp.last
  have e3 := hp.start
  have e4 := hp.stop
  have e5 := hp.events
  have e6 := H.here hr
  rw [hp.request]
  generalize p.request = r at h3 e6 ⊢
  cases r with
  | fresh a =>
    obtain ⟨c, g1, g2, g3, g4, g5⟩ := h3
    obtain ⟨d, e, hd, he, hP, hp0⟩ := e6
    obtain rfl := Option.some.inj (g1.symm.trans hd)
    rw [hP.seed hp0] at g3 g4
    exact ⟨e, he, hP.rel.fresh.trans g2, g3, g4, g5⟩
  | sweep a t u =>
    obtain ⟨g1, g2, g3, g4⟩ := h3
    dsimp only
    rw [e1, e2, ← e5.length_eq]
    exact ⟨T.valid_time.2 g1, T.valid_time.2 g2, g3, g4⟩
  | bridge a κ => exact ⟨h3.1, e5.length_eq.symm.trans h3.2⟩
  | face a κ => exact ⟨h3.1, e5.length_eq.symm.trans h3.2⟩
  | chunk a κ t u =>
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, e, he, s, runs, g10, g11⟩ := h3
    dsimp only
    rw [e3, e4]
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 he
    obtain ⟨-, -, f, -, -, h6, -, -, -, h7⟩ := hp.move n e hn
    exact ⟨g1, g2, g3, g4, g5, g6, g7, g8, e5.length_eq.symm.trans g9, f, List.mem_of_getElem? h6, s, runs, h7.step.trans g10, g11⟩
  | central t u =>
    dsimp only
    rw [e3, e4, T.blue]
    exact h3
  | terminal a t =>
    dsimp only
    rw [e1]
    exact ⟨T.valid_time.2 h3.1, h3.2⟩

omit T in
theorem PcR.separate {W : Across x.2.1 y.2.1} {p q : MosaicPiece x} {p' q' : MosaicPiece y} (hp : PcR W p p') (hq : PcR W q q')
    (h : p.Separate q) : p'.Separate q' := by
  unfold MosaicPiece.Separate at h ⊢
  rw [hp.request, hq.request, hp.first, hp.last, hp.start, hp.stop, hq.first, hq.last, hq.start, hq.stop]
  exact h

theorem Twin.schedule (H : Reach T h) : List.Forall₂ (fun o o' : S12.MosaicInstruction => (o.Interior → o'.Interior) ∧
    o'.isTerminal = o.isTerminal ∧ o'.polygon = o.polygon) (finiteMosaic x P h m).schedule (finiteMosaic y P h m).schedule := by
  have hl := T.pieces (P := P) (m := m) H
  have hm := forall₂_members hl
  unfold finiteMosaic
  dsimp only
  refine List.forall₂_iff_get.2 ⟨by simp [hl.length_eq], fun i h1 h2 => ?_⟩
  have h3 : i < (finiteMosaicPieces x P h m).length := by simpa using h1
  have h4 : i < (finiteMosaicPieces y P h m).length := by simpa using h2
  obtain ⟨hp, -, hR⟩ := (List.forall₂_iff_get.1 hm).2 i h3 h4
  have e6 := H.here (request_mem hp)
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_zipIdx, Nat.zero_add] at hR e6 ⊢
  generalize (finiteMosaicPieces x P h m)[i] = p at hR e6 ⊢
  generalize (finiteMosaicPieces y P h m)[i] = p' at hR ⊢
  have r1 := hR.request
  have r2 := hR.first
  have r3 := hR.last
  unfold MosaicPiece.instruction MosaicPiece.polygon
  rw [r1, r2, r3]
  generalize p.request = r at e6 ⊢
  cases r with
  | fresh a =>
    refine ⟨fun h => ?_, rfl, rfl⟩
    obtain ⟨d, e, hd, he, hP, hp0⟩ := e6
    replace hd : mosaicCaller x a = some d := hd
    replace he : mosaicCaller y a = some e := he
    dsimp only at h ⊢
    rw [hd] at h
    rw [he]
    simp only [Option.map_some, Option.getD_some] at h ⊢
    rw [← hP.seed hp0]; exact h
  | _ => exact ⟨fun h => h, rfl, rfl⟩

omit T in
/-- The order of the pieces is a fact about the reader. -/
theorem ordered (v : PalmSample) : (finiteMosaic v P h m).Ordered := by
  intro i j hj
  change piecePredecessor (finiteMosaicPieces v P h m) i = some j at hj
  unfold piecePredecessor at hj
  obtain ⟨h1, h2⟩ := List.mem_filter.1 (List.mem_of_getLast? hj)
  refine ⟨List.mem_range.1 h1, ?_⟩
  change i < (List.map _ (finiteMosaicPieces v P h m).zipIdx).length
  rw [List.length_map, List.length_zipIdx]
  by_contra h3
  rw [List.getElem?_eq_none (not_lt.1 h3)] at h2
  cases (finiteMosaicPieces v P h m)[j]? <;> simp at h2

/-- **Admissible charts stay admissible.** -/
theorem Twin.admissible (H : Reach T h) (hx : finiteMosaicAdmissible x P h m) : finiteMosaicAdmissible y P h m := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, ⟨h9, h10, h11⟩, h12⟩ := hx
  have hl := T.pieces (P := P) (m := m) H
  have hs := T.schedule (P := P) (m := m) H
  have get : ∀ p' ∈ finiteMosaicPieces y P h m, ∃ p ∈ finiteMosaicPieces x P h m, PcR T.W p p' := by
    intro p' hp'
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hp'
    obtain ⟨p, hp, hq⟩ := option_rel_right (forall₂_get hl n) hn
    exact ⟨p, List.mem_of_getElem? hp, hq⟩
  refine ⟨h1, fun p' hp' => ?_, P1404.rel_pairwise (fun a b c => a.separate b c) hl h3, T.cover hl h4, fun o' ho' => ?_, ordered y,
    fun i j hi hj hij ht => ?_, h8, ⟨P1404.rel_pairwise (S := fun p q => Disjoint p.ownedDarts q.ownedDarts)
      (S' := fun p q => Disjoint p.ownedDarts q.ownedDarts) (fun a b c => T.disjoint a b c) hl h9, fun p' hp' a t hr => ?_,
      P1404.rel_pairwise (S := MosaicPiece.Apart) (S' := MosaicPiece.Apart) (fun a b c => T.apart a b c) hl h11⟩, fun r hr s hs i hi j hj c d hc hd hcd => ?_⟩
  · obtain ⟨p, hp, hq⟩ := get p' hp'
    exact T.valid H hq (request_mem hp) (h2 p hp)
  · obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 ho'
    obtain ⟨o, ho, hq⟩ := option_rel_right (forall₂_get hs n) hn
    exact hq.1 (h5 o (List.mem_of_getElem? ho))
  · have hi' := hs.length_eq ▸ hi
    have hj' := hs.length_eq ▸ hj
    have a := (List.forall₂_iff_get.1 hs).2 i hi' hi
    have b := (List.forall₂_iff_get.1 hs).2 j hj' hj
    simp only [List.get_eq_getElem] at a b
    rw [a.2.2, b.2.2]
    exact h7 i j hi' hj' hij (a.2.1 ▸ ht)
  · obtain ⟨p, hp, hq⟩ := get p' hp'
    obtain ⟨z, hz, h0⟩ := h10 p hp a t (hq.request ▸ hr)
    have h13 := hq.after
    rw [hz] at h13
    cases ha : p'.after with
    | none => rw [ha] at h13; cases h13
    | some w =>
      rw [ha] at h13
      cases h13 with
      | some h13 => exact ⟨w, rfl, (size_eq h13.rel.1).symm ▸ h0⟩
  · obtain ⟨c', c1, e1, e2, e3, e4⟩ := H r hr i
    obtain ⟨d', d1, f1, f2, f3, f4⟩ := H s hs j
    obtain rfl := Option.some.inj (e2.symm.trans hc)
    obtain rfl := Option.some.inj (f2.symm.trans hd)
    exact h12 r hr s hs i hi j hj c' d' e1 f1 (((e3.keyed e4).iff (f3.keyed f4)).2 hcd)

end CriticalFK.P1972
