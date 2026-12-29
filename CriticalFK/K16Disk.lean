import CriticalFK.I01DefsActualSurface

/-! K16: the wiring of a block which is one terminal: nothing is linked. So all realized codes of one terminal have the same wiring (used by `P1587.sameLocal`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.K16
open I01 I01.Wiring

theorem pieces_get {x : PalmSample} {P : ℝ} {h i : ℕ} {m : MosaicMarks} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) :
    (finiteMosaicPieces x P h m)[i]? = some (readMosaicPiece x P (mosaicRequests h) m i r) := by
  simp [finiteMosaicPieces, List.getElem?_map, List.getElem?_zipIdx, hi]

/-- A terminal is linked with nothing, seen from the terminal. -/
theorem link_terminal {c : FiniteChartCode} {i : ℕ} {a t} (hi : (mosaicRequests c.key.requests)[i]? = some (.terminal a t)) (x : PalmSample) (P : ℝ)
    (m : MosaicMarks) : linkAt c x P m i i = (false,false,false,false) := by
  unfold linkAt
  rw [pieces_get hi]
  refine Prod.ext (decide_eq_false ?_) (Prod.ext (decide_eq_false ?_) (Prod.ext (decide_eq_false ?_) (decide_eq_false ?_)))
  · exact fun h => h
  · exact fun h => lt_irrefl _ (h.2 rfl)
  · exact fun h => absurd h.1 (by simp [readMosaicPiece, MosaicRequest.isChunk])
  · rintro ⟨e, he, -⟩
    simp [readMosaicPiece] at he

/-- The row of an empty interface has no entries. -/
theorem row_nil {bs : List (List ℕ)} {n : ℕ} (hn : bs[n]? = some []) (k v : ℕ) : ((portSignature bs).getD n [])[k]? ≠ some (some v) := by
  intro h
  unfold portSignature at h
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, hn, Option.map_some, Option.getD_some, List.filter_nil, List.not_mem_nil, if_false] at h
  obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.1 h
  cases h

theorem port_get {h i : ℕ} (hi : i < (mosaicRequests h).length) {y : ℕ} (hy : y = 0 ∨ y = 1) (f : BoundaryPort → List ℕ) :
    ((chartPorts h true ++ chartPorts h false).map f)[(chartPorts h true ++ chartPorts h false).idxOf (i,true,y)]? = some (f (i,true,y)) := by
  have hm : (i,true,y) ∈ chartPorts h true ++ chartPorts h false := by
    refine List.mem_append_left _ (List.mem_flatMap.2 ⟨i,List.mem_range.2 hi,?_⟩)
    rcases hy with rfl | rfl <;> simp [piecePorts]
  rw [List.getElem?_map, List.getElem?_eq_getElem (List.idxOf_lt_length_iff.2 hm), List.getElem_idxOf]
  rfl

/-- A terminal has no outputs. -/
theorem no_output {h i : ℕ} {a t} (hi : (mosaicRequests h)[i]? = some (.terminal a t)) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (y : ℕ) :
    chartInterface x P h m (i,true,y) = [] := by
  unfold chartInterface
  rw [show (finiteMosaicPieces x P h m)[(i,true,y).1]? = _ from pieces_get hi]
  simp [MosaicPiece.outputs, readMosaicPiece]

/-- **The wiring of a realized block of one terminal.** -/
theorem wiring_terminal {q : LocalChartType} {i : ℕ} {a t} (hg : q.1.groups.getD q.2.val [] = [i])
    (hi : (mosaicRequests q.1.key.requests)[i]? = some (.terminal a t)) (hr : ∃ x P m, q.1.Realized x P m) :
    blockWiring q = ({[[(false,false,false,false)]]},[[List.replicate 16 false]]) := by
  refine Prod.ext ?_ ?_
  · ext M
    change (∃ x P m, q.1.Realized x P m ∧ M = _) ↔ M = _
    simp only [hg, List.map_cons, List.map_nil, link_terminal hi]
    exact ⟨fun ⟨_,_,_,_,h⟩ => h,fun h => let ⟨x,P,m,hx⟩ := hr; ⟨x,P,m,hx,h⟩⟩
  · change List.map _ (q.1.groups.getD q.2.val []) = _
    simp only [hg, List.map_cons, List.map_nil]
    obtain ⟨x,P,m,-,hx⟩ := hr
    have hp : q.1.ports = portSignature ((chartPorts q.1.key.requests true ++ chartPorts q.1.key.requests false).map
        fun u => (chartInterface x P q.1.key.requests m u).map Prod.fst) := congrArg FiniteChartCode.ports hx.symm
    have hl : i < (mosaicRequests q.1.key.requests).length := (List.getElem?_eq_some_iff.1 hi).1
    have h0 : ∀ y, y = 0 ∨ y = 1 → ∀ k v, (q.1.ports.getD (portPlace q.1 (i,true,y)) [])[k]? ≠ some (some v) := fun y hy k v => by
      rw [hp]
      refine row_nil ?_ k v
      unfold portPlace
      rw [port_get hl hy, no_output hi]
      rfl
    have e1 : ∀ last y y', (y = 0 ∨ y = 1) → endIn q.1 last (i,true,y) (i,false,y') = false := fun last y y' hy =>
      decide_eq_false fun ⟨k,n,h,_⟩ => h0 y hy k n h
    have e2 : ∀ last y y', (y' = 0 ∨ y' = 1) → endIn q.1 last (i,false,y) (i,true,y') = false := fun last y y' hy =>
      decide_eq_false fun ⟨k,_,_,⟨n',h⟩,_⟩ => h0 y' hy k n' h
    simp [ends, e1, e2, List.replicate]

/-- The pieces of a block whose only kind is a terminal. -/
theorem one_terminal {q : LocalChartType} {u : Bool} (h : blockKinds q = [some (6,u)]) :
    ∃ i a t, q.1.groups.getD q.2.val [] = [i] ∧ (mosaicRequests q.1.key.requests)[i]? = some (.terminal a t) := by
  unfold blockKinds at h
  obtain ⟨i,hg,h1⟩ := List.map_eq_singleton_iff.1 h
  obtain ⟨r,hr,h2⟩ := Option.map_eq_some_iff.1 h1
  have h3 : requestKind r = 6 := congrArg Prod.fst h2
  cases r <;> simp [requestKind] at h3
  exact ⟨i,_,_,hg,hr⟩

/-- All realized blocks of one terminal have one wiring. -/
theorem wiring_disk {q q' : LocalChartType} {u u' : Bool} (h : blockKinds q = [some (6,u)]) (h' : blockKinds q' = [some (6,u')])
    (hr : ∃ x P m, q.1.Realized x P m) (hr' : ∃ x P m, q'.1.Realized x P m) : blockWiring q = blockWiring q' := by
  obtain ⟨i,a,t,h1,h2⟩ := one_terminal h
  obtain ⟨i',a',t',h1',h2'⟩ := one_terminal h'
  rw [wiring_terminal h1 h2 hr, wiring_terminal h1' h2' hr']

end CriticalFK.K16
#print axioms CriticalFK.K16.wiring_disk
