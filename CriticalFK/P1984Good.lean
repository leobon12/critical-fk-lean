import CriticalFK.P1984Place

/-! P1984: the map y is a good chart with the code of x (`draft_y`, `code_y`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1984
open I01 S08 S03 P799 P873 P872 P865 P1893
open P1302 (callers childStep readsTarget entered stopStep)
open P1598 (rq pc Item)
open P1980 (mapF lab)
open P1921 (ent)
open P965 (IsCut)

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x y : PalmSample} {a a' b : S12.Address} {R : List ℕ} {I : S12.Address → ℕ → Item}
  {Z : S12.Address → Filling}

/-- Rings stay balanced. -/
def Level (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (I : S12.Address → ℕ → Item) : Prop :=
  ∀ a ∈ callers c, ∀ t < stopStep c x P m a, ∀ s runs, (I a t).1 = .face s runs → |(runs.sum : ℝ) - runs.length| ≤ P ^ (3/4 : ℝ)

/-- What `Build` gives besides the plays. -/
structure Fine (c : FiniteChartCode) (x y : PalmSample) : Prop where
  bit : y.2.2.2 = false
  aimed : P1920.Aimed (trim c x) y
  seeds : ∀ q, 0 < y.2.1.2 q ∧ y.2.1.2 q < 1

namespace Game
variable (G : Game c P m x y R I Z) (K : Keep c P m x R I)
include G

theorem entered_eq (a : S12.Address) : entered c y a = entered c x a := by
  unfold P1302.entered
  refine List.filterMap_congr fun b hb => ?_
  split_ifs with h
  · exact G.born hb h.1 h.2.1
  · rfl

theorem size (ha : a ∈ callers c) {d d'} (hd : mosaicCaller x a = some d) (hd' : mosaicCaller y a = some d') : d'.disk.filling.1 = d.disk.filling.1 := by
  obtain ⟨φ, hφ⟩ := G.kin.perm
  have := congrArg List.length (G.kin.img hφ ha hd hd').rim
  rwa [List.length_map, P656.boundary_length, P656.boundary_length] at this

/-- Every caller of the chart finds an allowed target in y, also the kept ones. -/
theorem aimed (F : Fine c x y) : P1920.Aimed c y := by
  intro a ha d' hd' h
  by_cases hk : a ∈ callers (trim c x)
  · exact F.aimed a hk d' hd' h
  · have hk' : Kept c x a := by
      by_contra h'; exact hk ((trim_callers G.whole).2 ⟨ha, h'⟩)
    have hu : Uses c x a := .inr hk'.2.2.2
    obtain ⟨d, hd⟩ := P1920.caller_some G.whole ha
    obtain ⟨φ, hφ⟩ := G.kin.perm
    have J := G.kin.img hφ ha hd hd'
    rw [G.kin.index ha hu]
    refine G.aim a ha d hd ?_
    obtain ⟨t, h1, h2⟩ := h
    rw [J.elig] at h1
    obtain ⟨u, hu', rfl⟩ := List.mem_map.1 h1
    refine ⟨u, hu', fun h3 => h2 ?_⟩
    rw [J.active hu hd (G.kin.full a ha d hd), h3]

include K

/-- Sides and places of the pieces are the same. -/
theorem layout : H22.layout c P m y = H22.layout c P m x := by
  unfold H22.layout
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_map, List.getElem?_map]
  cases hi : (rq c)[i]? with
  | none =>
    have : ∀ z : PalmSample, (P1751.piecesOf c P m z)[i]? = none := fun z => by
      unfold P1751.piecesOf; rw [P865.pieces_get, P865.pieceAt, hi]; rfl
    rw [this, this]; rfl
  | some r =>
    rw [show (P1751.piecesOf c P m x)[i]? = _ from P1598.pc_get hi, show (P1751.piecesOf c P m y)[i]? = _ from P1598.pc_get hi]
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, P1598.pc_request, (G.ends K hi).1, and_true]
    split_ifs with hj
    · obtain ⟨e, h1, h2, h3, h4, ha⟩ := G.st.jump_data hi hj
      obtain ⟨e', q1, -, -, q2, -⟩ := P1983.jump_of hi hj ((G.desig K _ i).trans (G.jump_desig hi hj))
      obtain ⟨e₁, e₂, j1, j2, -, j3, -⟩ := G.step ha (t := (pc c x P m i r).first) (by omega)
      cases h2.symm.trans j1
      cases q1.symm.trans j2
      rw [h1, show (pc c y P m i r).events = [e'] from q2, List.map_singleton, List.map_singleton]
      rcases j3 with ⟨σ, j, g1, g2⟩ | ⟨σ, u, u', g1, g2, -⟩
      · rw [g1, g2]
      · rw [g1, g2]; rfl
    · rfl

omit K in
/-- A cut of the clock lies before the stop. -/
theorem cut_le (ha : a ∈ callers c) {t : MosaicTime} (h : IsCut c.key.requests a t) : requestStep x P (rq c) m a t ≤ stopStep c x P m a := by
  have key : ∀ {i r}, (rq c)[i]? = some r → r.address = a → requestStep x P (rq c) m a (P1983.beg i r) = (pc c x P m i r).first ∧
      requestStep x P (rq c) m a (P1983.en i r) = (pc c x P m i r).last ∧ (pc c x P m i r).last ≤ stopStep c x P m a := by
    rintro i r hi rfl
    have h1 := P1983.ends (w := x) (P := P) (m := m) hi fun hj => by rw [G.jump_desig hi hj]; rfl
    have h3 := P1302.last_le_stop (P1598.pc_mem (x := x) (P := P) (m := m) hi)
    rw [req_eq] at h3
    exact ⟨h1.1.symm, h1.2.symm, h3⟩
  cases h with
  | start => exact Nat.zero_le _
  | sweep_first h =>
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 h
    obtain ⟨h1, -, h3⟩ := key hi rfl
    have hv := (G.st.adm.valid i _ hi).2.2.2
    rw [req_eq] at hv
    exact h1.trans_le (hv.2.2.1.le.trans h3)
  | sweep_last h =>
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 h
    obtain ⟨-, h2, h3⟩ := key hi rfl
    exact h2.trans_le h3
  | stop h =>
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 h
    obtain ⟨-, h2, h3⟩ := key hi rfl
    exact h2.trans_le h3
  | @before i r hi hr hj =>
    obtain ⟨h1, -, h3⟩ := key hi hr
    obtain ⟨-, -, -, h4, -⟩ := G.st.jump_data hi hj
    have : P1983.beg i r = .beforeJump i := by cases r <;> first | rfl | cases hj
    rw [this] at h1
    omega
  | @after i r hi hr hj =>
    obtain ⟨-, h2, h3⟩ := key hi hr
    have : P1983.en i r = .afterJump i := by cases r <;> first | rfl | cases hj
    rw [this] at h2
    omega

omit K in
theorem slice_x {i r} (hi : (rq c)[i]? = some r) (hc : P1752.isCut r = true) : (pc c x P m i r).outerStart < (pc c x P m i r).outerStop ∧
    (pc c x P m i r).outerStop ≤ (P1302.place (pc c x P m i r)).2 := by
  have hv := G.st.adm.valid i r hi
  cases r with
  | central t u =>
    have h := hv.2.2.2
    rw [req_eq] at h
    exact h.2.2.2.2.2.2
  | chunk a ε t u =>
    obtain ⟨-, e, -, s, runs, -, h1, -, -, -, h2, h3, h4, -⟩ := ring_read (r := .chunk a ε t u) rfl hv
    obtain ⟨e', h1', -, -, -, -, -, h5⟩ := P1983.jump_of hi rfl (G.jump_desig hi rfl)
    cases h1.symm.trans h1'
    rcases h5 with ⟨-, h5⟩ | ⟨s', runs', h5, -, -, h6⟩
    · cases h5
    cases h2.symm.trans h5
    exact ⟨h3, h4.trans_eq (h6 a ε t u rfl).2.2.symm⟩
  | _ => cases hc

theorem level (L : Level c P m x I) : P1300.SidesBalanced c P y m := by
  intro p hp e he s runs hs
  obtain ⟨i, r, hi, rfl, -⟩ := P1598.mem_pc hp
  have ha : r.address ∈ callers c := P1983.addr_mem hi
  have key : ∃ t < stopStep c x P m r.address, (mosaicTrace y r.address)[t]? = some e := by
    by_cases hj : r.isJump = true
    · obtain ⟨-, -, -, h1, h2, -⟩ := G.st.jump_data hi hj
      obtain ⟨e', q1, -, -, q2, -⟩ := P1983.jump_of hi hj ((G.desig K _ i).trans (G.jump_desig hi hj))
      rw [show (pc c y P m i r).events = [e'] from q2, List.mem_singleton] at he
      exact ⟨_, by omega, he ▸ q1⟩
    · cases r with
      | sweep a t u =>
        have h1 : (pc c y P m i (.sweep a t u)).events = ((mosaicTrace y a).drop (pc c y P m i (.sweep a t u)).first).take
          ((pc c y P m i (.sweep a t u)).last - (pc c y P m i (.sweep a t u)).first) := rfl
        rw [h1, (G.ends K hi).1, (G.ends K hi).2] at he
        obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 he
        rw [List.getElem?_take] at hn
        split_ifs at hn with h2
        rw [List.getElem?_drop] at hn
        have h3 := P1302.last_le_stop (P1598.pc_mem (x := x) (P := P) (m := m) hi)
        rw [req_eq] at h3
        exact ⟨_, by omega, hn⟩
      | bridge | face | chunk => exact absurd rfl hj
      | _ => cases he
  obtain ⟨t, ht, h1⟩ := key
  obtain ⟨-, e', -, h2, h3, -⟩ := G.step ha ht
  cases h1.symm.trans h2
  exact L _ ha t ht s runs (h3 ▸ hs)

/-- The requests lie in y as in x. -/
theorem parallel (D : Draft c P m x) : Parallel c P m x P m y where
  kind := {
    rank := rfl
    side := by rw [G.layout K]
    birth := fun a ha => G.kin.birth ha
    order := fun a ha t u ht hu => by
      have h1 : stp c P m y a t = stp c P m x a t := G.stp_eq K ht
      have h2 : stp c P m y a u = stp c P m x a u := G.stp_eq K hu
      rw [h1, h2]
    child := fun b hb h1 h2 i _ => by
      rw [G.born hb h1 h2, show designatedStep y P (P1751.requests c) m b.dropLast i = _ from G.desig K _ i] }
  shape := D.1.1
  window := fun r hr t ht => by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hr
    have h := (G.st.adm.valid i r hi).2.2.2
    rw [request_eq] at h
    cases r with
    | sweep a u v =>
      simp only [MosaicRequest.times, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact h.1.1
      · exact h.2.1.1
    | chunk a ε u v =>
      simp only [MosaicRequest.times, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact h.2.1
      · exact h.2.2.1
    | central u v =>
      simp only [MosaicRequest.times, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact h.1
      · exact h.2.1
    | terminal a u =>
      simp only [MosaicRequest.times, List.mem_cons, List.not_mem_nil, or_false] at ht
      subst ht
      exact h.1.1
    | _ => simp [MosaicRequest.times] at ht
  caller := fun a ha => by
    obtain ⟨d, hd⟩ := P1920.caller_some G.whole ha
    obtain ⟨d', hd'⟩ := G.caller ha
    have h := P1920.size_pos G.whole ha hd
    rw [← G.size ha hd hd'] at h
    unfold P965.rimLen
    rw [hd', Option.map_some, Option.getD_some, P656.boundary_length]
    exact_mod_cast h
  index := fun a hr => G.kin.index (P1920.reads_mem hr) (.inl hr)
  cut := fun a ha t ht => by
    have h1 : stp c P m y a t = stp c P m x a t := G.stp_eq K ht
    have h2 : stp c P m x a t ≤ stopStep c x P m a := G.cut_le ha ht
    have h3 : stopStep c x P m a ≤ (mosaicTrace y a).length := by
      rcases Nat.eq_zero_or_pos (stopStep c x P m a) with h | h
      · omega
      · obtain ⟨_, _, -, h2, -⟩ := G.step ha (t := stopStep c x P m a - 1) (by omega)
        have := (List.getElem?_eq_some_iff.1 h2).1
        omega
    omega
  desig := fun i r hi hj => by
    rw [show designatedStep y P (P1751.requests c) m r.address i = _ from G.desig K _ i, G.jump_desig hi hj]; rfl
  ring := fun i r hi hc => by
    obtain ⟨h1, h2, h3⟩ := G.outer K hi hc
    change (pc c y P m i r).outerStart < (pc c y P m i r).outerStop ∧ (pc c y P m i r).outerStop ≤ (P1302.place (pc c y P m i r)).2
    rw [h1, h2, h3]
    exact G.slice_x hi hc
  slices := fun i j r s hi hj hc hc' _ => by
    change (pc c y P m i r).outerStop ≤ (pc c y P m j s).outerStart ↔ _
    rw [(G.outer K hi hc).2.1, (G.outer K hj hc').1]
  unit := P1983.unit_self D

/-- **y is a good chart.** -/
theorem draft (hO : Order) (hc : c.Separable) (hP : 1 < P) (D : Draft c P m x) (L : Level c P m x I) (F : Fine c x y) : Draft c P m y :=
  hO c hc P P hP hP m x m y D (G.parallel K D) (G.level K L) F.bit (G.blue ▸ G.bx) (by rw [G.blue, G.red]; exact D.2.2.2.2.2.1) (G.aimed F) F.seeds

theorem matched (D : Draft c P m x) (Dy : Draft c P m y) : Match c P m x y (stopStep c x P m) (H22.poolLen c x) where
  kin := G.kin
  nil := P1920.blue_used G.whole
  red := G.whole.2.2.2.2
  validx := fun i r hi => G.st.adm.valid i r hi
  validy := fun i r hi => (P1983.adm Dy).valid i r hi
  first := fun i r hi => (G.ends K hi).1
  last := fun i r hi => (G.ends K hi).2
  here := fun i r hi hr => by
    have h3 := P1302.last_le_stop (P1598.pc_mem (x := x) (P := P) (m := m) hi)
    rw [req_eq] at h3
    refine ⟨P1983.addr_mem hi, ?_, h3⟩
    have h1 := (P1983.ends (w := x) (P := P) (m := m) hi fun hj => by rw [G.jump_desig hi hj]; rfl).1
    exact h1.trans_le (G.cut_le (P1983.addr_mem hi) (P1983.cuts (h := c.key.requests) hi).1)
  jump := fun i r hi hj => by
    have := G.whole.2.2.1.2 _ (P1598.pc_mem hi) (by rw [P1598.pc_request]; exact hj)
    rwa [P1598.pc_request] at this
  ring := fun i r hi hr e e' s runs runs' he he' hs hs' => by
    obtain ⟨-, -, -, h1, h2, ha⟩ := G.st.jump_data hi (ring_jump hr).1
    obtain ⟨e₁, e₂, j1, j2, j3, -⟩ := G.step ha (t := (pc c x P m i r).first) (by omega)
    cases he'.symm.trans j2
    exact K.ring i r hi hr e s runs runs' he hs (j3 ▸ hs')
  mid := fun i t u hi => by rw [G.runs]; exact K.mid i t u hi
  marks := P1983.marks_y (G.parallel K D)

/-- **y has the code of x.** -/
theorem code (D : Draft c P m x) (Dy : Draft c P m y) : codeAt c P m y = codeAt c P m x := (G.matched K D Dy).code_eq c.groups

end Game
end CriticalFK.P1984
