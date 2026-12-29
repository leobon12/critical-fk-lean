import CriticalFK.P2119Plan
import CriticalFK.P2119OnePieces
import CriticalFK.P1984Play
import CriticalFK.P1984Place
import CriticalFK.P1984Fill

/-! P2156: two realized charts with the same data (`P2119.full`) make the same steps, have the same births, sources and list entries, and their
pieces lie at the same places. The places are read directly from the equal steps (`jumps_prefix`); no third map is used. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2156
open I01 S08 S03 P656 P873 P865 P2119
open P1302 (callers childStep readsTarget entered stopStep centralRuns)
open P1984 (Alike Counts jumps jumps_prefix indices_jumps slotNo Kin Half)
open P1596 (theCode code_some)

variable {N : ℕ} {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x y : PalmSample} {a : S12.Address}

theorem good_half (H : Good c P m x) : Half c x where
  caller := fun _ ha => caller_some H ha
  up := fun _ hb h1 h2 => P1596.drop_mem hb h1 h2
  kid := fun _ hb h1 h2 => by
    obtain ⟨_, l, _, _, h, -⟩ := child_some H hb h1 h2
    exact ⟨l, h⟩
  inj := fun b hb b' hb' h1 h2 h1' h2' hp hs => by
    obtain ⟨s, h3⟩ := P1596.child_of h1 h2
    obtain ⟨s', h3'⟩ := P1596.child_of h1' h2'
    rw [← hp] at h3'
    obtain ⟨D, hD⟩ := cut_some H
    refine steps_injective hD H hb hb' ?_ ?_
    · rw [h3, h3', P1596.side_child, P1596.side_child]
    · rw [h3, h3'] at hs ⊢
      rw [P1596.stepAddr_child, P1596.stepAddr_child, hs]

/-- Number of steps in the code. -/
theorem steps_len (H : Good c P m x) (ha : a ∈ callers c) : (theCode c x P m a).steps.length = stopStep c x P m a := by
  obtain ⟨d, hd⟩ := caller_some H ha
  rw [code_some hd, P1598.code_length hd]
  exact min_eq_left (One.stop_le H a)

section
variable (hx : Good c P m x) (hy : Good c P m y) (h : fullN c N P m y = fullN c N P m x)
include hx hy h

theorem stops (ha : a ∈ callers c) : stopStep c y P m a = stopStep c x P m a := by
  rw [← steps_len hx ha, ← steps_len hy ha, (same_data hx hy h a ha).code]

/-- The steps of the two maps. -/
theorem moves (ha : a ∈ callers c) {t : ℕ} (ht : t < stopStep c x P m a) :
    ∃ e e', (mosaicTrace x a)[t]? = some e ∧ (mosaicTrace y a)[t]? = some e' ∧ e'.step = e.step := by
  obtain ⟨d, hd⟩ := caller_some hx ha
  obtain ⟨d', hd'⟩ := caller_some hy ha
  have ht' : t < stopStep c y P m a := by rwa [stops hx hy h ha]
  have he : (mosaicTrace x a)[t]? = some _ := List.getElem?_eq_getElem (ht.trans_le (One.stop_le hx a))
  have he' : (mosaicTrace y a)[t]? = some _ := List.getElem?_eq_getElem (ht'.trans_le (One.stop_le hy a))
  refine ⟨_, _, he, he', ?_⟩
  have h1 := congrArg (fun o : P1302.CallerCode => o.steps[t]?) (same_data hx hy h a ha).code
  rw [code_some hd, code_some hd', P1598.code_steps hd, P1598.code_steps hd', ite_eq_left ht, ite_eq_left ht', he, he'] at h1
  simp only [Option.map_some, Option.some.injEq] at h1
  exact congrArg Prod.fst h1

theorem born {b : S12.Address} (hb : b ∈ callers c) (h1 : b ≠ []) (h2 : b ≠ [0]) : childStep y b = childStep x b := by
  have e1 := (same_data hx hy h b hb).steps
  have e2 := (same_data hx hy h _ (P1596.drop_mem hb h1 h2)).steps
  obtain ⟨l, hl⟩ := (good_half hx).kid b hb h1 h2
  obtain ⟨l', hl'⟩ := (good_half hy).kid b hb h1 h2
  obtain ⟨s, hs⟩ := P1596.child_of h1 h2
  rw [hs] at e1 hl hl' ⊢
  rw [P1596.stepAddr_child, P1596.stepAddr_child, e2, hl, hl'] at e1
  rw [hl, hl']
  simpa using e1

omit hx hy in
theorem runs_eq : centralRuns y = centralRuns x := congrArg (fun q : H22.FullCode => q.1.1) h

omit hx hy in
theorem blue_eq : palmBlue y = palmBlue x := by
  rw [← P1598.central_length y, runs_eq h, P1598.central_length]

theorem size_eq (ha : a ∈ callers c) {d d'} (hd : mosaicCaller x a = some d) (hd' : mosaicCaller y a = some d') :
    d'.disk.filling.1 = d.disk.filling.1 := by
  have h1 := congrArg P1302.CallerCode.size (same_data hx hy h a ha).code
  rwa [code_some hd, code_some hd'] at h1

theorem red_eq (h0 : [0] ∈ callers c) : palmRed y = palmRed x := by
  obtain ⟨d, hd⟩ := caller_some hx h0
  obtain ⟨d', hd'⟩ := caller_some hy h0
  have h1 := size_eq hx hy h h0 hd hd'
  obtain ⟨p, hp, -, r⟩ := P1984.root_callers hd
  obtain ⟨p', hp', -, r'⟩ := P1984.root_callers hd'
  cases hd.symm.trans r
  cases hd'.symm.trans r'
  rw [← (P874.central_split x hp).2.2.1, ← (P874.central_split y hp').2.2.1]
  exact h1

omit hy h in
/-- The rim of a birth. -/
theorem rim (ha : a ∈ callers c) {d} (hd : mosaicCaller x a = some d) (hf : d.fresh = true) :
    0 < d.originalRim.length ∧ d.originalRim.Nodup := by
  refine ⟨?_, ?_⟩
  · rw [One.fresh_rim hd hf, P656.boundary_length]; exact size_pos hx ha hd
  · obtain ⟨D, b, rfl⟩ := P1920.fresh_form hd hf
    exact (P1921.kin_fresh D (P1647.mosaic_valid hd).1 b).nodup

theorem same_kin (hb : 0 < palmBlue x) (hA : P1920.Aimed c x) : Kin c x y (stopStep c x P m) (seen c N x) where
  left := good_half hx
  right := good_half hy
  bx := hb
  blue := blue_eq h
  red := red_eq hx hy h (good_iff.1 hx).2.2.2
  par := fun _ hb h1 h2 => child_reads hx hb h1 h2
  born := fun _ hb h1 h2 => born hx hy h hb h1 h2
  low := fun b hb h1 h2 l hl => P1597.entered_lt (P1596.mem_entered.2 ⟨b, hb, ⟨h1, h2, rfl⟩, hl⟩)
  step := fun a ha t ht => by
    obtain ⟨e, e', h1, h2, h3⟩ := moves hx hy h ha ht
    exact ⟨e, e', h1, h2, h3 ▸ P1984.alike_self _, fun _ => by rw [h3]⟩
  full := fun a ha d hd => by rw [P656.boundary_length]; exact size_pos hx ha hd
  src := fun a hr d d' hd hd' hf hf' => by
    have ha := P1920.reads_mem hr
    have hm : (a, 0) ∈ c.key.marks := by
      have := P1920.birth_mark hx.1 hr
      rwa [(birth_iff hx ha).1 ((P1920.freshAt_eq hd).trans hf)] at this
    have h1 := congrArg P1302.CallerCode.source (same_data hx hy h a ha).code
    rw [code_some hd, code_some hd'] at h1
    simpa [P1302.codeOf, hm, hf, hf'] using h1
  idx := fun a hr d d' hd hd' hf hf' _ j hj => by
    have ha := P1920.reads_mem hr
    obtain ⟨g1, g2⟩ := (same_data hx hy h a ha).pool ((P1920.freshAt_eq hd).trans hf)
    obtain ⟨r1, r2⟩ := rim hx ha hd hf
    obtain ⟨r1', r2'⟩ := rim hy ha hd' hf'
    rw [P1984.slotNo_eq r1 r2, P1984.slotNo_eq r1' r2']
    unfold poolOf at g2
    rw [hd, hd', g1] at g2
    have g3 := congrArg (·[j]?) g2
    simpa [P1920.slotsOf, List.getElem?_map, List.getElem?_range hj] using g3
  few := fun a ha hu j hj => One.index_shown ha (hu.imp_right Ne.symm) hj
  aim := hA

/-! Places. -/
theorem desig_one {i l : ℕ} (hl : designatedStep x P (mosaicRequests c.key.requests) m a i = some l) :
    designatedStep y P (mosaicRequests c.key.requests) m a i = some l := by
  obtain ⟨r, ε, f, hi, hj, rfl, -, h2⟩ := P1984.desig_of ⟨l, hl⟩
  have ha : r.address ∈ callers c := One.request_caller hi
  obtain ⟨e, -, h3, -⟩ := P1983.jump_of hi hj hl
  have hs := One.last_stop (x := x) (P := P) (m := m) hi
  obtain ⟨-, -, -, h4, -⟩ := P1983.jump_of hi hj hl
  rw [h4] at hs
  rw [h2] at hl ⊢
  refine jumps_prefix (N := stopStep c x P m r.address) (fun t ht => ?_) (by omega) hl
  obtain ⟨e, e', j1, j2, j3⟩ := moves hx hy h ha ht
  exact ⟨_, _, by rw [List.getElem?_map, j1]; rfl, by rw [List.getElem?_map, j2]; rfl, by dsimp only; rw [j3]⟩

theorem desig (i : ℕ) : designatedStep y P (mosaicRequests c.key.requests) m a i =
    designatedStep x P (mosaicRequests c.key.requests) m a i := by
  cases h1 : designatedStep x P (mosaicRequests c.key.requests) m a i with
  | some l => exact desig_one hx hy h h1
  | none =>
    cases h2 : designatedStep y P (mosaicRequests c.key.requests) m a i with
    | none => rfl
    | some l => rw [desig_one hy hx h.symm h2] at h1; cases h1

theorem time {t : MosaicTime} (ht : t ≠ .stop) : requestStep y P (mosaicRequests c.key.requests) m a t =
    requestStep x P (mosaicRequests c.key.requests) m a t := by
  cases t with
  | stop => exact absurd rfl ht
  | beforeJump i => simp only [requestStep, desig hx hy h i]
  | afterJump i => simp only [requestStep, desig hx hy h i]
  | _ => rfl

/-- **The pieces lie at the same places.** -/
theorem places {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests c.key.requests)[i]? = some r) :
    (readMosaicPiece y P (mosaicRequests c.key.requests) m i r).first = (readMosaicPiece x P (mosaicRequests c.key.requests) m i r).first ∧
    (readMosaicPiece y P (mosaicRequests c.key.requests) m i r).last = (readMosaicPiece x P (mosaicRequests c.key.requests) m i r).last ∧
    (readMosaicPiece y P (mosaicRequests c.key.requests) m i r).outerStart = (readMosaicPiece x P (mosaicRequests c.key.requests) m i r).outerStart ∧
    (readMosaicPiece y P (mosaicRequests c.key.requests) m i r).outerStop = (readMosaicPiece x P (mosaicRequests c.key.requests) m i r).outerStop := by
  have hv := (adm_of hx.1.1).valid i r hi
  have ha := One.request_caller hi
  have hlast := One.last_stop (x := x) (P := P) (m := m) hi
  have jump : ∀ f ε, (∀ z : PalmSample, designatedStep z P (mosaicRequests c.key.requests) m r.address i =
      (mosaicJumpIndices z r.address P ε f)[m.2[i]?.getD 0]?) → r.isJump = true →
      (∃ l e, mosaicJump x r.address P ε f (m.2[i]?.getD 0) = some (l, e)) →
      ∃ l e e', mosaicJump x r.address P ε f (m.2[i]?.getD 0) = some (l, e) ∧ mosaicJump y r.address P ε f (m.2[i]?.getD 0) = some (l, e') ∧
        e'.step = e.step := by
    rintro f ε hf hj ⟨l, e, hl⟩
    obtain ⟨l', k1, k2⟩ := Option.bind_eq_some_iff.1 hl
    obtain ⟨e₀, k3, k4⟩ := Option.bind_eq_some_iff.1 k2
    cases k4
    have q1 := (hf x).trans k1
    obtain ⟨e₁, q3, q4, -⟩ := P1983.index_kind ((hf y).symm.trans (desig_one hx hy h q1))
    obtain ⟨_, -, -, q5, -⟩ := P1983.jump_of hi hj q1
    obtain ⟨e₂, e₃, j1, j2, j3⟩ := moves hx hy h ha (t := l) (by omega)
    cases k3.symm.trans j1
    cases q3.symm.trans j2
    exact ⟨l, _, _, hl, q4, j3⟩
  cases r with
  | fresh a => exact ⟨rfl, rfl, rfl, rfl⟩
  | central t u =>
    have hb := blue_eq h
    refine ⟨rfl, rfl, ?_, ?_⟩ <;> simp only [readMosaicPiece, hb]
  | sweep a t u => exact ⟨time hx hy h hv.2.2.2.1.2.1, time hx hy h hv.2.2.2.2.1.2.1, rfl, rfl⟩
  | terminal a t => exact ⟨time hx hy h hv.2.2.2.1.2.1, time hx hy h hv.2.2.2.1.2.1, rfl, rfl⟩
  | bridge a ε =>
    have key := jump false ε (fun z => by simp [designatedStep, hi, MosaicRequest.address]) rfl
    simp only [MosaicRequest.address] at key
    cases hj : mosaicJump x a P ε false (m.2[i]?.getD 0) with
    | none => simp [readMosaicPiece, MosaicRequest.address, hj, MosaicPiece.Valid] at hv
    | some je =>
      obtain ⟨l, e, e', h1, h2, h3⟩ := key ⟨_, _, hj⟩
      simp only [readMosaicPiece, MosaicRequest.address, h1, h2, h3, and_self]
  | face a ε =>
    have key := jump true ε (fun z => by simp [designatedStep, hi, MosaicRequest.address]) rfl
    simp only [MosaicRequest.address] at key
    cases hj : mosaicJump x a P ε true (m.2[i]?.getD 0) with
    | none => simp [readMosaicPiece, MosaicRequest.address, hj, MosaicPiece.Valid] at hv
    | some je =>
      obtain ⟨l, e, e', h1, h2, h3⟩ := key ⟨_, _, hj⟩
      simp only [readMosaicPiece, MosaicRequest.address, h1, h2, h3, and_self]
  | chunk a ε t u =>
    have key := jump true ε (fun z => by simp [designatedStep, hi, MosaicRequest.address]) rfl
    simp only [MosaicRequest.address] at key
    cases hj : mosaicJump x a P ε true (m.2[i]?.getD 0) with
    | none => simp [readMosaicPiece, MosaicRequest.address, hj, MosaicPiece.Valid] at hv
    | some je =>
      obtain ⟨l, e, e', h1, h2, h3⟩ := key ⟨_, _, hj⟩
      simp only [readMosaicPiece, MosaicRequest.address, h1, h2, h3, and_self]
end

/-- **Two charts with the same data make the same steps.** -/
theorem Gap3_of : CriticalFK.P2119.Gap3 := by
  intro c hc hs P hP m N x y hx hy h
  have gx := good_iff.2 ⟨hx.1, hs⟩
  have gy := good_iff.2 ⟨hy.1, hs⟩
  have h' : fullN c N P m y = fullN c N P m x := congrArg Prod.fst h
  exact {
    kin := same_kin gx gy h' hx.2.2.2.2.1 hx.2.2.1
    runs := runs_eq h'
    coin := congrArg Prod.snd h
    same := fun a ha t ht e e' he he' => by
      obtain ⟨e₁, e₂, h1, h2, h3⟩ := moves gx gy h' ha ht
      cases he.symm.trans h1
      cases he'.symm.trans h2
      exact h3
    stop := fun a ha => stops gx gy h' ha
    place := fun i r hi => places gx gy h' hi }

end CriticalFK.P2156
#print axioms CriticalFK.P2156.Gap3_of
