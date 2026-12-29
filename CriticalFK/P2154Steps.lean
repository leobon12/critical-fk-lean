import CriticalFK.P2119Plan

/-! P2154. The steps of the callers of a realized chart of a code which is `P2119.Shut`: lemmas of P1921 without the clause `Closed` on the designated
jumps (copies with `P2119.Good`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2154
open I01 S08 S03 P799 P873 P872 P865 P1893 P1984
open P1302 (callers childStep readsTarget entered stopStep last_le_stop address_caller jump_facts)
open P1598 (rq pc Item birth_data caller_unique pc_mem pc_get pc_request mem_pc restOf termDisk code_rest state_exists start_pointed)
open P1980 (mapF lab)
open P1921 (ent Kin trace_eq kin_fresh kin_detached disk_inj)
open P2119 (Good seen)

variable {N : ℕ} {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x y : PalmSample} {a a' b : S12.Address}

theorem adm (G : Good c P m x) : P865.Adm x P (rq c) m := adm_of G.1.1

theorem term (G : Good c P m x) {a : S12.Address} (h : a ∈ callers c) : ∃ (j : ℕ) (t : MosaicTime), (rq c)[j]? = some (MosaicRequest.terminal a t) := by
  obtain ⟨t, ht⟩ := G.2.2.1.1 a h
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 ht
  exact ⟨j, t, hj⟩

theorem caller (G : Good c P m x) {a : S12.Address} (h : a ∈ callers c) : ∃ d, mosaicCaller x a = some d := P2119.caller_some G h

theorem stop_le (G : Good c P m x) {a : S12.Address} (_ : a ∈ callers c) : stopStep c x P m a ≤ (mosaicTrace x a).length := P2119.One.stop_le G a

/-- An entered step and the terminal of its child. -/
theorem entered_data (G : Good c P m x) {a : S12.Address} {l : ℕ} (hl : l ∈ entered c x a) :
    ∃ (s : ℕ) (e : PeelEvent (ST1.representative x.2.1.1.1)) (d ca : FanCaller (ST1.representative x.2.1.1.1)) (j : ℕ) (t : MosaicTime), child a s ∈ callers c ∧ childStep x (child a s) = some l ∧ (mosaicTrace x a)[l]? = some e ∧
      mosaicCaller x (child a s) = some d ∧ d.disk = e.child ∧ mosaicCaller x a = some ca ∧
      (rq c)[j]? = some (MosaicRequest.terminal (child a s) t) := by
  obtain ⟨b, hb, ⟨h1, h2, rfl⟩, h3⟩ := P1596.mem_entered.1 hl
  obtain ⟨s, hs⟩ := P1596.child_of h1 h2
  obtain ⟨d, hd⟩ := (caller G) hb
  obtain ⟨j, t, hj⟩ := (term G) hb
  rw [hs] at hb h3 hd hj
  obtain ⟨l', e, h4, h5, h6⟩ := P1597.childStep_child hd
  rw [h3] at h4
  cases h4
  obtain ⟨ca, hca⟩ := P1118.caller_of_trace h5
  exact ⟨s, e, d, ca, j, t, hb, h3, h5, hd, h6, hca, hj⟩

/-- The disk of an entered step meets no other piece of the parent. -/
theorem excluded (G : Good c P m x) {a : S12.Address} {l : ℕ} (hl : l ∈ entered c x a) {e} (he : (mosaicTrace x a)[l]? = some e) {i r}
    (hi : (rq c)[i]? = some r) (hr : r.address = a) (h : range e.child.dart ⊆ (pc c x P m i r).ownedDarts) : False := by
  obtain ⟨s, e', d, ca, j, t, -, -, h1, h2, h3, -, hj⟩ := (entered_data G) hl
  rw [he] at h1
  cases h1
  have hne : j ≠ i := by
    rintro rfl
    rw [hj] at hi
    cases hi
    exact P1597.under_child_ne (.refl) hr
  obtain ⟨d', -, ⟨q, hq⟩, hs⟩ := (adm G).darts hj
  have h4 := hs hq
  rw [nameDarts_eq h2, h3] at h4
  exact disjoint_left.1 ((adm G).apart j _ i _ hj hi hne).1 hq (h h4)

theorem sweep_free (G : Good c P m x) {a : S12.Address} {l : ℕ} (hl : l ∈ entered c x a) {j t u} (hj : (rq c)[j]? = some (MosaicRequest.sweep a t u))
    (h1 : (pc c x P m j (.sweep a t u)).first ≤ l) : (pc c x P m j (.sweep a t u)).last ≤ l := by
  by_contra h2
  rw [not_le] at h2
  obtain ⟨s, e, d, ca, -, -, -, -, he, -⟩ := (entered_data G) hl
  refine (excluded G) hl he hj rfl fun d hd => ⟨e, ?_, hd⟩
  set p := pc c x P m j (.sweep a t u) with hp
  refine List.mem_of_getElem? (i := l - p.first) ?_
  change (((mosaicTrace x a).drop p.first).take (p.last - p.first))[l - p.first]? = _
  rw [List.getElem?_take, List.getElem?_drop, ite_eq_left (by omega), Nat.add_sub_cancel' h1, he]

theorem terminal_free (G : Good c P m x) {a : S12.Address} {l : ℕ} (hl : l ∈ entered c x a) {j t} (hj : (rq c)[j]? = some (MosaicRequest.terminal a t)) :
    l < (pc c x P m j (.terminal a t)).first := by
  by_contra h
  rw [not_lt] at h
  obtain ⟨s, e, d, ca, -, -, -, -, he, -, -, hca, -⟩ := (entered_data G) hl
  obtain ⟨y, hy, -⟩ := (adm G).alive j a t hj
  have hy' : mosaicState x a (pc c x P m j (.terminal a t)).first = some y := hy
  have ho : (pc c x P m j (.terminal a t)).ownedDarts = range y.disk.dart := by
    unfold MosaicPiece.ownedDarts; rw [pc_request]; simp only [pc, hy]; rfl
  refine (excluded G) hl he hj rfl ?_
  rw [ho]
  intro d hd
  obtain ⟨z', hz', h5⟩ := at_sub _ (child_at hca he hd)
  exact (state_anti hca h hy' hz').2 h5

theorem stop_terminal (G : Good c P m x) {j a t} (hj : (rq c)[j]? = some (MosaicRequest.terminal a t)) :
    stopStep c x P m a = (pc c x P m j (.terminal a t)).first := by
  refine le_antisymm (P1597.foldr_max_le fun k hk => ?_) ?_
  · rcases List.mem_append.mp hk with h | h
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
      obtain ⟨hp, ha⟩ := List.mem_filter.mp hp
      rw [decide_eq_true_eq] at ha
      obtain ⟨i, r, hi, rfl, hr⟩ := mem_pc hp
      rw [hr] at ha
      by_cases hij : i = j
      · subst hij
        rw [hj] at hi
        cases hi
        exact le_rfl
      have hs := (adm G).separate i _ j _ hi hj hij
      unfold MosaicPiece.Separate at hs
      rw [pc_request, pc_request] at hs
      cases r with
      | fresh b => exact Nat.zero_le _
      | central t u => exact Nat.zero_le _
      | terminal b t' => exact absurd ha hs
      | sweep | bridge | face | chunk => exact hs ha
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp h
      exact (terminal_free G) hl hj
  · have h := last_le_stop (c := c) (pc_mem (x := x) (P := P) (m := m) hj)
    rw [pc_request] at h
    exact h

theorem jump_data (G : Good c P m x) {i r} (hi : (rq c)[i]? = some r) (hj : r.isJump = true) :
    ∃ e, (pc c x P m i r).events = [e] ∧ (mosaicTrace x r.address)[(pc c x P m i r).first]? = some e ∧
      (pc c x P m i r).last = (pc c x P m i r).first + 1 ∧ (pc c x P m i r).last ≤ stopStep c x P m r.address ∧
      r.address ∈ callers c := by
  obtain ⟨e, h1, h2, h3, -⟩ := jump_facts G.1.1 (pc_mem hi) (by rw [pc_request]; exact hj)
  have h4 := last_le_stop (pc_mem (x := x) (P := P) (m := m) hi)
  have h5 := address_caller (pc_mem (x := x) (P := P) (m := m) hi)
  rw [pc_request] at h3 h4 h5
  exact ⟨e, h1, h3, h2, h4, h5⟩

/-- The survivor of the code is the disk of the terminal. -/
theorem rest_terminal (G : Good c P m x) {q : ℕ} {a t} (hq : (rq c)[q]? = some (MosaicRequest.terminal a t)) :
    a ∈ callers c ∧ restOf c x P m a = termDisk c x P m q ∧ P1751.terminalAt c P m x q = some (termDisk c x P m q) := by
  have hmem := pc_mem (x := x) (P := P) (m := m) hq
  have ha : a ∈ callers c := by
    have := address_caller hmem
    rwa [pc_request] at this
  refine ⟨ha, ?_⟩
  obtain ⟨d, hd⟩ := (caller G) ha
  have hstop := (stop_terminal G) hq
  set L := stopStep c x P m a with hL
  have hLe : L ≤ (mosaicTrace x a).length := (stop_le G) ha
  obtain ⟨z, hz⟩ := state_exists hd hLe
  have h1 : (pc c x P m q (.terminal a t)).after = some z := by
    rw [← hz, hstop]; rfl
  have h2 : (pc c x P m q (.terminal a t)).last = L := by rw [hstop]; rfl
  obtain ⟨z', hz', hpos⟩ := (adm G).alive q a t hq
  have : z' = z := Option.some.inj (hz'.symm.trans h1)
  subst this
  have h3' : (pc c x P m q (.terminal a t)).terminalDisk = some (if L = 0 ∧ d.fresh = true then z'.disk else z'.pointedDisk).filling := by
    simp only [MosaicPiece.terminalDisk, MosaicPiece.terminalCell, h1, h2, pc_request, MosaicRequest.address, hd,
      Option.map_some, Option.getD_some]
  have h3 : termDisk c x P m q = (if L = 0 ∧ d.fresh = true then z'.disk else z'.pointedDisk).filling := by
    unfold termDisk
    rw [pc_get hq]
    simp only [Option.bind_some, h3', Option.getD_some]
  have h4 : restOf c x P m a = if L = 0 then d.disk.filling else z'.pointedDisk.filling := by
    unfold restOf
    rw [hd, Option.map_some, Option.getD_some, code_rest hd, min_eq_left hLe, hz]
    rfl
  refine ⟨?_, by unfold P1751.terminalAt; rw [pc_get hq, Option.bind_some, h3', h3]⟩
  rw [h3, h4]
  by_cases h0 : L = 0
  · rw [h0] at hz
    have hdz : z'.disk = d.disk := by
      have : mosaicState x a 0 = some ⟨d.disk, frameAt d.disk.boundary d.sourceIndex
        (d.disk.boundary.idxOf ((d.target x.2.1).getD d.active))⟩ := by simp [mosaicState, hd]
      rw [hz] at this
      rw [Option.some.inj this]
    rw [ite_eq_left h0]
    by_cases hf : d.fresh = true
    · rw [ite_eq_left ⟨h0, hf⟩, hdz]
    · rw [ite_eq_right (fun h => hf h.2)]
      exact (start_pointed hd (by simpa using hf) (hdz ▸ hpos) hz).symm
  · rw [ite_eq_right h0, ite_eq_right (fun h => h0 h.1)]

theorem birth_self (G : Good c P m x) {a : S12.Address} (ha : a ∈ callers c) {D b}
    (hd : mosaicCaller x a = some (freshCaller x.2.1 D b)) : poolBirth x a = a := by
  obtain ⟨h1, D', e, h2, h3, -⟩ := birth_data G.1 ha hd
  exact (caller_unique G.1 ha h1 hd h2 h3).symm

/-- What a caller is: a birth, or a bridge child which keeps the list. -/
theorem kind (G : Good c P m x) {a : S12.Address} (ha : a ∈ callers c) {d} (hd : mosaicCaller x a = some d) :
    (∃ D b, d = freshCaller x.2.1 D b) ∨ ∃ (s l : ℕ) (d' : FanCaller (ST1.representative x.2.1.1.1))
      (e : PeelEvent (ST1.representative x.2.1.1.1)) (sd : F14.Side) (j : ℕ), a = child a.dropLast s ∧ a ≠ [] ∧ a ≠ [0] ∧
      a.dropLast ∈ callers c ∧ mosaicCaller x a.dropLast = some d' ∧
      childStep x a = some l ∧ (mosaicTrace x a.dropLast)[l]? = some e ∧ e.step = .bridge sd j ∧ l < stopStep c x P m a.dropLast ∧
      d = ⟨e.child, d'.poolKey, d'.originalRim, d'.eligible.filter (· ∈ e.child.boundary), 0, false, false⟩ ∧
      d = detachedCaller x.2.1 d' e := by
  by_cases h1 : a = []
  · subst h1
    obtain ⟨pair, -, h⟩ := Option.bind_eq_some_iff.mp hd
    exact .inl ⟨_, _, (Option.some.inj h).symm⟩
  by_cases h2 : a = [0]
  · subst h2
    obtain ⟨pair, -, h⟩ := Option.bind_eq_some_iff.mp hd
    exact .inl ⟨_, _, (Option.some.inj h).symm⟩
  obtain ⟨s, hs⟩ := P1596.child_of h1 h2
  obtain ⟨d', l, e, h3, h4, h5, h6⟩ := P1596.child_exists (n := a.dropLast) (s := s) (by rw [← hs]; exact hd)
  rw [← hs] at h4
  have h7 := h6
  unfold detachedCaller at h7
  cases hst : e.step with
  | face => rw [hst] at h7; exact .inl ⟨_, _, h7⟩
  | bridge sd j =>
    rw [hst] at h7
    dsimp only at h7
    split_ifs at h7
    · exact .inl ⟨_, _, h7⟩
    · exact .inr ⟨s, l, d', e, sd, j, hs, h1, h2, P1596.drop_mem ha h1 h2, h3, h4, h5, hst,
        P1597.entered_lt (P1596.mem_entered.2 ⟨a, ha, ⟨h1, h2, rfl⟩, h4⟩), h7, h6⟩

theorem kin_of (G : Good c P m x) : ∀ (n : ℕ) {a : S12.Address}, a.length = n → a ∈ callers c → ∀ {d}, mosaicCaller x a = some d → Kin d := by
  intro n
  induction n with
  | zero =>
    intro a hl ha d hd
    rcases kind G ha hd with ⟨D, b, rfl⟩ | ⟨s, l, d', e, sd, j, -, h1, -⟩
    · exact kin_fresh _ (disk_inj hd) b
    · exact absurd (List.eq_nil_of_length_eq_zero hl) h1
  | succ n ih =>
    intro a hl ha d hd
    rcases kind G ha hd with ⟨D, b, rfl⟩ | ⟨s, l, d', e, sd, j, hs, h1, h2, h3, h4, h5, h6, h7, -, -, h9⟩
    · exact kin_fresh _ (disk_inj hd) b
    · have K := ih (by rw [List.length_dropLast]; omega) h3 h4
      have he : e ∈ callerTrace x.2.1 d' := by rw [← trace_eq h4]; exact List.mem_of_getElem? h6
      obtain ⟨z, hz, -⟩ := step_data h4 h6
      have h10 := kin_detached K he (P1648.old_child h4 hz h6 (P1648.old_run h4 K.old hz)) (by
        have := (child_at h4 h6).trans ((at_sub l).trans (st_sub h4 l))
        rwa [nameDarts_eq h4] at this)
      rw [h9]; exact h10

theorem ent_eq (G : Good c P m x) {a : S12.Address} (ha : a ∈ callers c) {d} (hd : mosaicCaller x a = some d) (j : ℕ) :
    ent x (poolBirth x a) j = ((d.targetAt x.2.1 j).map d.originalRim.idxOf).getD 0 := by
  obtain ⟨-, D, e, h1, h2, h3⟩ := birth_data G.1 ha hd
  have h4 : d.targetAt x.2.1 j = (freshCaller x.2.1 D e).targetAt x.2.1 j := by
    unfold FanCaller.targetAt; rw [h3, h2]; rfl
  rw [h4, h3, ent, h1]; rfl

theorem piece_desig (G : Good c P m x) {i : ℕ} {r : MosaicRequest} (hi : (rq c)[i]? = some r) (hj : r.isJump = true) :
    designatedStep x P (rq c) m r.address i = some (pc c x P m i r).first := by
  obtain ⟨e, h1, -⟩ := (jump_data G) hi hj
  have key : ∀ {a ε f l e}, mosaicJump x a P ε f (m.2[i]?.getD 0) = some (l, e) →
      (mosaicJumpIndices x a P ε f)[m.2[i]?.getD 0]? = some l := by
    intro a ε f l e h
    obtain ⟨l', h2, h3⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨e', -, h3⟩ := Option.bind_eq_some_iff.1 h3
    cases h3
    exact h2
  cases r <;> simp [MosaicRequest.isJump] at hj <;> simp only [pc, readMosaicPiece, MosaicRequest.address] at h1 ⊢ <;>
    split at h1 <;> first
      | (simp at h1; done)
      | (rename_i l e' h2; simp only [designatedStep, hi, ite_true, h2]; exact key h2)

end CriticalFK.P2154
