import CriticalFK.H22Plan
import CriticalFK.P1598Env2

/-! P1921: the steps of the callers of a whole chart. The clauses `Closed` and `NoGap` do the work which `LiveSweeps` does in
P1597: every step before the stop lies in one sweep or at a designated jump, and the jumps are the entered steps. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1921
open I01 P1302 P1598 S03 P873 P872 P865

/-- What is used of a whole chart. -/
structure St (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) : Prop where
  real : c.Realized x P m
  link : P1300.Linked (rq c)
  nogap : P1300.NoGap (finiteMosaicPieces x P c.key.requests m)
  closed : P1751.Closed c P m x

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

theorem st_of (h : H22.Whole c P m x) : St c P m x := ⟨h.1, h.2.1.2.1, h.2.1.2.2.1, h.2.2.1⟩

namespace St
variable (G : St c P m x)
include G

theorem adm : P865.Adm x P (rq c) m := adm_of G.real.1

theorem term {a : S12.Address} (h : a ∈ callers c) : ∃ (j : ℕ) (t : MosaicTime), (rq c)[j]? = some (MosaicRequest.terminal a t) := by
  obtain ⟨t, ht⟩ := G.closed.1 a h
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 ht
  exact ⟨j, t, hj⟩

theorem caller {a : S12.Address} (h : a ∈ callers c) : ∃ d, mosaicCaller x a = some d := by
  obtain ⟨j, t, hj⟩ := G.term h
  exact caller_of (G.adm.valid j _ hj) (by rintro ⟨_, _, h⟩; cases h)

/-- An entered step and the terminal of its child. -/
theorem entered_data {a : S12.Address} {l : ℕ} (hl : l ∈ entered c x a) :
    ∃ (s : ℕ) (e : PeelEvent (ST1.representative x.2.1.1.1)) (d ca : FanCaller (ST1.representative x.2.1.1.1)) (j : ℕ) (t : MosaicTime), child a s ∈ callers c ∧ childStep x (child a s) = some l ∧ (mosaicTrace x a)[l]? = some e ∧
      mosaicCaller x (child a s) = some d ∧ d.disk = e.child ∧ mosaicCaller x a = some ca ∧
      (rq c)[j]? = some (MosaicRequest.terminal (child a s) t) := by
  obtain ⟨b, hb, ⟨h1, h2, rfl⟩, h3⟩ := P1596.mem_entered.1 hl
  obtain ⟨s, hs⟩ := P1596.child_of h1 h2
  obtain ⟨d, hd⟩ := G.caller hb
  obtain ⟨j, t, hj⟩ := G.term hb
  rw [hs] at hb h3 hd hj
  obtain ⟨l', e, h4, h5, h6⟩ := P1597.childStep_child hd
  rw [h3] at h4
  cases h4
  obtain ⟨ca, hca⟩ := P1118.caller_of_trace h5
  exact ⟨s, e, d, ca, j, t, hb, h3, h5, hd, h6, hca, hj⟩

/-- The disk of an entered step meets no other piece of the parent. -/
theorem excluded {a : S12.Address} {l : ℕ} (hl : l ∈ entered c x a) {e} (he : (mosaicTrace x a)[l]? = some e) {i r}
    (hi : (rq c)[i]? = some r) (hr : r.address = a) (h : range e.child.dart ⊆ (pc c x P m i r).ownedDarts) : False := by
  obtain ⟨s, e', d, ca, j, t, -, -, h1, h2, h3, -, hj⟩ := G.entered_data hl
  rw [he] at h1
  cases h1
  have hne : j ≠ i := by
    rintro rfl
    rw [hj] at hi
    cases hi
    exact P1597.under_child_ne (.refl) hr
  obtain ⟨d', -, ⟨q, hq⟩, hs⟩ := G.adm.darts hj
  have h4 := hs hq
  rw [nameDarts_eq h2, h3] at h4
  exact disjoint_left.1 (G.adm.apart j _ i _ hj hi hne).1 hq (h h4)

theorem sweep_free {a : S12.Address} {l : ℕ} (hl : l ∈ entered c x a) {j t u} (hj : (rq c)[j]? = some (MosaicRequest.sweep a t u))
    (h1 : (pc c x P m j (.sweep a t u)).first ≤ l) : (pc c x P m j (.sweep a t u)).last ≤ l := by
  by_contra h2
  rw [not_le] at h2
  obtain ⟨s, e, d, ca, -, -, -, -, he, -⟩ := G.entered_data hl
  refine G.excluded hl he hj rfl fun d hd => ⟨e, ?_, hd⟩
  set p := pc c x P m j (.sweep a t u) with hp
  refine List.mem_of_getElem? (i := l - p.first) ?_
  change (((mosaicTrace x a).drop p.first).take (p.last - p.first))[l - p.first]? = _
  rw [List.getElem?_take, List.getElem?_drop, ite_eq_left (by omega), Nat.add_sub_cancel' h1, he]

theorem terminal_free {a : S12.Address} {l : ℕ} (hl : l ∈ entered c x a) {j t} (hj : (rq c)[j]? = some (MosaicRequest.terminal a t)) :
    l < (pc c x P m j (.terminal a t)).first := by
  by_contra h
  rw [not_lt] at h
  obtain ⟨s, e, d, ca, -, -, -, -, he, -, -, hca, -⟩ := G.entered_data hl
  obtain ⟨y, hy, -⟩ := G.adm.alive j a t hj
  have hy' : mosaicState x a (pc c x P m j (.terminal a t)).first = some y := hy
  have ho : (pc c x P m j (.terminal a t)).ownedDarts = range y.disk.dart := by
    unfold MosaicPiece.ownedDarts; rw [pc_request]; simp only [pc, hy]; rfl
  refine G.excluded hl he hj rfl ?_
  rw [ho]
  intro d hd
  obtain ⟨z', hz', h5⟩ := at_sub _ (child_at hca he hd)
  exact (state_anti hca h hy' hz').2 h5

theorem stop_terminal {j a t} (hj : (rq c)[j]? = some (MosaicRequest.terminal a t)) :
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
      have hs := G.adm.separate i _ j _ hi hj hij
      unfold MosaicPiece.Separate at hs
      rw [pc_request, pc_request] at hs
      cases r with
      | fresh b => exact Nat.zero_le _
      | central t u => exact Nat.zero_le _
      | terminal b t' => exact absurd ha hs
      | sweep | bridge | face | chunk => exact hs ha
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp h
      exact G.terminal_free hl hj
  · have h := last_le_stop (c := c) (pc_mem (x := x) (P := P) (m := m) hj)
    rw [pc_request] at h
    exact h

theorem last_le {i r} (hi : (rq c)[i]? = some r) (hr : ∀ t u, r ≠ .central t u) :
    (pc c x P m i r).last ≤ (mosaicTrace x r.address).length := by
  by_cases hf : ∃ a, r = .fresh a
  · obtain ⟨a, rfl⟩ := hf; exact Nat.zero_le _
  · exact P1404.last_le G.adm hi ⟨by rintro ⟨t, u, h⟩; exact hr t u h, fun a h => hf ⟨a, h⟩⟩

theorem stop_le {a : S12.Address} (ha : a ∈ callers c) : stopStep c x P m a ≤ (mosaicTrace x a).length := by
  obtain ⟨j, t, hj⟩ := G.term ha
  rw [G.stop_terminal hj]
  exact G.last_le hj (by simp)

theorem seen_eq {a : S12.Address} (ha : a ∈ callers c) : seenSteps c x P m a = stopStep c x P m a := min_eq_left (G.stop_le ha)

theorem step_get {a : S12.Address} (ha : a ∈ callers c) {t : ℕ} (ht : t < stopStep c x P m a) :
    ∃ e, (mosaicTrace x a)[t]? = some e := ⟨_, List.getElem?_eq_getElem (lt_of_lt_of_le ht (G.stop_le ha))⟩

theorem sweep_data (i : Fin c.key.schema.sweeps) : (sw c x P m i).first < (sw c x P m i).last ∧
    (sw c x P m i).last ≤ stopStep c x P m (sR c i).address ∧
    (sweepItems c x P m i).length = (sw c x P m i).last - (sw c x P m i).first ∧ (sR c i).address ∈ callers c := by
  have hs : (sw c x P m i).request.isSweep = true := by rw [sw_request]; exact (s_spec i).2.1
  have h := sweep_facts G.real.1 (sw_mem i) hs
  have h2 := last_le_stop (sw_mem (x := x) (P := P) (m := m) i)
  have h3 := address_caller (sw_mem (x := x) (P := P) (m := m) i)
  rw [sw_request] at h2 h3
  exact ⟨h.1, h2, by rw [actual_length i.isLt]; exact h.2.1, h3⟩

theorem not_entered {a : S12.Address} {t : ℕ} {i : Fin c.key.schema.sweeps} (h : InSweep c x P m a t i) :
    t ∉ entered c x a := by
  obtain ⟨h1, h2, h3⟩ := h
  intro ht
  have hi := (s_spec i).1
  have hs := (s_spec i).2.1
  have e : ∃ t u, sR c i = .sweep a t u := by
    generalize sR c i = r at h1 hs
    cases r <;> simp [MosaicRequest.isSweep] at hs
    cases h1; exact ⟨_, _, rfl⟩
  obtain ⟨t', u, e⟩ := e
  unfold sw at h2 h3
  rw [e] at hi h2 h3
  exact absurd (G.sweep_free ht hi h2) (not_le.2 h3)

theorem sweep_item {a : S12.Address} {t : ℕ} {i : Fin c.key.schema.sweeps} (h : InSweep c x P m a t i) :
    (sweepItems c x P m i)[t - (sw c x P m i).first]? = some (stepAt c x a t) := by
  have hne := G.not_entered h
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨-, j, b, u, v, h4, h5⟩ := P1118.sweep_piece (sw_get (x := x) (P := P) (m := m) i)
  have hb : b = a := by
    rw [sw_request] at h4; rw [← h1, h4]; rfl
  subst hb
  have h6 : (sw c x P m i).events = ((mosaicTrace x b).drop (sw c x P m i).first).take ((sw c x P m i).last - (sw c x P m i).first) := by
    rw [h5]; rfl
  have h7 : t < (mosaicTrace x b).length :=
    lt_of_lt_of_le h3 ((G.sweep_data i).2.1.trans (h1 ▸ G.stop_le (G.sweep_data i).2.2.2))
  have h8 : sweepItems c x P m i = (sw c x P m i).events.map evItem := by
    simp only [sweepItems]; rw [sw_get]; rfl
  rw [h8, h6, List.getElem?_map, List.getElem?_take, ite_eq_left (by omega), List.getElem?_drop,
    Nat.add_sub_cancel' h2, List.getElem?_eq_getElem h7, stepAt_eq (List.getElem?_eq_getElem h7)]
  simp [evItem, codeItem, hne]

theorem jump_data {i r} (hi : (rq c)[i]? = some r) (hj : r.isJump = true) :
    ∃ e, (pc c x P m i r).events = [e] ∧ (mosaicTrace x r.address)[(pc c x P m i r).first]? = some e ∧
      (pc c x P m i r).last = (pc c x P m i r).first + 1 ∧ (pc c x P m i r).last ≤ stopStep c x P m r.address ∧
      r.address ∈ callers c := by
  obtain ⟨e, h1, h2, h3, -⟩ := jump_facts G.real.1 (pc_mem hi) (by rw [pc_request]; exact hj)
  have h4 := last_le_stop (pc_mem (x := x) (P := P) (m := m) hi)
  have h5 := address_caller (pc_mem (x := x) (P := P) (m := m) hi)
  rw [pc_request] at h3 h4 h5
  exact ⟨e, h1, h3, h2, h4, h5⟩

theorem jump_entered {a : S12.Address} {t : ℕ} (h : AtJump c x P m a t) : t ∈ entered c x a := by
  obtain ⟨i, r, hi, hj, rfl, rfl⟩ := h
  have := G.closed.2 _ (pc_mem hi) (by rw [pc_request]; exact hj)
  rwa [pc_request] at this

/-- **Nothing is forgotten.** -/
theorem covered_below {a : S12.Address} : ∀ (n : ℕ) {i r}, (rq c)[i]? = some r → r.address = a → (pc c x P m i r).first = n →
    ∀ t < n, (∃ i, InSweep c x P m a t i) ∨ AtJump c x P m a t := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i r hi ha hn t ht
    obtain ⟨p, hp, h1, h2, h3⟩ := G.nogap _ (pc_mem hi) (by rw [hn]; omega)
    obtain ⟨j, s, hj, rfl, hs⟩ := mem_pc hp
    rw [hs, pc_request, ha] at h1
    rw [hs] at h2
    rw [hn] at h3
    rcases h2 with h2 | h2
    · obtain ⟨k, hk⟩ : ∃ k : Fin c.key.schema.sweeps, sw c x P m k = pc c x P m j s := by
        have e1 := P865.sweep_value (x := x) (P := P) (m := m) hj h2
        have h4 := (List.getElem?_eq_some_iff.1 e1).1
        rw [sweep_number c x P m] at h4
        exact ⟨⟨_, h4⟩, Option.some.inj ((sw_get (x := x) (P := P) (m := m) ⟨_, h4⟩).symm.trans e1)⟩
      have h5 := (G.sweep_data k).1
      rw [hk] at h5
      by_cases h6 : (pc c x P m j s).first ≤ t
      · refine .inl ⟨k, ?_, by rw [hk]; exact ⟨h6, by omega⟩⟩
        rw [← sw_request (x := x) (P := P) (m := m), hk, hs]; exact h1
      · exact ih _ (by omega) hj h1 rfl t (by omega)
    · obtain ⟨e, -, -, h5, -⟩ := G.jump_data hj h2
      by_cases h6 : (pc c x P m j s).first ≤ t
      · exact .inr ⟨j, s, hj, h2, h1, by omega⟩
      · exact ih _ (by omega) hj h1 rfl t (by omega)

theorem covered {a : S12.Address} (ha : a ∈ callers c) {t : ℕ} (ht : t < stopStep c x P m a) :
    (∃ i, InSweep c x P m a t i) ∨ t ∈ entered c x a := by
  obtain ⟨j, u, hj⟩ := G.term ha
  rw [G.stop_terminal hj] at ht
  exact (G.covered_below _ hj rfl rfl t ht).imp_right G.jump_entered

theorem entered_iff {a : S12.Address} (ha : a ∈ callers c) {t : ℕ} : t ∈ entered c x a ↔ AtJump c x P m a t := by
  refine ⟨fun h => ?_, G.jump_entered⟩
  obtain ⟨j, u, hj⟩ := G.term ha
  have ht : t < stopStep c x P m a := P1597.entered_lt h
  rw [G.stop_terminal hj] at ht
  exact (G.covered_below _ hj rfl rfl t ht).resolve_left fun ⟨i, hi⟩ => G.not_entered hi h

/-- No two sweeps meet. -/
theorem sweep_unique {a : S12.Address} {t : ℕ} {i j : Fin c.key.schema.sweeps} (hi : InSweep c x P m a t i)
    (hj : InSweep c x P m a t j) : i = j := by
  by_contra hne
  have hij : sI c i ≠ sI c j := fun h => hne (Fin.ext ((s_spec i).2.2.1.symm.trans (h ▸ (s_spec j).2.2.1)))
  have := sweeps_apart (p := sw c x P m i) (q := sw c x P m j) (by rw [sw_request]; exact (s_spec i).2.1)
    (by rw [sw_request]; exact (s_spec j).2.1) (G.adm.separate _ _ _ _ (s_spec i).1 (s_spec j).1 hij)
    (by rw [sw_request, sw_request, hi.1, hj.1])
  obtain ⟨-, h1, h2⟩ := hi
  obtain ⟨-, h3, h4⟩ := hj
  omega

end St
end CriticalFK.P1921
