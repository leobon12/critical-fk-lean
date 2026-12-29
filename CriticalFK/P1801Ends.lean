import CriticalFK.P1801Assembly
import CriticalFK.P1800Read

/-! P1801: the ends of the interfaces of a code. The columns of `c.ports` stand for the ends; so an end at one realization has a partner at any other
one (`Match`), in the same interfaces, in the same order (`match_near`). For this every interface shows every label once (`OnceAll`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1801
open I01 P866
open P965 (allEnds entry endOf)
open P1800 (labels allLabels rowAt row labels_mem rows_same end_mem entry_some entry_of named_head idx_zero port_mem)

variable {c : FiniteChartCode} {s t q : BoundaryPort} {x x' : PalmSample} {P P' : ℝ} {m m' : MosaicMarks} {a a' b b' e e' v v' : ℕ}

/-- The ports of a code. -/
abbrev prts (c : FiniteChartCode) : List BoundaryPort := chartPorts c.key.requests true ++ chartPorts c.key.requests false
abbrev ends (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : List ℕ := allEnds (allLabels x P c.key.requests m)

/-- The same column of the port signature. -/
def Match (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (e : ℕ) (x' : PalmSample) (P' : ℝ) (m' : MosaicMarks) (e' : ℕ) : Prop :=
  ∃ k : ℕ, (ends c x P m)[k]? = some e ∧ (ends c x' P' m')[k]? = some e'

theorem Match.symm (h : Match c x P m e x' P' m' e') : Match c x' P' m' e' x P m e := let ⟨k, h1, h2⟩ := h; ⟨k, h2, h1⟩
theorem Match.left (h : Match c x P m e x' P' m' e') : e ∈ ends c x P m := let ⟨_, h1, _⟩ := h; List.mem_of_getElem? h1

section two
variable (hx : c.Realized x P m) (hx' : c.Realized x' P' m')
include hx hx'

theorem match_entry (hq : q ∈ prts c) (h : Match c x P m e x' P' m' e') :
    entry (allLabels x P c.key.requests m) (labels x P c.key.requests m q) e = entry (allLabels x' P' c.key.requests m') (labels x' P' c.key.requests m' q) e' := by
  obtain ⟨k, h1, h2⟩ := h
  have := congrArg (·[k]?) (rows_same hx hx' hq)
  simp only [rowAt, row, List.getElem?_map] at this
  rw [show (allEnds (allLabels x P c.key.requests m))[k]? = some e from h1, show (allEnds (allLabels x' P' c.key.requests m'))[k]? = some e' from h2] at this
  exact Option.some.inj this

theorem match_ex (hq : q ∈ prts c) (he : e ∈ ends c x P m) : ∃ e', Match c x P m e x' P' m' e' := by
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 he
  have hl := congrArg List.length (rows_same hx hx' hq)
  simp only [rowAt, row, List.length_map] at hl
  have h1 := (List.getElem?_eq_some_iff.1 hk).1
  exact ⟨_, k, hk, List.getElem?_eq_getElem (show k < (allEnds (allLabels x' P' c.key.requests m')).length from hl ▸ h1)⟩

theorem match_mem (hq : q ∈ prts c) (h : Match c x P m e x' P' m' e') (he : e ∈ labels x P c.key.requests m q) : e' ∈ labels x' P' c.key.requests m' q := by
  have h1 := match_entry hx hx' hq h
  rw [entry_of he h.left] at h1
  exact (List.mem_filter.1 (entry_some h1.symm).1).1
end two

/-- The named labels of one interface. -/
abbrev named (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (q : BoundaryPort) : List ℕ :=
  (labels x P c.key.requests m q).filter (· ∈ ends c x P m)

theorem last_filter {l : List ℕ} {p : ℕ → Bool} {z : ℕ} (h : l.getLast? = some z) (hz : p z = true) : (l.filter p).getLast? = some z := by
  obtain ⟨l', rfl⟩ := List.getLast?_eq_some_iff.1 h
  rw [List.filter_append, List.filter_cons_of_pos hz]; simp

theorem idx_last {l : List ℕ} (hl : l.Nodup) {z w : ℕ} (hz : l.getLast? = some z) (hw : w ∈ l) : l.idxOf w ≤ l.idxOf z ∧ (l.idxOf w = l.idxOf z → w = z) := by
  refine ⟨?_, fun h => (List.idxOf_inj hw).1 h⟩
  obtain ⟨l', rfl⟩ := List.getLast?_eq_some_iff.1 hz
  have h1 : z ∉ l' := fun h => (List.nodup_append.1 hl).2.2 z h z (by simp) rfl
  have h2 := List.idxOf_lt_length_iff.2 hw
  rw [List.idxOf_append_of_notMem h1, List.idxOf_cons_self]
  simp only [List.length_append, List.length_cons, List.length_nil] at h2
  omega

theorem ends_mem (hq : q ∈ prts c) {l : Bool} (h : endOf (labels x P c.key.requests m q) l = some e) : e ∈ ends c x P m ∧ e ∈ labels x P c.key.requests m q := by
  unfold endOf at h
  split_ifs at h
  · exact ⟨end_mem (labels_mem hq) (.inr h), List.mem_of_getLast? h⟩
  · exact ⟨end_mem (labels_mem hq) (.inl h), List.mem_of_mem_head? h⟩

/-- **Partners are the same ends.** -/
theorem match_end (hx : c.Realized x P m) (hx' : c.Realized x' P' m') (hq : q ∈ prts c) (hn : (labels x P c.key.requests m q).Nodup) (hn' : (labels x' P' c.key.requests m' q).Nodup)
    (h : Match c x P m e x' P' m' e') {l : Bool} (he : endOf (labels x P c.key.requests m q) l = some e) : endOf (labels x' P' c.key.requests m' q) l = some e' := by
  obtain ⟨h1, h2⟩ := ends_mem hq he
  have h3 := match_entry hx hx' hq h
  rw [entry_of h2 h1] at h3
  obtain ⟨h4, h5⟩ := entry_some h3.symm
  have h6 := (List.mem_filter.1 h4).1
  cases l with
  | false =>
    have h7 : (labels x P c.key.requests m q).head? = some e := he
    rw [(idx_zero (named_head (labels_mem hq) h7) (List.mem_filter.2 ⟨h2, by simpa using h1⟩)).2 rfl] at h5
    change (labels x' P' c.key.requests m' q).head? = some e'
    obtain ⟨y, l, hl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem h6)
    have h8 : (labels x' P' c.key.requests m' q).head? = some y := by rw [hl]; rfl
    rw [h8, (idx_zero (named_head (labels_mem hq) h8) h4).1 h5]
  | true =>
    have h7 : (labels x P c.key.requests m q).getLast? = some e := he
    change (labels x' P' c.key.requests m' q).getLast? = some e'
    obtain ⟨z', hz'⟩ : ∃ z', (labels x' P' c.key.requests m' q).getLast? = some z' := by
      cases hh : (labels x' P' c.key.requests m' q).getLast? with
      | none => rw [List.getLast?_eq_none_iff.1 hh] at h6; exact (List.not_mem_nil h6).elim
      | some z' => exact ⟨z', rfl⟩
    have g1 := end_mem (labels_mem (x := x') (P := P') (m := m') hq) (.inr hz')
    have g2 := List.mem_of_getLast? hz'
    obtain ⟨z, hz⟩ := match_ex hx' hx hq g1
    have g3 := match_mem hx' hx hq hz g2
    have g4 := match_entry hx' hx hq hz
    rw [entry_of g2 g1, entry_of g3 hz.symm.left] at g4
    have g4 := Option.some.inj g4
    have k1 := (idx_last (hn.filter _) (last_filter h7 (p := (· ∈ ends c x P m)) (by simpa using h1)) (w := z) (List.mem_filter.2 ⟨g3, by simpa using hz.symm.left⟩)).1
    have k2 := idx_last (hn'.filter _) (last_filter hz' (p := (· ∈ ends c x' P' m')) (by simpa using g1)) h4
    have h5' : (named c x' P' m' q).idxOf e' = (named c x P m q).idxOf e := h5
    have g4' : (named c x' P' m' q).idxOf z' = (named c x P m q).idxOf z := g4
    have k1' : (named c x P m q).idxOf z ≤ (named c x P m q).idxOf e := k1
    have k3 : (named c x' P' m' q).idxOf e' ≤ (named c x' P' m' q).idxOf z' := k2.1
    rw [hz', k2.2 (show (named c x' P' m' q).idxOf e' = (named c x' P' m' q).idxOf z' by omega)]

/-- The places among the named labels have the order of the positions. -/
theorem idx_order {S : List (ℕ × ℕ)} (hs : S.Pairwise fun u v => u.2 < v.2) (hn : (S.map Prod.fst).Nodup) (h1 : (e, a) ∈ S) (h2 : (v, b) ∈ S) :
    a < b ↔ (S.map Prod.fst).idxOf e < (S.map Prod.fst).idxOf v := by
  obtain ⟨i, hi, e1⟩ := List.mem_iff_getElem.1 h1
  obtain ⟨j, hj, e2⟩ := List.mem_iff_getElem.1 h2
  have k1 : (S.map Prod.fst).idxOf e = i := by
    have : (S.map Prod.fst)[i]'(by simpa using hi) = e := by simp [e1]
    rw [← this, hn.idxOf_getElem]
  have k2 : (S.map Prod.fst).idxOf v = j := by
    have : (S.map Prod.fst)[j]'(by simpa using hj) = v := by simp [e2]
    rw [← this, hn.idxOf_getElem]
  rw [k1, k2]
  have key := List.pairwise_iff_getElem.1 hs
  rcases lt_trichotomy i j with h | h | h
  · have := key i j hi hj h; rw [e1, e2] at this; exact iff_of_true this h
  · subst h; rw [e1] at e2; cases e2; simp
  · have := key j i hj hi h; rw [e1, e2] at this
    dsimp only at this; omega

theorem compare_idx {S : List (ℕ × ℕ)} (hs : S.Pairwise fun u v => u.2 < v.2) (hn : (S.map Prod.fst).Nodup) (h1 : (e, a) ∈ S) (h2 : (v, b) ∈ S)
    {E : List ℕ} (he : e ∈ E) (hv : v ∈ E) : compare a b = compare (((S.map Prod.fst).filter (· ∈ E)).idxOf e) (((S.map Prod.fst).filter (· ∈ E)).idxOf v) := by
  have e1 : (S.map Prod.fst).filter (· ∈ E) = (S.filter fun u => u.1 ∈ E).map Prod.fst := by rw [List.filter_map]; rfl
  rw [e1]
  have hs' : (S.filter fun u => u.1 ∈ E).Pairwise fun u v => u.2 < v.2 := hs.sublist List.filter_sublist
  have hn' : ((S.filter fun u => u.1 ∈ E).map Prod.fst).Nodup := by rw [← e1]; exact hn.filter _
  have m1 : (e, a) ∈ S.filter fun u => u.1 ∈ E := List.mem_filter.2 ⟨h1, by simpa using he⟩
  have m2 : (v, b) ∈ S.filter fun u => u.1 ∈ E := List.mem_filter.2 ⟨h2, by simpa using hv⟩
  have k1 := idx_order hs' hn' m1 m2
  have k2 := idx_order hs' hn' m2 m1
  rcases lt_trichotomy a b with h | h | h
  · rw [compare_lt_iff_lt.2 h, compare_lt_iff_lt.2 (k1.1 h)]
  · subst h
    have := k1.not.1 (lt_irrefl _); have := k2.not.1 (lt_irrefl _)
    rw [compare_eq_iff_eq.2 rfl, compare_eq_iff_eq.2 (by omega)]
  · rw [compare_gt_iff_gt.2 h, compare_gt_iff_gt.2 (k2.1 h)]

/-- Every interface shows every label once, and the positions of a source increase. -/
structure OnceAll (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : Prop where
  nodup : ∀ q ∈ prts c, (labels x P c.key.requests m q).Nodup
  sorted : ∀ q ∈ prts c, q.2.1 = true → (chartInterface x P c.key.requests m q).Pairwise fun u v => u.2 < v.2
  other : ∀ q, q ∉ prts c → chartInterface x P c.key.requests m q = []

theorem find_mem {S : List (ℕ × ℕ)} (hn : (S.map Prod.fst).Nodup) (h : (e, a) ∈ S) : (S.find? fun u => u.1 = e) = some (e, a) := by
  cases hf : S.find? fun u => u.1 = e with
  | none => exact absurd (List.find?_eq_none.1 hf _ h) (by simp)
  | some w =>
    have h1 := List.mem_of_find?_eq_some hf
    have h2 : w.1 = e := by simpa using List.find?_some hf
    rw [once hn h1 h h2]

/-- **Partners have the same class.** -/
theorem match_near (hx : c.Realized x P m) (hx' : c.Realized x' P' m') (H : OnceAll c x P m) (H' : OnceAll c x' P' m') (hs : s ∈ prts c) (ho : s.2.1 = true)
    (h : Match c x P m v x' P' m' v') (h1 : (v, a) ∈ chartInterface x P c.key.requests m s) (h2 : (v', a') ∈ chartInterface x' P' c.key.requests m' s) :
    Near c s x P m a x' P' m' a' := by
  intro r l
  by_cases hr : r ∈ prts c
  swap
  · simp only [endAt, H.other r hr, H'.other r hr]
    cases l <;> rfl
  unfold endAt
  cases he : endOf (labels x P c.key.requests m r) l with
  | none =>
    have he' : endOf (labels x' P' c.key.requests m' r) l = none := by
      cases h3 : endOf (labels x' P' c.key.requests m' r) l with
      | none => rfl
      | some e' =>
        obtain ⟨e, h4⟩ := match_ex hx' hx hr (ends_mem hr h3).1
        rw [match_end hx' hx hr (H'.nodup r hr) (H.nodup r hr) h4 h3] at he; cases he
    unfold labels at he he'
    rw [he, he']; rfl
  | some e =>
    obtain ⟨e', h4⟩ := match_ex hx hx' hr (ends_mem hr he).1
    have he' := match_end hx hx' hr (H.nodup r hr) (H'.nodup r hr) h4 he
    unfold labels at he he'
    rw [he, he', Option.bind_some, Option.bind_some]
    by_cases hm : e ∈ labels x P c.key.requests m s
    · have hm' := match_mem hx hx' hs h4 hm
      have g1 := match_entry hx hx' hs h4
      have g2 := match_entry hx hx' hs h
      have hv : v ∈ labels x P c.key.requests m s := List.mem_map.2 ⟨_, h1, rfl⟩
      have hv' : v' ∈ labels x' P' c.key.requests m' s := List.mem_map.2 ⟨_, h2, rfl⟩
      rw [entry_of hm h4.left, entry_of hm' h4.symm.left] at g1
      rw [entry_of hv h.left, entry_of hv' h.symm.left] at g2
      obtain ⟨⟨e1, p⟩, h5, rfl⟩ := List.mem_map.1 hm
      obtain ⟨⟨e2, p'⟩, h5', rfl⟩ := List.mem_map.1 hm'
      dsimp only at h4 g1 ⊢
      rw [find_mem (H.nodup s hs) h5, find_mem (H'.nodup s hs) h5']
      simp only [Option.map_some, Option.some.injEq]
      rw [compare_idx (H.sorted s hs ho) (H.nodup s hs) h5 h1 h4.left h.left, compare_idx (H'.sorted s hs ho) (H'.nodup s hs) h5' h2 h4.symm.left h.symm.left]
      exact congrArg₂ compare (Option.some.inj g1) (Option.some.inj g2)
    · have hm' : e' ∉ labels x' P' c.key.requests m' s := fun h5 => hm (match_mem hx' hx hs h4.symm h5)
      have no : ∀ {S : List (ℕ × ℕ)} {e : ℕ}, e ∉ S.map Prod.fst → (S.find? fun u => u.1 = e) = none := fun {S e} h =>
        List.find?_eq_none.2 fun u hu h6 => h (List.mem_map.2 ⟨u, hu, by simpa using h6⟩)
      rw [no hm, no hm']; rfl

end CriticalFK.P1801
