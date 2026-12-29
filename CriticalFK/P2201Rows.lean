import CriticalFK.P2025Rows
import CriticalFK.K16Wiring

/-! P2201, part 2: the ring number n of two blocks of one local type: its rows `.outer` have one number (`outer_rows`). -/
set_option autoImplicit false
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2201
open I01 P701 P2025

section lists
variable {A A' C C' : Type} {f : A → Option C} {f' : A' → Option C'}

theorem pick_fwd : ∀ {l : List A} {l' : List A'}, l.map (fun a => (f a).isSome) = l'.map (fun a => (f' a).isSome) → ∀ {n : ℕ} {a a' c c'}, l[n]? = some a → l'[n]? = some a' → f a = some c → f' a' = some c' →
    ∃ m : ℕ, (l.filterMap f)[m]? = some c ∧ (l'.filterMap f')[m]? = some c'
  | [], _, _, n, a, a', c, c', h1, _, _, _ => by simp at h1
  | _ :: _, [], _, n, a, a', c, c', _, h2, _, _ => by simp at h2
  | a₀ :: l, a₀' :: l', h, n, a, a', c, c', h1, h2, h3, h4 => by
    simp only [List.map_cons, List.cons.injEq] at h
    cases n with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
      subst h1 h2
      exact ⟨0, by simp [List.filterMap_cons, h3], by simp [List.filterMap_cons, h4]⟩
    | succ n =>
      simp only [List.getElem?_cons_succ] at h1 h2
      obtain ⟨m, m1, m2⟩ := pick_fwd h.2 h1 h2 h3 h4
      cases h5 : f a₀ <;> cases h6 : f' a₀' <;> simp only [h5, h6, Option.isSome_none, Option.isSome_some, Bool.false_eq_true, reduceCtorEq, false_and] at h
      · exact ⟨m, by simpa [List.filterMap_cons, h5] using m1, by simpa [List.filterMap_cons, h6] using m2⟩
      · exact ⟨m + 1, by simpa [List.filterMap_cons, h5] using m1, by simpa [List.filterMap_cons, h6] using m2⟩

theorem pick_back : ∀ {l : List A} {l' : List A'}, l.map (fun a => (f a).isSome) = l'.map (fun a => (f' a).isSome) → ∀ {m : ℕ} {c c'}, (l.filterMap f)[m]? = some c → (l'.filterMap f')[m]? = some c' →
    ∃ (k : ℕ) (a : A) (a' : A'), l[k]? = some a ∧ l'[k]? = some a' ∧ f a = some c ∧ f' a' = some c'
  | [], _, _, m, c, c', h1, _ => by simp at h1
  | _ :: _, [], _, m, c, c', _, h2 => by simp at h2
  | a₀ :: l, a₀' :: l', h, m, c, c', h1, h2 => by
    simp only [List.map_cons, List.cons.injEq] at h
    cases h5 : f a₀ <;> cases h6 : f' a₀' <;> simp only [h5, h6, Option.isSome_none, Option.isSome_some, Bool.false_eq_true, reduceCtorEq, false_and] at h
    · obtain ⟨k, a, a', k1, k2, k3⟩ := pick_back h.2 (by simpa [List.filterMap_cons, h5] using h1) (by simpa [List.filterMap_cons, h6] using h2)
      exact ⟨k + 1, a, a', by simpa using k1, by simpa using k2, k3⟩
    · cases m with
      | zero =>
        simp only [List.filterMap_cons, h5, h6, List.getElem?_cons_zero] at h1 h2
        exact ⟨0, a₀, a₀', rfl, rfl, h5.trans h1, h6.trans h2⟩
      | succ m =>
        obtain ⟨k, a, a', k1, k2, k3⟩ := pick_back h.2 (by simpa [List.filterMap_cons, h5] using h1) (by simpa [List.filterMap_cons, h6] using h2)
        exact ⟨k + 1, a, a', by simpa using k1, by simpa using k2, k3⟩

theorem dedup_pick (hf : ∀ a b c, f a = some c → f b = some c → a = b) : ∀ l : List A, (l.filterMap f).dedup = l.dedup.filterMap f
  | [] => rfl
  | a :: l => by
    have ih := dedup_pick hf l
    cases h : f a with
    | none =>
      by_cases ha : a ∈ l
      · rw [List.dedup_cons_of_mem ha, List.filterMap_cons_none h, ih]
      · rw [List.dedup_cons_of_notMem ha, List.filterMap_cons_none h, List.filterMap_cons_none h, ih]
    | some c =>
      rw [List.filterMap_cons_some h]
      by_cases ha : a ∈ l
      · rw [List.dedup_cons_of_mem ha, List.dedup_cons_of_mem (List.mem_filterMap.2 ⟨a, ha, h⟩), ih]
      · rw [List.dedup_cons_of_notMem ha, List.filterMap_cons_some h, List.dedup_cons_of_notMem, ih]
        intro hc
        obtain ⟨b, hb, hb'⟩ := List.mem_filterMap.1 hc
        exact ha (hf _ _ _ h hb' ▸ hb)
end lists

/-- The number of an outer row. -/
def outerOf : SlotRowQuery → Option ℕ
  | .outer j => some j
  | _ => none

/-- The ring number of a piece, if it is a ring. -/
def ringOf (h i : ℕ) : Option ℕ := ((mosaicRequests h)[i]?).bind fun r => if r.isChunk then some (chunkRank (mosaicRequests h) i) else none

theorem ringOf_some {h i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (hr : r.isChunk = true) : ringOf h i = some (chunkRank (mosaicRequests h) i) := by
  simp [ringOf, hi, hr]

theorem rank_lt {h i k : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (hr : r.isChunk = true) (hk : i < k) : chunkRank (mosaicRequests h) i < chunkRank (mosaicRequests h) k := by
  unfold chunkRank
  have h1 : ((mosaicRequests h).take (i + 1)).filter MosaicRequest.isChunk = ((mosaicRequests h).take i).filter MosaicRequest.isChunk ++ [r] := by
    rw [List.take_add_one, hi, List.filter_append]; simp [hr]
  have h2 := (((List.take_prefix_take_left (l := mosaicRequests h) (Nat.succ_le_of_lt hk)).sublist).filter MosaicRequest.isChunk).length_le
  rw [Nat.succ_eq_add_one, h1, List.length_append] at h2
  simpa using h2

theorem ringOf_inj {h i k j : ℕ} (h1 : ringOf h i = some j) (h2 : ringOf h k = some j) : i = k := by
  have key : ∀ {i j}, ringOf h i = some j → ∃ r, (mosaicRequests h)[i]? = some r ∧ r.isChunk = true ∧ chunkRank (mosaicRequests h) i = j := fun {i j} h1 => by
    unfold ringOf at h1
    obtain ⟨r, hr, h1⟩ := Option.bind_eq_some_iff.1 h1
    split_ifs at h1 with hc
    exact ⟨r, hr, hc, by simpa using h1⟩
  obtain ⟨r, a1, a2, a3⟩ := key h1
  obtain ⟨r', b1, b2, b3⟩ := key h2
  rcases lt_trichotomy i k with hl | hl | hl
  · have := rank_lt a1 a2 hl; omega
  · exact hl
  · have := rank_lt b1 b2 hl; omega

theorem outer_list {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks} (hx : c.Realized x P m) (hc : ∀ g ∈ c.groups, g.Nodup) (b : Fin c.blocks) :
    c.rows[b].filterMap outerOf = (c.groups.getD b.val []).filterMap (ringOf c.key.requests) := by
  have hn : (c.groups.getD b.val []).Nodup := by
    rw [List.getD_eq_getElem?_getD]
    cases h : c.groups[b.val]? with
    | none => simp
    | some g => exact hc g (List.mem_of_getElem? h)
  rw [rows_eq hx b]
  have h0 : ((c.groups.getD b.val []).flatMap (pieceRows c.key.requests)).filterMap outerOf = (c.groups.getD b.val []).filterMap (ringOf c.key.requests) := by
    induction (c.groups.getD b.val []) with
    | nil => rfl
    | cons i l ih =>
      rw [List.flatMap_cons, List.filterMap_append, ih, List.filterMap_cons]
      unfold pieceRows ringOf
      cases (mosaicRequests c.key.requests)[i]? with
      | none => simp
      | some r => simp only [Option.bind_some]; split_ifs <;> simp [outerOf]
  have h1 : (transportRows x P c.key.requests m (c.groups.getD b.val [])).filterMap outerOf = [] := by
    refine List.filterMap_eq_nil_iff.2 fun r hr => ?_
    obtain ⟨i, -, u, -, l, -, v, -, rev, k, h, -⟩ := transport_form hr
    rcases h with rfl | rfl <;> rfl
  have h2 := dedup_pick (f := outerOf) (fun a b c h1 h2 => by cases a <;> cases b <;> simp_all [outerOf])
    ((c.groups.getD b.val []).flatMap (pieceRows c.key.requests) ++ transportRows x P c.key.requests m (c.groups.getD b.val []))
  rw [List.filterMap_append, h0, h1, List.append_nil] at h2
  have h3 := (hn.filterMap (f := ringOf c.key.requests) fun a a' j h1 h2 => ringOf_inj h1 h2).dedup
  refine Eq.trans (by congr!) (h2.symm.trans ?_)
  convert h3

theorem kind_chunk {r r' : MosaicRequest} (h : requestKind r = requestKind r') : r.isChunk = r'.isChunk := by
  cases r <;> cases r' <;> simp_all [requestKind, MosaicRequest.isChunk]

/-- **The rows of the ring number n of two blocks of one local type.** -/
theorem outer_rows {e e' : LocalChartType} (hs : SameLocal e e') {x x' : PalmSample} {P P' : ℝ} {m m' : MosaicMarks} (hx : e.1.Realized x P m) (hx' : e'.1.Realized x' P' m') (hc : ∀ g ∈ e.1.groups, g.Nodup) (hc' : ∀ g ∈ e'.1.groups, g.Nodup)
    {n i i' : ℕ} {r r' : MosaicRequest} (hn : (groupOf e)[n]? = some i) (hn' : (groupOf e')[n]? = some i') (hi : (mosaicRequests e.1.key.requests)[i]? = some r) (hi' : (mosaicRequests e'.1.key.requests)[i']? = some r')
    (hr : r.isChunk = true) : r'.isChunk = true ∧ ∃ k : ℕ, e.1.rows[e.2][k]? = some (.outer (chunkRank (mosaicRequests e.1.key.requests) i)) ∧ e'.1.rows[e'.2][k]? = some (.outer (chunkRank (mosaicRequests e'.1.key.requests) i')) := by
  have k0 := hs.2.1
  unfold blockKinds at k0
  have k1 : r'.isChunk = true := by
    have h := congrArg (fun l => l[n]?) k0
    simp only [List.getElem?_map] at h
    rw [show (e.1.groups.getD e.2.val [])[n]? = some i from hn, show (e'.1.groups.getD e'.2.val [])[n]? = some i' from hn'] at h
    simp only [Option.map_some, hi, hi', Option.some.injEq, Prod.mk.injEq] at h
    rw [← kind_chunk h.1]; exact hr
  refine ⟨k1, ?_⟩
  have k2 : (groupOf e).map (fun i => (ringOf e.1.key.requests i).isSome) = (groupOf e').map (fun i => (ringOf e'.1.key.requests i).isSome) := by
    refine List.ext_getElem? fun l => ?_
    have h := congrArg (fun l' => l'[l]?) k0
    simp only [List.getElem?_map] at h ⊢
    change Option.map _ (groupOf e)[l]? = Option.map _ (groupOf e')[l]? at h
    cases a1 : (groupOf e)[l]? <;> cases a2 : (groupOf e')[l]? <;> simp only [a1, a2, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at h ⊢
    rename_i u v
    unfold ringOf
    cases b1 : (mosaicRequests e.1.key.requests)[u]? <;> cases b2 : (mosaicRequests e'.1.key.requests)[v]? <;> rw [b1, b2] at h
    · rfl
    · simp at h
    · simp at h
    · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      simp only [Option.bind_some, kind_chunk h.1]
      split_ifs <;> rfl
  obtain ⟨m, m1, m2⟩ := pick_fwd k2 hn hn' (ringOf_some hi hr) (ringOf_some hi' k1)
  rw [← outer_list hx hc e.2] at m1
  rw [← outer_list hx' hc' e'.2] at m2
  have k3 : (e.1.rows[e.2]).map (fun a => (outerOf a).isSome) = (e'.1.rows[e'.2]).map (fun a => (outerOf a).isSome) := by
    have key : ∀ e : LocalChartType, (e.1.rows[e.2]).map (fun a => (outerOf a).isSome) = ((e.1.rows[e.2]).map (localRow e)).map (fun a => (outerOf a).isSome) := fun e => by
      rw [List.map_map]
      refine List.map_congr_left fun a _ => ?_
      cases a <;> rfl
    rw [key e, key e', hs.2.2.1]
  obtain ⟨k, a, a', a1, a2, a3, a4⟩ := pick_back k3 m1 m2
  have out : ∀ {a : SlotRowQuery} {j}, outerOf a = some j → a = .outer j := fun {a j} h => by cases a <;> simp_all [outerOf]
  exact ⟨k, by rw [a1, out a3], by rw [a2, out a4]⟩

end CriticalFK.P2201
#print axioms CriticalFK.P2201.outer_rows
