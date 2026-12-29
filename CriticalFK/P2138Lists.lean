import CriticalFK.P2127Scene
import CriticalFK.P1172Defs
import CriticalFK.K19Bridges

/-! P2138, lists. The raw block read from its flat form (`raw_disks`), the place of the sweep or terminal number r of a block among its pieces, read from the kinds
(`layout_place`), and the places of a joined list (`flatten_get`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2138
open I01 P1856 P2051

/-! ### The disks of a raw block -/

/-- The list `blockDisks`, read from the flat block. -/
def rawDisks (f : Flat) : List BlockDisk :=
  (f.2.2.2.zipIdx.map fun a => (a.1,(false,a.2,0))) ++
    ((f.1.zipIdx.flatMap fun w => w.1.zipIdx.map fun a => (a.1.2.2,(true,w.2,a.2))).mergeSort fun x y => x.1.1 ≥ y.1.1)

theorem ofFn_zip {α β : Type} {n : ℕ} (f : Fin n → α) (g : α × ℕ → β) : (List.ofFn f).zipIdx.map g = List.ofFn fun i => g (f i,i.val) := by
  apply List.ext_getElem <;> simp

theorem ofFn_flat {α β : Type} {n : ℕ} (f : Fin n → α) (g : α × ℕ → List β) :
    (List.ofFn f).zipIdx.flatMap g = (List.finRange n).flatMap fun i => g (f i,i.val) := by
  rw [List.flatMap_def, List.flatMap_def, ofFn_zip, List.ofFn_eq_map]

theorem raw_disks {c : FiniteChartCode} {b : Fin c.blocks} (A : BlockAtom c b) : rawDisks (flat A) = blockDisks A := by
  unfold rawDisks blockDisks flat
  dsimp only
  rw [ofFn_zip, ofFn_flat]
  simp only [ofFn_zip]

/-! ### Joined lists -/

theorem flatten_get {α : Type} (L : List (List α)) (n : ℕ) (a : α) : L.flatten[n]? = some a ↔
    ∃ j l m, L[j]? = some l ∧ l[m]? = some a ∧ n = ((L.take j).map List.length).sum + m := by
  induction L generalizing n with
  | nil => simp
  | cons l L ih =>
    rw [List.flatten_cons]
    constructor
    · intro h
      rcases Nat.lt_or_ge n l.length with h1 | h1
      · rw [List.getElem?_append_left h1] at h
        exact ⟨0, l, n, rfl, h, by simp⟩
      · rw [List.getElem?_append_right h1] at h
        obtain ⟨j, l', m, h2, h3, h4⟩ := (ih _).1 h
        exact ⟨j+1, l', m, h2, h3, by simp only [List.take_succ_cons, List.map_cons, List.sum_cons]; omega⟩
    · rintro ⟨j, l', m, h2, h3, h4⟩
      rcases j with _ | j
      · obtain rfl := Option.some.inj h2
        obtain ⟨h5, -⟩ := List.getElem?_eq_some_iff.1 h3
        obtain rfl : n = m := by simpa using h4
        rw [List.getElem?_append_left h5, h3]
      · simp only [List.take_succ_cons, List.map_cons, List.sum_cons] at h4
        rw [List.getElem?_append_right (by omega)]
        exact (ih _).2 ⟨j, l', m, h2, h3, by omega⟩

/-! ### Which piece is the sweep or the terminal number r -/

/-- The place of the r-th piece of kind n. -/
def placeIn (K : List (Option (ℕ × Bool))) (n r : ℕ) : Option ℕ :=
  ((K.zipIdx.filter fun a => a.1.map Prod.fst = some n)[r]?).map Prod.snd

theorem order_aux {κ : ℕ → Option (ℕ × Bool)} {ψ : ℕ → Option ℕ} {n : ℕ} (H : ∀ i, (ψ i).isSome ↔ (κ i).map Prod.fst = some n) (g : List ℕ) :
    ∀ (s r v : ℕ), (g.filterMap ψ)[r]? = some v → ∃ k i, (((g.map κ).zipIdx s).filter fun a => a.1.map Prod.fst = some n)[r]? = some (κ i,s+k) ∧
      g[k]? = some i ∧ ψ i = some v := by
  induction g with
  | nil => intro s r v h; simp at h
  | cons i g ih =>
    intro s r v h
    rw [List.map_cons, List.zipIdx_cons]
    cases hi : ψ i with
    | none =>
      have h1 : ¬ (κ i).map Prod.fst = some n := fun h1 => by simpa [hi] using (H i).2 h1
      rw [List.filterMap_cons_none hi] at h
      rw [List.filter_cons_of_neg (by simpa using h1)]
      obtain ⟨k, i', h2, h3, h4⟩ := ih (s+1) r v h
      exact ⟨k+1, i', by rw [h2]; congr 2; omega, h3, h4⟩
    | some w =>
      have h1 : (κ i).map Prod.fst = some n := (H i).1 (by simp [hi])
      rw [List.filterMap_cons_some hi] at h
      rw [List.filter_cons_of_pos (by simpa using h1)]
      rcases r with _ | r
      · exact ⟨0, i, rfl, rfl, by rw [hi]; exact h⟩
      · obtain ⟨k, i', h2, h3, h4⟩ := ih (s+1) r v h
        exact ⟨k+1, i', by rw [List.getElem?_cons_succ, h2]; congr 2; omega, h3, h4⟩

theorem order_place {κ : ℕ → Option (ℕ × Bool)} {ψ : ℕ → Option ℕ} {n : ℕ} (H : ∀ i, (ψ i).isSome ↔ (κ i).map Prod.fst = some n) {g : List ℕ} {r v : ℕ}
    (h : (g.filterMap ψ)[r]? = some v) : ∃ k i, placeIn (g.map κ) n r = some k ∧ g[k]? = some i ∧ ψ i = some v := by
  obtain ⟨k, i, h1, h2, h3⟩ := order_aux H g 0 r v h
  exact ⟨k, i, by unfold placeIn; rw [h1]; simp, h2, h3⟩

theorem filterMap_dedup {α β : Type} {φ : α → Option β} (hφ : ∀ a a' b, φ a = some b → φ a' = some b → a = a') (L : List α) :
    L.dedup.filterMap φ = (L.filterMap φ).dedup := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    by_cases ha : a ∈ L
    · rw [List.dedup_cons_of_mem ha, ih]
      cases h : φ a with
      | none => rw [List.filterMap_cons_none h]
      | some b => rw [List.filterMap_cons_some h, List.dedup_cons_of_mem (List.mem_filterMap.2 ⟨a, ha, h⟩)]
    · rw [List.dedup_cons_of_notMem ha]
      cases h : φ a with
      | none => rw [List.filterMap_cons_none h, List.filterMap_cons_none h, ih]
      | some b =>
        rw [List.filterMap_cons_some h, List.filterMap_cons_some h, List.dedup_cons_of_notMem, ih]
        intro hb
        obtain ⟨a', h1, h2⟩ := List.mem_filterMap.1 hb
        exact ha (hφ _ _ _ h h2 ▸ h1)

theorem flat_filter {α β : Type} {f : ℕ → List α} {φ : α → Option β} {ψ : ℕ → Option β} (h : ∀ i, (f i).filterMap φ = (ψ i).toList) (g : List ℕ) :
    (g.flatMap f).filterMap φ = g.filterMap ψ := by
  induction g with
  | nil => rfl
  | cons i g ih =>
    rw [List.flatMap_cons, List.filterMap_append, h, ih]
    cases hi : ψ i with
    | none => rw [List.filterMap_cons_none hi]; rfl
    | some b => rw [List.filterMap_cons_some hi]; rfl

def leftRow : SlotRowQuery → Option ℕ := fun q => match q with | .left i => some i | _ => none

/-- Rank of the piece number i, if it is a sweep. -/
def sweepOf (h i : ℕ) : Option ℕ := ((mosaicRequests h)[i]?).bind fun q => if q.isSweep then some (sweepRank (mosaicRequests h) i) else none
def termOf (h i : ℕ) : Option ℕ := if retainedTerminal h i then some i else none

theorem rank_lt {q : MosaicRequests} {i j : ℕ} {r} (hi : q[i]? = some r) (hr : r.isSweep = true) (hij : i < j) : sweepRank q i < sweepRank q j := by
  unfold sweepRank
  have h1 : ((q.take (i+1)).filter MosaicRequest.isSweep).length = ((q.take i).filter MosaicRequest.isSweep).length + 1 := by
    rw [List.take_add_one, hi]; simp [hr]
  have h2 : (q.take (i+1)).Sublist (q.take j) := (List.take_prefix_take_left (l := q) (by omega : i+1 ≤ j)).sublist
  have := (h2.filter MosaicRequest.isSweep).length_le
  omega

theorem sweepOf_inj {h i j v : ℕ} (hi : sweepOf h i = some v) (hj : sweepOf h j = some v) : i = j := by
  obtain ⟨r, h1, h2⟩ := Option.bind_eq_some_iff.1 hi
  obtain ⟨r', h3, h4⟩ := Option.bind_eq_some_iff.1 hj
  split_ifs at h2 h4 with h5 h6
  have e := (Option.some.inj h2).trans (Option.some.inj h4).symm
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact absurd e (rank_lt h1 h5 h).ne
  · exact h
  · exact absurd e (rank_lt h3 h6 h).ne'

theorem termOf_inj {h i j v : ℕ} (hi : termOf h i = some v) (hj : termOf h j = some v) : i = j := by
  unfold termOf at hi hj
  split_ifs at hi hj
  exact (Option.some.inj hi).trans (Option.some.inj hj).symm

section scene
variable {S : Scene}

/-- The rows of one kind, in the order of the group. -/
theorem rows_kind (hF : S.Fit) {φ : SlotRowQuery → Option ℕ} {ψ : ℕ → Option ℕ} (hφ : ∀ a a' b, φ a = some b → φ a' = some b → a = a')
    (h1 : ∀ i, (pieceRows S.code.key.requests i).filterMap φ = (ψ i).toList) (h2 : ∀ s t v k, φ (.transport s t v k) = none ∧ φ (.threshold s t v k) = none)
    (hψ : ∀ i j v, ψ i = some v → ψ j = some v → i = j) : (S.code.rows[S.block].filterMap φ).dedup = (group S).filterMap ψ := by
  have h3 : (transportRows S.real.sample S.real.scale S.code.key.requests S.real.marks (group S)).filterMap φ = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro q hq
    unfold transportRows at hq
    simp only [List.mem_flatMap] at hq
    obtain ⟨s, -, t, -, r, -, hq⟩ := hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact (h2 _ _ _ _).1
    · obtain rfl := List.mem_singleton.1 hq
      exact (h2 _ _ _ _).2
  have h4 : ((group S).filterMap ψ).Nodup := List.Nodup.filterMap (fun i j v hi hj => hψ i j v hi hj) (K19.plain_of hF)
  rw [rows_shape hF, filterMap_dedup hφ, List.filterMap_append, h3, List.append_nil, flat_filter h1]
  have h5 : ∀ I : DecidableEq ℕ, @List.dedup ℕ I ((group S).filterMap ψ) = (group S).filterMap ψ := fun I => @List.Nodup.dedup ℕ I _ h4
  rw [h5, h5]

theorem sweeps_eq (hF : S.Fit) : (compiledLayout S.code S.block).sweeps = (group S).filterMap (sweepOf S.code.key.requests) := by
  refine rows_kind (φ := leftRow) hF ?_ (fun i => ?_) (fun _ _ _ _ => ⟨rfl, rfl⟩) fun i j v => sweepOf_inj
  · intro a a' b h h'
    cases a <;> cases a' <;> simp_all [leftRow]
  · unfold pieceRows sweepOf
    cases h : (mosaicRequests S.code.key.requests)[i]? with
    | none => rfl
    | some q => cases q <;> simp [MosaicRequest.isChunk, MosaicRequest.isSweep, retainedTerminal, h, leftRow]

theorem terminals_eq (hF : S.Fit) : (compiledLayout S.code S.block).terminals = (group S).filterMap (termOf S.code.key.requests) := by
  refine rows_kind (φ := P2127.termRow) hF ?_ (fun i => ?_) (fun _ _ _ _ => ⟨rfl, rfl⟩) fun i j v => termOf_inj
  · intro a a' b h h'
    cases a <;> cases a' <;> simp_all [P2127.termRow]
  · unfold pieceRows termOf
    cases h : (mosaicRequests S.code.key.requests)[i]? with
    | none => simp [retainedTerminal, h]
    | some q => cases q <;> simp [MosaicRequest.isChunk, MosaicRequest.isSweep, retainedTerminal, h, P2127.termRow]

/-- **The place of the sweep number r.** -/
theorem sweep_place (hF : S.Fit) {r j : ℕ} (h : (compiledLayout S.code S.block).sweeps[r]? = some j) :
    ∃ k i a t u, placeIn (blockKinds ⟨S.code,S.block⟩) 1 r = some k ∧ member S k = some i ∧ (mosaicRequests S.code.key.requests)[i]? = some (.sweep a t u) ∧
      j = sweepRank (mosaicRequests S.code.key.requests) i := by
  rw [sweeps_eq hF] at h
  obtain ⟨k, i, h1, h2, h3⟩ := order_place (n := 1) (κ := fun i => ((mosaicRequests S.code.key.requests)[i]?).map fun r => (requestKind r,addressBlue r.address))
    (fun i => by
      unfold sweepOf
      cases (mosaicRequests S.code.key.requests)[i]? with
      | none => simp
      | some q => cases q <;> simp [MosaicRequest.isSweep, requestKind]) h
  obtain ⟨q, h4, h5⟩ := Option.bind_eq_some_iff.1 h3
  split_ifs at h5 with h6
  cases q <;> simp only [MosaicRequest.isSweep, Bool.false_eq_true] at h6
  exact ⟨k, i, _, _, _, h1, h2, h4, (Option.some.inj h5).symm⟩

/-- **The place of the terminal number r.** -/
theorem terminal_place (hF : S.Fit) {r j : ℕ} (h : (compiledLayout S.code S.block).terminals[r]? = some j) :
    ∃ k a t, placeIn (blockKinds ⟨S.code,S.block⟩) 6 r = some k ∧ member S k = some j ∧ (mosaicRequests S.code.key.requests)[j]? = some (.terminal a t) := by
  rw [terminals_eq hF] at h
  obtain ⟨k, i, h1, h2, h3⟩ := order_place (n := 6) (κ := fun i => ((mosaicRequests S.code.key.requests)[i]?).map fun r => (requestKind r,addressBlue r.address))
    (fun i => by
      unfold termOf retainedTerminal
      cases (mosaicRequests S.code.key.requests)[i]? with
      | none => simp
      | some q => cases q <;> simp [requestKind]) h
  unfold termOf at h3
  split_ifs at h3 with h4
  obtain rfl := Option.some.inj h3
  unfold retainedTerminal at h4
  split at h4
  · next a t h5 => exact ⟨k, a, t, h1, h2, h5⟩
  · cases h4
end scene

/-- The kinds of the pieces, from the number of the local type. -/
def kindsOf (n : ℕ) : List (Option (ℕ × Bool)) := if h : ∃ q, localNumber q = n then blockKinds h.choose else []

theorem kinds_number (q : LocalChartType) : kindsOf (localNumber q) = blockKinds q := by
  have h : ∃ q', localNumber q' = localNumber q := ⟨q, rfl⟩
  unfold kindsOf
  rw [dite_eq_left h]
  exact kinds_of (sameLocal_of_number h.choose_spec)

end CriticalFK.P2138
