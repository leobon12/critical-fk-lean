import CriticalFK.P2182Entry
import CriticalFK.P2177
import CriticalFK.P2153Join

/-! P2182: the finite pieces of a block stand at the spots which its parts name (`sweep_spot`, `rest_spot`); the terminals of two blocks which ask for partners have the same positions (`terminal_pos`); partners have
paired children (`kids_paired`). -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2182
open I01 P598 P1548 P1996 P1997 P2153
open P1995 (TreeName)
open P2177 (Site)

/-! ### Terminals, by positions -/

theorem filter_dedup {α β : Type} [DecidableEq α] [DecidableEq β] (f : α → Option β) (hf : ∀ a b c, f a = some c → f b = some c → a = b) (l : List α) : l.dedup.filterMap f = (l.filterMap f).dedup := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : f a with
    | none =>
      rw [List.filterMap_cons_none h]
      by_cases ha : a ∈ l
      · rw [List.dedup_cons_of_mem ha, ih]
      · rw [List.dedup_cons_of_notMem ha, List.filterMap_cons_none h, ih]
    | some c =>
      rw [List.filterMap_cons_some h]
      by_cases ha : a ∈ l
      · rw [List.dedup_cons_of_mem ha, List.dedup_cons_of_mem (List.mem_filterMap.2 ⟨a, ha, h⟩), ih]
      · rw [List.dedup_cons_of_notMem ha, List.filterMap_cons_some h, ih, List.dedup_cons_of_notMem]
        intro hc
        obtain ⟨a', h1, h2⟩ := List.mem_filterMap.1 hc
        exact ha (hf a a' c h h2 ▸ h1)

theorem term_inj (a b : SlotRowQuery) (c : ℕ) (h : termOf? a = some c) (h' : termOf? b = some c) : a = b := by
  cases a <;> simp only [termOf?, reduceCtorEq, Option.some.injEq] at h
  cases b <;> simp only [termOf?, reduceCtorEq, Option.some.injEq] at h'
  rw [h, h']

/-- Positions of the terminals among n pieces. -/
def termList (n : ℕ) (te : ℕ → Bool) : List ℕ := ((List.range n).flatMap fun p => if te p then [p] else []).dedup

theorem term_skel (n : ℕ) (ch sw te : ℕ → Bool) (rv : BoundaryPort → BoundaryPort → Bool) (cn : BoundaryPort → BoundaryPort → ℕ) : ((skel n ch sw te rv cn).dedup.filterMap termOf?) = termList n te := by
  rw [filter_dedup _ term_inj]
  unfold termList skel
  rw [List.filterMap_append]
  have h1 : ((ports n true).flatMap fun s => (ports n false).flatMap fun t => pair rv cn s t).filterMap termOf? = [] := by
    refine List.filterMap_eq_nil_iff.2 fun q hq => ?_
    obtain ⟨s, -, hq⟩ := List.mem_flatMap.1 hq
    obtain ⟨t, -, hq⟩ := List.mem_flatMap.1 hq
    obtain ⟨r, -, hq⟩ := List.mem_flatMap.1 hq
    rcases List.mem_cons.1 hq with rfl | hq
    · rfl
    · rw [List.mem_singleton.1 hq]; rfl
  rw [h1, List.append_nil, List.filterMap_flatMap]
  congr 1
  refine List.flatMap_congr fun p _ => ?_
  unfold own
  cases ch p <;> cases sw p <;> cases te p <;> rfl

section
variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {b b' : Block Ω}

omit [MeasurableSpace Ω] in
theorem group_eq (hT : P1548.Tidy b.e.1 b.J) : b.e.1.groups.getD b.e.2.val [] = b.J := by
  have : b.e.2.val = 0 := by have := b.e.2.2; have h2 := hT.2.1; omega
  rw [this, hT.2.2.1]; rfl

theorem mem_termList {n : ℕ} {te : ℕ → Bool} {p : ℕ} (h : p ∈ termList n te) : p < n := by
  obtain ⟨q, h1, h2⟩ := List.mem_flatMap.1 (List.mem_dedup.1 h)
  split_ifs at h2
  · rw [List.mem_singleton.1 h2]; exact List.mem_range.1 h1
  · cases h2

omit [MeasurableSpace Ω] in
/-- The terminals of the layout. -/
theorem terminals_eq (hT : P1548.Tidy b.e.1 b.J) {x : PalmSample} {P : ℝ} {m : MosaicMarks} (hR : b.e.1.Realized x P m) :
    (compiledLayout b.e.1 b.e.2).terminals = (termList b.J.length fun p => retainedTerminal b.h (num b.J p)).map (num b.J) := by
  have h := rows_read hT.2.2.1 hT.2.2.2 hR b.e.2 (fun _ _ => rfl) fun _ _ => rfl
  change (b.e.1.rows[b.e.2].filterMap termOf?).dedup = _
  rw [h, List.filterMap_map]
  have e : ∀ L : List SlotRowQuery, L.filterMap (termOf? ∘ re b.e.1 b.J) = (L.filterMap termOf?).map (num b.J) := fun L => by
    rw [List.map_filterMap]
    refine List.filterMap_congr fun s _ => ?_
    cases s <;> rfl
  rw [e]
  unfold sk
  rw [term_skel]
  refine List.Nodup.dedup (List.Nodup.map_on (fun p hp s hs he => ?_) (List.nodup_dedup _))
  exact (sharp hT.2.2.2).g p (mem_termList hp) s (mem_termList hs) he

omit [MeasurableSpace Ω] in
theorem terminalAt_eq (hT : P1548.Tidy b.e.1 b.J) {x : PalmSample} {P : ℝ} {m : MosaicMarks} (hR : b.e.1.Realized x P m) (i : ℕ) :
    terminalAt b.e.1 b.e.2 i = (termList b.J.length fun p => retainedTerminal b.h (num b.J p))[i]? := by
  unfold terminalAt
  rw [terminals_eq hT hR, group_eq hT, List.getElem?_map, Option.map_map]
  cases h : (termList b.J.length fun p => retainedTerminal b.h (num b.J p))[i]? with
  | none => rfl
  | some p =>
    have hp := mem_termList (List.mem_of_getElem? h)
    simp only [Option.map_some, Function.comp, Option.some.injEq]
    have hn : b.J.Nodup := hT.2.2.2.imp fun h => h.1
    rw [num, List.getD_eq_getElem _ _ hp]
    exact hn.idxOf_getElem p hp

/-! ### Partners -/

theorem pick {α β : Type} {R : α → β → Prop} {l : List α} {m : List β} (h : List.Forall₂ R l m) {p : ℕ} {a : α} (h1 : l[p]? = some a) : ∃ c, m[p]? = some c ∧ R a c := by
  obtain ⟨l1, rfl⟩ := List.getElem?_eq_some_iff.1 h1
  exact ⟨_, List.getElem?_eq_getElem (h.length_eq ▸ l1), (List.forall₂_iff_get.1 h).2 p l1 (h.length_eq ▸ l1)⟩

/-- Two blocks which ask for partners in W. -/
structure Twin (W : Set ℂ) (b b' : Block Ω) : Prop where
  tidy : P1548.Tidy b.e.1 b.J
  tidy' : P1548.Tidy b'.e.1 b'.J
  reads : ReadsAll b.r.1.1 b.h b.u b.J b.π
  reads' : ReadsAll b'.r.1.1 b'.h b'.u b'.J b'.π
  same : List.Forall₂ (SamePart W b.r b'.r) b.π b'.π

variable {W : Set ℂ} (E : Twin W b b')
include E

omit [MeasurableSpace Ω] in
theorem Twin.length : b.J.length = b'.J.length := E.reads.length_eq.trans (E.same.length_eq.trans E.reads'.length_eq.symm)

omit [MeasurableSpace Ω] in
/-- The two requests at a position. -/
theorem Twin.at_ {p i : ℕ} (h : b.J[p]? = some i) : ∃ i' P P', b'.J[p]? = some i' ∧ Reads b.r.1.1 (mosaicRequests b.h) b.u i P ∧ Reads b'.r.1.1 (mosaicRequests b'.h) b'.u i' P' ∧ SamePart W b.r b'.r P P' ∧ P ∈ b.π := by
  obtain ⟨P, h1, h2⟩ := pick E.reads h
  obtain ⟨P', h3, h4⟩ := pick E.same h1
  obtain ⟨i', h5, h6⟩ := pick E.reads'.flip h3
  exact ⟨i', P, P', h5, h2, h6, h4, List.mem_of_getElem? h1⟩

omit [MeasurableSpace Ω] in
theorem Twin.kind (p : ℕ) : kindAt b.e.1 b.e.2 p = kindAt b'.e.1 b'.e.2 p := by
  unfold kindAt P1823.pieceRequest
  rw [group_eq E.tidy, group_eq E.tidy']
  cases h : b.J[p]? with
  | none =>
    have : b'.J[p]? = none := by rw [List.getElem?_eq_none_iff] at h ⊢; rw [← E.length]; exact h
    rw [this]; rfl
  | some i =>
    obtain ⟨i', P, P', h1, h2, h3, h4, -⟩ := E.at_ h
    obtain ⟨q, q', g1, g2, g3⟩ := kind_of h2 h3 h4
    have g1 : (mosaicRequests b.e.1.key.requests)[i]? = some q := g1
    have g2 : (mosaicRequests b'.e.1.key.requests)[i']? = some q' := g2
    rw [h1]
    simp only [Option.bind_some, g1, g2, Option.map_some, g3]

theorem Twin.terminals {x x' : PalmSample} {P P' : ℝ} {m m' : MosaicMarks} (hR : b.e.1.Realized x P m) (hR' : b'.e.1.Realized x' P' m') :
    (compiledLayout b.e.1 b.e.2).terminals.length = (compiledLayout b'.e.1 b'.e.2).terminals.length ∧ ∀ i, terminalAt b.e.1 b.e.2 i = terminalAt b'.e.1 b'.e.2 i := by
  have e : (termList b.J.length fun p => retainedTerminal b.h (num b.J p)) = termList b'.J.length fun p => retainedTerminal b'.h (num b'.J p) := by
    unfold termList
    rw [← E.length]
    congr 1
    refine List.flatMap_congr fun p hp => ?_
    have hp := List.mem_range.1 hp
    obtain ⟨i', P, P', h1, h2, h3, h4, -⟩ := E.at_ (num_get hp)
    obtain rfl : num b'.J p = i' := Option.some.inj ((num_get (E.length ▸ hp)).symm.trans h1)
    obtain ⟨q, q', g1, g2, g3⟩ := kind_of h2 h3 h4
    exact congrArg (fun t : Bool => if t then [p] else []) (flags_of g1 g2 g3).2.2
  refine ⟨by rw [terminals_eq E.tidy hR, terminals_eq E.tidy' hR', List.length_map, List.length_map, e], fun i => by rw [terminalAt_eq E.tidy hR, terminalAt_eq E.tidy' hR', e]⟩

omit E

/-! ### Spots -/

section spot
variable (S : Site y b.ω b.u) (hc : ∀ᶠ j in atTop, b.e.1.Realized (y.primary.finite j b.ω) (y.primary.scale j) b.u) {l : ℕ → Spot} (H : Placed y b.e.1 b.e.2 (b.ω,b.u) l) (hT : P1548.Tidy b.e.1 b.J)
include S

/-- The spot of a stop is the caller and the time of its cut. -/
theorem stop_spot {A a a' : S12.Address} {t : MosaicTime} {late : Bool} {s τ : ℝ≥0} (hf : P873.Follows y.primary b.ω A a)
    (h : P2067.CutAt (surfaceInput y b.ω) (mosaicRequests b.e.1.key.requests) b.u A a late t s) (h' : StopsAt y b.e.1 (b.ω,b.u) A t a' τ) : a' = a ∧ τ = s := by
  obtain ⟨f, h1, h2⟩ := P2136.cut_stop S.fit hf h
  refine ⟨P2135.follows_unique S.fit h'.1 hf, NNReal.eq (tendsto_nhds_unique h'.2 (h1.1.congr' (h2.mono fun j hj => ?_)))⟩
  dsimp only
  rw [hj]

include hc H hT

theorem sweep_spot {p i : ℕ} (hp : b.J[p]? = some i) {a : S12.Address} {e f : P1548.Stop} (hR : Reads (surfaceInput y b.ω) (mosaicRequests b.h) b.u i (.sweep a e f)) {s t : ℝ≥0}
    (hs : e.At (surfaceInput y b.ω) a s) (ht : f.At (surfaceInput y b.ω) a t) : l p = (a,s,t) := by
  obtain ⟨A, τ, τ', hr, hA, k1, k2⟩ := hR
  have hr : (mosaicRequests b.e.1.key.requests)[i]? = some (.sweep A τ τ') := hr
  have F := P2135.tree_fine S.fit
  have hl : P1311.Legal y.primary b.ω b.u b.e.1.key.requests := hc.mono fun j hj => hj.1.2.1
  obtain ⟨s₁, t₁, c1, c2, -⟩ := P2135.sweep_shape S.fit hl (hc.mono fun j hj => hj.1.2.2.1) S.quiet hr hA
  obtain rfl := P2148.at_only F (P2177.stop_from F c1 k1) hs
  obtain rfl := P2148.at_only F (P2177.stop_to F c2 k2) ht
  have hf : P873.Follows y.primary b.ω A a := P2135.follows_of S.fit hl hr hA
  obtain ⟨-, h1, h2, -⟩ := H.sweep p i A τ τ' (by rw [group_eq hT]; exact hp) hr
  exact Prod.ext (stop_spot S hf c1 h1).1 (Prod.ext (stop_spot S hf c1 h1).2 (stop_spot S hf c2 h2).2)

theorem rest_spot {p i : ℕ} (hp : b.J[p]? = some i) {a : S12.Address} {e : P1548.Stop} (hR : Reads (surfaceInput y b.ω) (mosaicRequests b.h) b.u i (.rest a e)) {s : ℝ≥0}
    (hs : e.At (surfaceInput y b.ω) a s) : (l p).1 = a ∧ (l p).2.1 = s ∧ IsRest (surfaceInput y b.ω) (l p) := by
  obtain ⟨A, τ, hr, hA, k1⟩ := hR
  have hr : (mosaicRequests b.e.1.key.requests)[i]? = some (.terminal A τ) := hr
  have F := P2135.tree_fine S.fit
  have hl : P1311.Legal y.primary b.ω b.u b.e.1.key.requests := hc.mono fun j hj => hj.1.2.1
  obtain ⟨s₁, c1, -⟩ := P2135.terminal_shape S.fit hl (hc.mono fun j hj => hj.1.2.2.1) S.quiet hr hA
  obtain rfl := P2148.at_only F (P2177.stop_from F c1 k1) hs
  have hf : P873.Follows y.primary b.ω A a := P2135.follows_of S.fit hl hr hA
  obtain ⟨⟨h0, -⟩, h1, -⟩ := H.terminal p i A τ (by rw [group_eq hT]; exact hp) hr
  exact ⟨(stop_spot S hf c1 h1).1, (stop_spot S hf c1 h1).2, h0⟩
end spot
end

/-- **The children of a passage in W have partners.** -/
theorem kids_paired {W : Set ℂ} {v v' : SurfaceInput} {a a' : S12.Address} {s t s' : ℝ≥0} (h : SamePassage .marks W v a s t v' a' s') (hin : span v a s t ⊆ pt '' W) :
    Paired v (kidsIn v (a,s,t)) v' (kidsIn v' (a',s',s' + (t - s))) fun _ _ => True := by
  obtain ⟨_, _, _, _, _, _, _, _, _, h, _⟩ := h
  have inside : ∀ i k τ, BornAt v a i k τ → s < τ → τ < t → core .marks v (kid a i) ⊆ pt '' W := fun i k τ h1 h2 h3 =>
    (subset_closure.trans' (subset_biUnion_of_mem (u := fun i => core .marks v (kid a i)) (show i ∈ {i | ∃ k τ, BornAt v a i k τ ∧ s < τ ∧ τ < t} from ⟨k, τ, h1, h2, h3⟩))).trans hin
  constructor
  · rintro _ ⟨i, k, τ, rfl, h1, h2, h3⟩
    dsimp only at h1 h2 h3
    obtain ⟨u, rfl⟩ := exists_add_of_le h2.le
    have hu : 0 < u := pos_of_lt_add_right h2
    have hut : u < t - s := lt_tsub_iff_left.2 h3
    obtain ⟨i', g1, g2⟩ := (h u k hu hut.le).1 i h1
    exact ⟨_, ⟨i', k, _, rfl, g1, lt_add_of_pos_right _ hu, by dsimp only; exact add_lt_add_right hut _⟩, g2.2.1 (inside i k _ h1 h2 h3), trivial⟩
  · rintro _ ⟨i', k, τ, rfl, h1, h2, h3⟩
    dsimp only at h1 h2 h3
    obtain ⟨u, rfl⟩ := exists_add_of_le h2.le
    have hu : 0 < u := pos_of_lt_add_right h2
    have hut : u < t - s := lt_of_add_lt_add_left h3
    obtain ⟨i, g1, g2⟩ := (h u k hu hut.le).2 i' h1
    have q1 : s < s + u := lt_add_of_pos_right _ hu
    have q2 : s + u < t := lt_tsub_iff_left.1 hut
    exact ⟨_, ⟨i, k, _, rfl, g1, q1, q2⟩, g2.2.1 (inside i k _ g1 q1 q2), trivial⟩

end CriticalFK.P2182
