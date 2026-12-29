import CriticalFK.P2024Defs
import CriticalFK.P2079Sweep

/-! P2024, part 3 (finite lists): sweep number k of a block and of its twin are the same piece of the block (`sweepAt_twin`). A list of pieces may name a piece twice, so it is used that equal pieces are at equal positions in both. -/
set_option autoImplicit false
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2024
open I01

theorem dedup_filterMap {α β : Type*} [DecidableEq α] [DecidableEq β] (f : α → Option β) (l : List α) : (l.dedup.filterMap f).dedup = (l.filterMap f).dedup := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : a ∈ l
    · rw [List.dedup_cons_of_mem ha, ih]
      cases h : f a with
      | none => rw [List.filterMap_cons_none h]
      | some b => rw [List.filterMap_cons_some h, List.dedup_cons_of_mem (List.mem_filterMap.2 ⟨a, ha, h⟩)]
    · rw [List.dedup_cons_of_notMem ha]
      cases h : f a with
      | none => rw [List.filterMap_cons_none h, List.filterMap_cons_none h, ih]
      | some b =>
        rw [List.filterMap_cons_some h, List.filterMap_cons_some h]
        have e : b ∈ l.dedup.filterMap f ↔ b ∈ l.filterMap f := by simp only [List.mem_filterMap, List.mem_dedup]
        by_cases hb : b ∈ l.filterMap f
        · rw [List.dedup_cons_of_mem hb, List.dedup_cons_of_mem (e.2 hb), ih]
        · rw [List.dedup_cons_of_notMem hb, List.dedup_cons_of_notMem fun h => hb (e.1 h), ih]

/-- Two lists with the same pattern of equal members. -/
theorem dedup_twin {α β : Type*} [DecidableEq α] [DecidableEq β] : ∀ (l : List (α × β)), (∀ x ∈ l, ∀ y ∈ l, x.1 = y.1 ↔ x.2 = y.2) → ∀ (k : ℕ) x, x ∈ l → (l.map Prod.fst).dedup[k]? = some x.1 → (l.map Prod.snd).dedup[k]? = some x.2
  | [], _, _, _, h, _ => by cases h
  | a :: l, h, k, x, hx, hk => by
    have ih := dedup_twin l fun x hx y hy => h x (.tail _ hx) y (.tail _ hy)
    have e : a.1 ∈ l.map Prod.fst ↔ a.2 ∈ l.map Prod.snd := by
      simp only [List.mem_map]
      exact ⟨fun ⟨y, hy, e⟩ => ⟨y, hy, (h y (.tail _ hy) a (.head _)).1 e⟩, fun ⟨y, hy, e⟩ => ⟨y, hy, (h y (.tail _ hy) a (.head _)).2 e⟩⟩
    rw [List.map_cons] at hk ⊢
    by_cases ha : a.1 ∈ l.map Prod.fst
    · rw [List.dedup_cons_of_mem ha] at hk
      rw [List.dedup_cons_of_mem (e.1 ha)]
      rcases List.mem_cons.1 hx with rfl | hx
      · obtain ⟨y, hy, e1⟩ := List.mem_map.1 ha
        rw [← (h y (.tail _ hy) x (.head _)).1 e1]
        exact ih k y hy (hk.trans (congrArg some e1.symm))
      · exact ih k x hx hk
    · rw [List.dedup_cons_of_notMem ha] at hk
      rw [List.dedup_cons_of_notMem fun h => ha (e.2 h)]
      cases k with
      | zero =>
        have e1 : a.1 = x.1 := Option.some.inj hk
        exact congrArg some ((h a (.head _) x hx).1 e1)
      | succ k =>
        rw [List.getElem?_cons_succ] at hk ⊢
        have h1 : x.1 ∈ l.map Prod.fst := List.mem_dedup.1 (List.mem_of_getElem? hk)
        rcases List.mem_cons.1 hx with rfl | hx
        · exact absurd h1 ha
        · exact ih k x hx hk

/-- Two lists whose members have marks at the same places. -/
theorem pairs {α β α' β' : Type*} (f : α → Option β) (g : α' → Option β') : ∀ (l : List α) (l' : List α'), l.length = l'.length → (∀ (p : ℕ) a a', l[p]? = some a → l'[p]? = some a' → ((f a).isSome ↔ (g a').isSome)) →
    ∃ L : List (β × β'), L.map Prod.fst = l.filterMap f ∧ L.map Prod.snd = l'.filterMap g ∧ (∀ x ∈ L, ∃ (p : ℕ) (a : α) (a' : α'), l[p]? = some a ∧ l'[p]? = some a' ∧ f a = some x.1 ∧ g a' = some x.2) ∧
      ∀ (p : ℕ) a a' b b', l[p]? = some a → l'[p]? = some a' → f a = some b → g a' = some b' → (b, b') ∈ L
  | [], [], _, _ => ⟨[], rfl, rfl, by simp, by simp⟩
  | [], _ :: _, h, _ => by cases h
  | _ :: _, [], h, _ => by cases h
  | a :: l, a' :: l', h, h1 => by
    obtain ⟨L, h2, h3, h4, h5⟩ := pairs f g l l' (Nat.succ.inj h) fun p b b' hb hb' => h1 (p + 1) b b' hb hb'
    have h6 := h1 0 a a' rfl rfl
    cases hf : f a with
    | none =>
      have hg : g a' = none := by
        rw [hf] at h6; exact Option.not_isSome_iff_eq_none.1 fun h => absurd (h6.2 h) (by simp)
      refine ⟨L, by rw [List.filterMap_cons_none hf, h2], by rw [List.filterMap_cons_none hg, h3], fun x hx => ?_, fun p c c' b b' q1 q2 q3 q4 => ?_⟩
      · obtain ⟨p, c, c', q1, q2, q3⟩ := h4 x hx; exact ⟨p + 1, c, c', q1, q2, q3⟩
      · cases p with
        | zero => cases Option.some.inj q1; rw [hf] at q3; cases q3
        | succ p => exact h5 p c c' b b' q1 q2 q3 q4
    | some b =>
      obtain ⟨b', hg⟩ := Option.isSome_iff_exists.1 (h6.1 (by rw [hf]; rfl))
      refine ⟨(b, b') :: L, by rw [List.filterMap_cons_some hf, List.map_cons, h2], by rw [List.filterMap_cons_some hg, List.map_cons, h3], fun x hx => ?_, fun p c c' d d' q1 q2 q3 q4 => ?_⟩
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨0, a, a', rfl, rfl, hf, hg⟩
        · obtain ⟨p, c, c', q1, q2, q3⟩ := h4 x hx; exact ⟨p + 1, c, c', q1, q2, q3⟩
      · cases p with
        | zero =>
          cases Option.some.inj q1; cases Option.some.inj q2
          cases Option.some.inj (hf.symm.trans q3); cases Option.some.inj (hg.symm.trans q4); exact .head _
        | succ p => exact .tail _ (h5 p c c' d d' q1 q2 q3 q4)

/-- The place of a sweep among the sweeps of the chart. -/
def rankOf (c : FiniteChartCode) (i : ℕ) : Option ℕ := match (mosaicRequests c.key.requests)[i]? with
  | some (.sweep _ _ _) => some (sweepRank (mosaicRequests c.key.requests) i)
  | _ => none

theorem rankOf_some {c : FiniteChartCode} {i r : ℕ} : rankOf c i = some r ↔ (∃ n t u, (mosaicRequests c.key.requests)[i]? = some (.sweep n t u)) ∧ sweepRank (mosaicRequests c.key.requests) i = r := by
  unfold rankOf
  rcases (mosaicRequests c.key.requests)[i]? with _ | q
  · simp
  · cases q <;> simp

theorem layout_sweeps {c : FiniteChartCode} {b : Fin c.blocks} (hx : ∃ y P m, c.Realized y P m) : (compiledLayout c b).sweeps = ((c.groups.getD b.val []).filterMap (rankOf c)).dedup := by
  obtain ⟨y, P, m, hx⟩ := hx
  let F : SlotRowQuery → Option ℕ := fun q => match q with | .left i => some i | _ => none
  show (c.rows[b].filterMap F).dedup = _
  rw [P878.group_rows hx b, dedup_filterMap, List.filterMap_append]
  have h1 : (transportRows y P c.key.requests m ((c.groups[b.val]?).getD [])).filterMap F = [] := by
    refine List.filterMap_eq_nil_iff.2 fun q hq => ?_
    simp only [transportRows, List.mem_flatMap] at hq
    aesop
  have h2 : ∀ l : List ℕ, (l.flatMap (pieceRows c.key.requests)).filterMap F = l.filterMap (rankOf c) := fun l => by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.flatMap_cons, List.filterMap_append, ih]
      have e : (pieceRows c.key.requests i).filterMap F = (rankOf c i).toList := by
        unfold pieceRows rankOf
        rcases (mosaicRequests c.key.requests)[i]? with _ | q
        · rfl
        · cases q <;> simp [MosaicRequest.isChunk, MosaicRequest.isSweep, F] <;> split_ifs <;> rfl
      rw [e]
      cases h : rankOf c i with
      | none => rw [List.filterMap_cons_none h]; rfl
      | some r => rw [List.filterMap_cons_some h]; rfl
  rw [h1, h2, List.append_nil, List.getD_eq_getElem?_getD]

/-- **Sweep number k is the same piece in both blocks.** -/
theorem sweepAt_twin {c c' : FiniteChartCode} {b : Fin c.blocks} {b' : Fin c'.blocks} (hx : ∃ y P m, c.Realized y P m) (hx' : ∃ y P m, c'.Realized y P m) (hk : blockKinds ⟨c, b⟩ = blockKinds ⟨c', b'⟩)
    (h : ∀ p q k k' l l', SweepAt c b k p → SweepAt c b k' q → SweepAt c' b' l p → SweepAt c' b' l' q → (k = k' ↔ l = l')) {k p : ℕ} (hp : SweepAt c b k p) : SweepAt c' b' k p := by
  have hs := layout_sweeps (b := b) hx
  have hs' := layout_sweeps (b := b') hx'
  -- a piece which is a sweep has a number
  have at_of : ∀ {c : FiniteChartCode} {b : Fin c.blocks}, (∃ y P m, c.Realized y P m) → ∀ {p i r}, (c.groups.getD b.val [])[p]? = some i → rankOf c i = some r → ∃ k, SweepAt c b k p ∧ (compiledLayout c b).sweeps[k]? = some r := by
    intro c b hx p i r h1 h2
    obtain ⟨⟨n, t, u, h3⟩, rfl⟩ := rankOf_some.1 h2
    have h4 : sweepRank (mosaicRequests c.key.requests) i ∈ (compiledLayout c b).sweeps := by
      rw [layout_sweeps hx, List.mem_dedup]; exact List.mem_filterMap.2 ⟨i, List.mem_of_getElem? h1, h2⟩
    obtain ⟨k, hk⟩ := List.getElem?_of_mem h4
    exact ⟨k, ⟨i, n, t, u, h1, h3, hk⟩, hk⟩
  have nd : ∀ {c : FiniteChartCode} {b : Fin c.blocks} {k k' r r' : ℕ}, (compiledLayout c b).sweeps[k]? = some r → (compiledLayout c b).sweeps[k']? = some r' → (r = r' ↔ k = k') := by
    intro c b k k' r r' h1 h2
    have hd : (compiledLayout c b).sweeps.Nodup := by simp only [compiledLayout]; exact List.nodup_dedup _
    constructor
    · rintro rfl
      exact (List.getElem?_inj (List.getElem?_eq_some_iff.1 h1).1 hd).1 (h1.trans h2.symm)
    · rintro rfl; exact Option.some.inj (h1.symm.trans h2)
  have hlen : (c.groups.getD b.val []).length = (c'.groups.getD b'.val []).length := by have := congrArg List.length hk; simpa [blockKinds] using this
  have hkind : ∀ (p : ℕ) i i', (c.groups.getD b.val [])[p]? = some i → (c'.groups.getD b'.val [])[p]? = some i' → ((rankOf c i).isSome ↔ (rankOf c' i').isSome) := fun p i i' h1 h2 => by
    have h3 := congrArg (fun l => l[p]?) hk
    simp only [blockKinds, List.getElem?_map, h1, h2, Option.map_some] at h3
    have h3 := Option.some.inj h3
    unfold rankOf
    rcases h4 : (mosaicRequests c.key.requests)[i]? with _ | q <;> rcases h5 : (mosaicRequests c'.key.requests)[i']? with _ | q' <;> rw [h4, h5] at h3
    · cases h3
    · cases h3
    · have h6 : requestKind q = requestKind q' := congrArg Prod.fst (Option.some.inj h3)
      cases q <;> cases q' <;> first | rfl | (simp [requestKind] at h6)
  obtain ⟨L, h1, h2, h3, h4⟩ := pairs (rankOf c) (rankOf c') _ _ hlen hkind
  obtain ⟨i, n, t, u, g1, g2, g3⟩ := hp
  have g4 : rankOf c i = some (sweepRank (mosaicRequests c.key.requests) i) := rankOf_some.2 ⟨⟨n, t, u, g2⟩, rfl⟩
  obtain ⟨i', g5⟩ : ∃ i', (c'.groups.getD b'.val [])[p]? = some i' := ⟨_, List.getElem?_eq_getElem (hlen ▸ (List.getElem?_eq_some_iff.1 g1).1)⟩
  obtain ⟨r', g6⟩ := Option.isSome_iff_exists.1 ((hkind p i i' g1 g5).1 (by rw [g4]; rfl))
  have hL := h4 p i i' _ _ g1 g5 g4 g6
  have key := dedup_twin L (fun x hx1 y hy1 => by
    obtain ⟨p1, a, a', e1, e2, e3, e4⟩ := h3 x hx1
    obtain ⟨p2, d, d', f1, f2, f3, f4⟩ := h3 y hy1
    obtain ⟨k1, r1, r2⟩ := at_of hx e1 e3
    obtain ⟨k2, r3, r4⟩ := at_of hx f1 f3
    obtain ⟨k3, r5, r6⟩ := at_of hx' e2 e4
    obtain ⟨k4, r7, r8⟩ := at_of hx' f2 f4
    rw [nd r2 r4, nd r6 r8]
    exact h p1 p2 k1 k2 k3 k4 r1 r3 r5 r7) k _ hL (by rw [h1, ← hs]; exact g3)
  rw [h2, ← hs'] at key
  obtain ⟨⟨n', t', u', g7⟩, g8⟩ := rankOf_some.1 g6
  exact ⟨i', n', t', u', g5, g7, by rw [g8]; exact key⟩

end CriticalFK.P2024
