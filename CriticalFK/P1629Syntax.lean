import CriticalFK.P1629Normal
import CriticalFK.P1311Coords

/-! P1629: the first schedule has the normal form (`NormalQ`), and every jump of it has a child with a request (`FilledAt`). Only lists. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1629
open I01 P873 P865
open P872 (Cut)

/-! ### Names -/

theorem child_inj {a a' : S12.Address} {s s' : ℕ} (h : child a s = child a' s') : a = a' ∧ s = s' := by
  have h1 : a = a' := by
    have hl := congrArg List.length h
    rw [child_length, child_length] at hl
    rw [← child_take a s, ← child_take a' s', h]
    congr 1; omega
  subst h1
  refine ⟨rfl, ?_⟩
  unfold child at h
  split_ifs at h <;> simpa using h

theorem child_not_red (a : S12.Address) (s : ℕ) : child a s ≠ [0] := by
  unfold child
  split_ifs with h
  · simp
  · intro h1
    have := congrArg List.length h1
    simp at this
    exact h this

/-- What a grown list contains. `K` is the cutoff in the names of the children. -/
structure Facts (Q : S12.Address → ℚ → ℚ → Prop) (n : S12.Address) (L : List Named) (K : S12.Address → ℚ) : Prop where
  pos : ∀ a, 0 < K a
  block : ∀ e ∈ L, ∃ (κ : ℚ) (D : ℕ) (cuts : List Cut), 0 < D ∧ Q e.1 κ (K e.1) ∧ e.2 = keyedBlock (ownKeys e.1) e.1 κ D cuts ∧
    ∀ s, s ∈ kidLabels (K e.1) cuts ↔ child e.1 s ∈ L.map Prod.fst
  parent : ∀ a ∈ L.map Prod.fst, a = n ∨ ∃ b s, a = child b s ∧ b ∈ L.map Prod.fst
  nodup : (L.map Prod.fst).Nodup
  start : ∀ a ∈ L.map Prod.fst, n.length ≤ a.length ∧ a.take n.length = n
  self : n ∈ L.map Prod.fst

theorem Grown.facts {Q : S12.Address → ℚ → ℚ → Prop} {n L} (h : Grown Q n L) : ∃ K, Facts Q n L K := by
  induction h with
  | @node n κ κ' D cuts B h h' hD hd hQ hB ih =>
    choose! K hK using ih
    let K' : S12.Address → ℚ := fun a => if a = n then κ' else if h : ∃ s ∈ kidLabels κ' cuts, a ∈ (B s).map Prod.fst then K h.choose a else 1
    have below : ∀ s ∈ kidLabels κ' cuts, ∀ a ∈ (B s).map Prod.fst, n.length < a.length ∧ a.take (n.length + 1) = child n s := fun s hs a ha => by
      have := (hK s hs).start a ha
      rw [child_length] at this
      exact ⟨this.1, this.2⟩
    have uniq : ∀ s ∈ kidLabels κ' cuts, ∀ s' ∈ kidLabels κ' cuts, ∀ a, a ∈ (B s).map Prod.fst → a ∈ (B s').map Prod.fst → s = s' :=
      fun s hs s' hs' a h1 h2 => (child_inj ((below s hs a h1).2.symm.trans (below s' hs' a h2).2)).2
    have eK : ∀ s ∈ kidLabels κ' cuts, ∀ a ∈ (B s).map Prod.fst, K' a = K s a := fun s hs a ha => by
      have h1 : a ≠ n := by rintro rfl; exact absurd (below s hs _ ha).1 (lt_irrefl _)
      have h2 : ∃ s ∈ kidLabels κ' cuts, a ∈ (B s).map Prod.fst := ⟨s, hs, ha⟩
      simp only [K', h1, ite_false, h2, dite_true]
      rw [uniq _ h2.choose_spec.1 s hs a h2.choose_spec.2 ha]
    have mem : ∀ a, a ∈ (graft n (keyedBlock (ownKeys n) n κ D cuts) (kidLabels κ' cuts) B).map Prod.fst ↔
        a = n ∨ ∃ s ∈ kidLabels κ' cuts, a ∈ (B s).map Prod.fst := fun a => by
      constructor
      · intro ha
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
        rcases mem_graft.1 he with rfl | ⟨s, hs, he⟩
        · exact .inl rfl
        · exact .inr ⟨s, hs, List.mem_map.2 ⟨e, he, rfl⟩⟩
      · rintro (rfl | ⟨s, hs, ha⟩)
        · simp [graft]
        · obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
          exact List.mem_map.2 ⟨e, mem_graft.2 (.inr ⟨s, hs, he⟩), rfl⟩
    refine ⟨K', fun a => ?_, fun e he => ?_, fun a ha => ?_, ?_, fun a ha => ?_, (mem _).2 (.inl rfl)⟩
    · simp only [K']
      split_ifs with h1 h2
      · exact h'
      · exact (hK _ h2.choose_spec.1).pos a
      · exact one_pos
    · rcases mem_graft.1 he with rfl | ⟨s, hs, he⟩
      · have e1 : K' n = κ' := by simp [K']
        refine ⟨κ, D, cuts, hD, by rw [e1]; exact hQ, rfl, fun s => ?_⟩
        rw [e1, mem]
        constructor
        · exact fun hs => .inr ⟨s, hs, (hK s hs).self⟩
        · rintro (h1 | ⟨s', hs', h1⟩)
          · exact absurd (congrArg List.length (show child n s = n from h1)) (by rw [child_length]; omega)
          · have := (below s' hs' _ h1).2
            rw [← child_length n s, List.take_length] at this
            exact (child_inj this).2 ▸ hs'
      · obtain ⟨κ1, D1, cuts1, b1, b2, b3, b4⟩ := (hK s hs).block e he
        have hem : e.1 ∈ (B s).map Prod.fst := List.mem_map.2 ⟨e, he, rfl⟩
        have e1 := eK s hs _ hem
        refine ⟨κ1, D1, cuts1, b1, by rw [e1]; exact b2, b3, fun t => ?_⟩
        rw [e1, b4, mem]
        constructor
        · exact fun ht => .inr ⟨s, hs, ht⟩
        · rintro (h1 | ⟨s', hs', h1⟩)
          · have h2 := congrArg List.length h1
            rw [child_length] at h2
            have := (below s hs _ hem).1
            omega
          · have h2 := (below s' hs' _ h1).2
            have h3 : (child e.1 t).take (n.length + 1) = e.1.take (n.length + 1) := by
              have h4 := (below s hs _ hem).1
              conv_rhs => rw [← child_take e.1 t, List.take_take, min_eq_left h4]
            rw [h3, (below s hs _ hem).2] at h2
            exact (child_inj h2).2 ▸ h1
    · rcases (mem a).1 ha with rfl | ⟨s, hs, ha⟩
      · exact .inl rfl
      · right
        rcases (hK s hs).parent a ha with rfl | ⟨b, t, rfl, hb⟩
        · exact ⟨n, s, rfl, (mem _).2 (.inl rfl)⟩
        · exact ⟨b, t, rfl, (mem _).2 (.inr ⟨s, hs, hb⟩)⟩
    · rw [graft, List.map_cons, List.nodup_cons, List.map_flatMap]
      refine ⟨fun h1 => ?_, List.nodup_flatMap.2 ⟨fun s hs => (hK s (Finset.mem_toList.1 hs)).nodup, ?_⟩⟩
      · obtain ⟨s, hs, h1⟩ := List.mem_flatMap.1 h1
        exact lt_irrefl _ (below s (Finset.mem_toList.1 hs) _ h1).1
      · refine (Finset.nodup_toList _).pairwise_of_forall_ne fun s hs s' hs' hne => ?_
        rw [Function.onFun, List.disjoint_left]
        exact fun a h1 h2 => hne (uniq s (Finset.mem_toList.1 hs) s' (Finset.mem_toList.1 hs') a h1 h2)
    · rcases (mem a).1 ha with rfl | ⟨s, hs, ha⟩
      · exact ⟨le_rfl, List.take_length⟩
      · obtain ⟨h1, h2⟩ := below s hs a ha
        refine ⟨h1.le, ?_⟩
        have : a.take n.length = (a.take (n.length + 1)).take n.length := by rw [List.take_take, min_eq_left (Nat.le_succ _)]
        rw [this, h2, child_take]

/-! ### One block in the long schedule -/

/-- The cut number `i` of a ring word, after both changes of names. -/
def cutT (σ θ : ℕ → ℕ) (D i : ℕ) : MosaicTime := renTime σ id (renTime id θ (P873.ringCut D i))

theorem cutT_zero (σ θ D) : cutT σ θ D 0 = .start := by simp [cutT, P873.ringCut, renTime]

theorem cutT_last (σ θ : ℕ → ℕ) {D : ℕ} (h : 0 < D) : cutT σ θ D D = .stop := by simp [cutT, P873.ringCut, renTime, h.ne']

/-- The slices of a ring follow each other. -/
theorem slices_of {q : MosaicRequests} {mk : MosaicTime → MosaicTime → MosaicRequest} {T : ℕ → MosaicTime} {N : ℕ} {τ : ℕ → ℕ}
    (h0 : T 0 = .start) (h : ∀ i < N, q[τ i]? = some (mk (T i) (T (i + 1)))) :
    ∀ k ≤ N, ∃ C, Slices q mk (T k) C ∧ ∀ i < k, τ i ∈ C
  | 0, _ => ⟨[], h0 ▸ .nil, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | k + 1, hk => by
    obtain ⟨C, h1, h2⟩ := slices_of h0 h k (by omega)
    refine ⟨τ k :: C, .slice h1 (h k hk), fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact List.mem_cons_of_mem _ (h2 i hi)
    · exact List.mem_cons_self

/-- What the walk through a schedule has collected. -/
structure Collected (Q : MosaicRequests) (n : S12.Address) (κ : ℚ) (q : MosaicRequests) (τ : ℕ → ℕ) (S J : List ℕ) : Prop where
  sweep : ∀ i t u, q[i]? = some (.sweep n t u) → τ i ∈ S
  bridge : ∀ i κ', q[i]? = some (.bridge n κ') → τ i ∈ J
  chunk : ∀ i t u, q[i]? = some (.chunk n κ t u) → ∃ C, τ i ∈ C ∧ Slices Q (.chunk n κ) .stop C ∧ ∃ i' ∈ C, i' ∈ J

theorem walk_schedule {Q : MosaicRequests} {σ : ℕ → ℕ} {g : ℕ → ℕ → ℕ} {n : S12.Address} {κ : ℚ} {D : ℕ} (hD : 0 < D) :
    ∀ (cs : List Cut) (prev : MosaicTime) (o m : ℕ) (S J : List ℕ), Chained Q n (renTime σ id prev) S J →
      (∀ i r, (schedule g n κ D prev o m cs)[i]? = some r → Q[σ (o + i)]? = some (renReq σ id r)) →
      ∃ S' J', Served Q n S' J' ∧ S ⊆ S' ∧ J ⊆ J' ∧ Collected Q n κ (schedule g n κ D prev o m cs) (fun i => σ (o + i)) S' J'
  | [], prev, o, m, S, J, hc, hq => by
    refine ⟨S, J, ⟨σ o, _, hq 0 _ rfl, hc⟩, List.Subset.refl _, List.Subset.refl _, ?_⟩
    constructor <;> intro i <;> rcases i with - | i <;> simp [schedule]
  | .time lo hi :: cs, prev, o, m, S, J, hc, hq => by
    have h0 := hq 0 _ rfl
    obtain ⟨S', J', h1, h2, h3, h4⟩ := walk_schedule hD cs (.mark lo hi (g 0 m)) (o + 1) (m + 1) (σ o :: S) J (.sweep hc h0)
      fun i r hr => by rw [show o + 1 + i = o + (i + 1) by omega]; exact hq (i + 1) r hr
    refine ⟨S', J', h1, fun a ha => h2 (List.mem_cons_of_mem _ ha), h3, ?_⟩
    have e : ∀ i, σ (o + (i + 1)) = σ (o + 1 + i) := fun i => by congr 1; omega
    constructor
    · rintro (- | i) t u h
      · exact h2 List.mem_cons_self
      · simp only [e]; exact h4.sweep i t u h
    · rintro (- | i) κ' h
      · simp [schedule] at h
      · simp only [e]; exact h4.bridge i κ' h
    · rintro (- | i) t u h
      · simp [schedule] at h
      · simp only [e]; exact h4.chunk i t u h
  | .jump f ρ :: cs, prev, o, m, S, J, hc, hq => by
    have h0 := hq 0 _ rfl
    set A := jumpAt (g (m + 1)) n κ D f with hA
    have hlen : 0 < A.length := by rw [hA, jumpAt_length]; split_ifs <;> omega
    have hget : ∀ i, (schedule g n κ D prev o m (.jump f ρ :: cs))[i + 1]? = (A ++ schedule g n κ D (.afterJump (o + 1)) (o + 1 + A.length) (m + 1) cs)[i]? :=
      fun i => rfl
    have hj : ∀ i r, A[i]? = some r → Q[σ (o + 1 + i)]? = some (renReq σ id r) := fun i r hr => by
      rw [show o + 1 + i = o + (i + 1) by omega]
      refine hq (i + 1) r ?_
      rw [hget, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hr).1]
      exact hr
    have hfirst : A[0]? = some A[0] := List.getElem?_eq_getElem hlen
    obtain ⟨j1, j2, -, -⟩ := jumpAt_plainly (List.mem_of_getElem? hfirst)
    have hc' : Chained Q n (renTime σ id (.afterJump (o + 1))) (σ o :: S) (σ (o + 1) :: J) :=
      .jump (.sweep hc h0) (hj 0 _ hfirst) (by rw [renReq_isJump]; exact j2) (by rw [renReq_address]; exact j1)
    obtain ⟨S', J', h1, h2, h3, h4⟩ := walk_schedule hD cs (.afterJump (o + 1)) (o + 1 + A.length) (m + 1) _ _ hc'
      fun i r hr => by
        rw [show o + 1 + A.length + i = o + (A.length + i + 1) by omega]
        refine hq (A.length + i + 1) r ?_
        rw [hget, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
        exact hr
    have cases' : ∀ i r, (schedule g n κ D prev o m (.jump f ρ :: cs))[i + 1]? = some r → A[i]? = some r ∨
        ∃ k, i = A.length + k ∧ (schedule g n κ D (.afterJump (o + 1)) (o + 1 + A.length) (m + 1) cs)[k]? = some r := fun i r h => by
      rw [hget] at h
      rcases Nat.lt_or_ge i A.length with hi | hi
      · rw [List.getElem?_append_left hi] at h; exact .inl h
      · rw [List.getElem?_append_right hi] at h; exact .inr ⟨i - A.length, by omega, h⟩
    have e : ∀ k, σ (o + (A.length + k + 1)) = σ (o + 1 + A.length + k) := fun k => by congr 1; omega
    refine ⟨S', J', h1, fun a ha => h2 (List.mem_cons_of_mem _ ha), fun a ha => h3 (List.mem_cons_of_mem _ ha), ?_⟩
    constructor
    · rintro (- | i) t u h
      · exact h2 List.mem_cons_self
      · rcases cases' i _ h with h' | ⟨k, rfl, h'⟩
        · rcases mem_jumpAt (List.mem_of_getElem? h') with ⟨-, _, -, h⟩ | ⟨-, h⟩ <;> cases h
        · simp only [e]; exact h4.sweep k t u h'
    · rintro (- | i) κ' h
      · simp [schedule] at h
      · rcases cases' i _ h with h' | ⟨k, rfl, h'⟩
        · cases f with
          | true => rcases mem_jumpAt (List.mem_of_getElem? h') with ⟨-, _, -, h⟩ | ⟨h, -⟩ <;> cases h
          | false =>
            have : i = 0 := by
              have := (List.getElem?_eq_some_iff.1 h').1
              rw [hA, jumpAt_length] at this
              simpa using this
            subst this
            exact h3 List.mem_cons_self
        · simp only [e]; exact h4.bridge k κ' h'
    · rintro (- | i) t u h
      · simp [schedule] at h
      · rcases cases' i _ h with h' | ⟨k, rfl, h'⟩
        · cases f with
          | false => rcases mem_jumpAt (List.mem_of_getElem? h') with ⟨h, -⟩ | ⟨-, h⟩ <;> cases h
          | true =>
            have hAi : ∀ k < D, A[k]? = some (.chunk n κ (renTime id (g (m + 1)) (P873.ringCut D k)) (renTime id (g (m + 1)) (P873.ringCut D (k + 1)))) := fun k hk => by
              rw [hA, P873.jumpAt, jumpRequests, ite_eq_left rfl, List.map_map, List.getElem?_map, List.getElem?_range hk]
              rfl
            obtain ⟨C, c1, c2⟩ := slices_of (q := Q) (mk := .chunk n κ) (T := cutT σ (g (m + 1)) D) (τ := fun k => σ (o + 1 + k)) (N := D)
              (cutT_zero ..) (fun k hk => hj k _ (hAi k hk)) D le_rfl
            rw [cutT_last _ _ hD] at c1
            have hi : i < D := by
              have := (List.getElem?_eq_some_iff.1 h').1
              rw [hA, jumpAt_length] at this
              simpa using this
            refine ⟨C, ?_, c1, σ (o + 1 + 0), c2 0 hD, h3 List.mem_cons_self⟩
            have := c2 i hi
            simpa [show o + (i + 1) = o + 1 + i by omega] using this
        · simp only [e]; exact h4.chunk k t u h'

/-- The jumps of a schedule with their ranks. -/
theorem schedule_jump {g : ℕ → ℕ → ℕ} {n : S12.Address} {κ : ℚ} {D : ℕ} : ∀ (cs : List Cut) (prev : MosaicTime) (o m i : ℕ) (r : MosaicRequest),
    (schedule g n κ D prev o m cs)[i]? = some r →
      (r.isJump = true → ∃ f ρ, .jump f ρ ∈ cs ∧ (ranks D cs)[i]? = some ρ ∧
        ((f = false ∧ r = .bridge n κ) ∨ f = true ∧ ∃ t u, r = .chunk n κ t u)) ∧ (∀ a κ', r ≠ .face a κ')
  | [], prev, o, m, i, r, h => by
    rcases i with - | i <;> simp [schedule] at h
    subst h; simp [MosaicRequest.isJump]
  | .time lo hi :: cs, prev, o, m, i, r, h => by
    rcases i with - | i
    · simp [schedule] at h; subst h; simp [MosaicRequest.isJump]
    · obtain ⟨h1, h2⟩ := schedule_jump cs _ _ _ i r h
      refine ⟨fun hj => ?_, h2⟩
      obtain ⟨f, ρ, h3, h4⟩ := h1 hj
      exact ⟨f, ρ, List.mem_cons_of_mem _ h3, h4⟩
  | .jump f ρ :: cs, prev, o, m, i, r, h => by
    rcases i with - | i
    · simp [schedule] at h; subst h; simp [MosaicRequest.isJump]
    · simp only [schedule, List.getElem?_cons_succ] at h
      have hl := jumpAt_length (g (m + 1)) n κ D f
      rcases Nat.lt_or_ge i (jumpAt (g (m + 1)) n κ D f).length with hi | hi
      · rw [List.getElem?_append_left hi] at h
        have hr : (ranks D (.jump f ρ :: cs))[i + 1]? = some ρ := by
          simp only [ranks, List.getElem?_cons_succ]
          rw [List.getElem?_append_left (by rw [List.length_replicate, ← hl]; exact hi), List.getElem?_replicate, ite_eq_left (by rw [← hl]; exact hi)]
        rcases mem_jumpAt (List.mem_of_getElem? h) with ⟨h1, j, -, rfl⟩ | ⟨h1, rfl⟩
        · exact ⟨fun _ => ⟨f, ρ, List.mem_cons_self, hr, .inr ⟨h1, _, _, rfl⟩⟩, fun _ _ h => by cases h⟩
        · exact ⟨fun _ => ⟨f, ρ, List.mem_cons_self, hr, .inl ⟨h1, rfl⟩⟩, fun _ _ h => by cases h⟩
      · rw [List.getElem?_append_right hi] at h
        obtain ⟨h1, h2⟩ := schedule_jump cs _ _ _ _ r h
        refine ⟨fun hj => ?_, h2⟩
        obtain ⟨f', ρ', h3, h4, h5⟩ := h1 hj
        refine ⟨f', ρ', List.mem_cons_of_mem _ h3, ?_, h5⟩
        simp only [ranks, List.getElem?_cons_succ]
        rw [List.getElem?_append_right (by rw [List.length_replicate, ← hl]; exact hi), List.length_replicate, ← hl]
        exact h4

end CriticalFK.P1629
