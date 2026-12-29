import CriticalFK.P1597Foot
import CriticalFK.P1302Plan

/-! P1597: `P1302.Gap5`, nothing is forgotten in a good chart. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1597
open I01 S03 P873 P872 P865 P1302

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

abbrev rd (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (i : ℕ) (r : MosaicRequest) :=
  readMosaicPiece x P (mosaicRequests c.key.requests) m i r

theorem piece_mem {i r} (h : (mosaicRequests c.key.requests)[i]? = some r) :
    rd c x P m i r ∈ finiteMosaicPieces x P c.key.requests m := by
  refine List.mem_of_getElem? (i := i) ?_
  rw [pieces_get, pieceAt, h]; rfl

theorem lively_of (h : LiveSweeps (finiteMosaicPieces x P c.key.requests m)) :
    Lively x P (mosaicRequests c.key.requests) m := by
  intro i r hi hr
  exact h _ (piece_mem hi) (by rw [request_eq]; exact hr)

theorem foldr_max_le {l : List ℕ} {n : ℕ} (h : ∀ k ∈ l, k ≤ n) : l.foldr max 0 ≤ n := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.foldr_cons]
    exact max_le (h a List.mem_cons_self) (ih fun k hk => h k (List.mem_cons_of_mem _ hk))

/-- An entered step is seen. -/
theorem entered_lt {a : S12.Address} {l : ℕ} (h : l ∈ entered c x a) : l < stopStep c x P m a :=
  Nat.lt_of_succ_le (le_foldr_max (List.mem_append_right _ (List.mem_map.mpr ⟨l, h, rfl⟩)))

/-- The terminal is the last piece of its caller. -/
theorem stop_terminal (A : Adm x P (mosaicRequests c.key.requests) m)
    (hL : Lively x P (mosaicRequests c.key.requests) m) {j a t}
    (hj : (mosaicRequests c.key.requests)[j]? = some (.terminal a t)) :
    stopStep c x P m a = (rd c x P m j (.terminal a t)).first := by
  refine le_antisymm (foldr_max_le fun k hk => ?_) ?_
  · rcases List.mem_append.mp hk with h | h
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
      obtain ⟨hp, ha⟩ := List.mem_filter.mp hp
      rw [decide_eq_true_eq] at ha
      obtain ⟨i, hi, he⟩ := piece_read hp
      by_cases hij : i = j
      · subst hij
        have hr := Option.some.inj (hi.symm.trans hj)
        rw [he, hr]
        exact le_rfl
      have hs := A.separate i _ j _ hi hj hij
      rw [← he] at hs
      have h0 : (∀ b, p.request ≠ .fresh b) → (∀ t u, p.request ≠ .central t u) →
          p.last ≤ (rd c x P m j (.terminal a t)).first := by
        intro h1 h2
        unfold MosaicPiece.Separate at hs
        rw [request_eq] at hs
        generalize hr : p.request = r at hs h1 h2 ha
        cases r with
        | fresh b => exact absurd rfl (h1 b)
        | central t u => exact absurd rfl (h2 t u)
        | terminal b t' => exact absurd ha hs
        | sweep | bridge | face | chunk => exact hs ha
      by_cases h1 : ∃ b, p.request = .fresh b
      · obtain ⟨b, h1⟩ := h1
        rw [he, h1]; exact Nat.zero_le _
      by_cases h2 : ∃ t u, p.request = .central t u
      · obtain ⟨t', u', h2⟩ := h2
        rw [he, h2]; exact Nat.zero_le _
      exact h0 (fun b h => h1 ⟨b, h⟩) fun t u h => h2 ⟨t, u, h⟩
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp h
      exact terminal_free A hL rfl hl hj
  · have h := last_le_stop (c := c) (piece_mem (x := x) (P := P) (m := m) hj)
    rw [request_eq] at h
    exact h

/-- **The owner of a triangle of a step.** The step is covered by a piece of its caller, or entered. -/
theorem step_owner (A : Adm x P (mosaicRequests c.key.requests) m)
    (hL : Lively x P (mosaicRequests c.key.requests) m) {a : S12.Address} {l : ℕ}
    (hl : l < stopStep c x P m a) (ho : Occurs (mosaicRequests c.key.requests) a) {t}
    (ht : (.inl t : TutteSide (ST1.representative x.2.1.1.1)) ∈ At x a l) :
    l ∈ entered c x a ∨ ∃ i r, (mosaicRequests c.key.requests)[i]? = some r ∧ r.address = a ∧
      (r.isSweep = true ∨ r.isJump = true) ∧ (rd c x P m i r).first ≤ l ∧ l < (rd c x P m i r).last := by
  obtain ⟨ca, hca⟩ : ∃ ca, mosaicCaller x a = some ca := by
    obtain ⟨z, e, hz, -⟩ := ht
    cases h : mosaicCaller x a with
    | none => simp [mosaicState, h] at hz
    | some ca => exact ⟨ca, rfl⟩
  have hself : ∀ {n : S12.Address} {l l' : ℕ} {d ca} (_ : mosaicCaller x n = some ca),
      d ∈ At x n l → d ∈ At x n l' → l = l' := by
    intro n l l' d ca hn h1 h2
    by_contra h
    exact disjoint_left.mp (at_disj hn h) h1 h2
  have hna := st_sub hca _ (at_sub _ ht)
  obtain ⟨i, r, hi, hcell⟩ := A.cover (centreOf x t)
  have hv := A.valid i r hi
  by_cases hr : IsCentral r
  · exfalso
    obtain ⟨u, v, rfl⟩ := hr
    obtain ⟨pair, hp⟩ := cut_of hca
    exact (P874.central_split x hp).2.2.2 _ _ t hcell (in_roots hp hca hna)
  obtain ⟨cr, hcr⟩ := caller_of hv hr
  have hcase := centre_cases hv hr hcell
  have hin : (.inl t : TutteSide (ST1.representative x.2.1.1.1)) ∈ nameDarts x r.address := by
    rcases hcase with ⟨-, l', -, -, h⟩ | ⟨-, h⟩ | ⟨-, e1, -, h, -⟩
    · exact st_sub hcr _ (at_sub _ h)
    · exact st_sub hcr _ h
    · exact st_sub hcr _ (at_sub _ h)
  have hrm : r ∈ mosaicRequests c.key.requests := List.mem_of_getElem? hi
  by_cases heq : a = r.address
  · subst heq
    refine .inr ⟨i, r, hi, rfl, ?_⟩
    rcases hcase with ⟨⟨u, v, hk⟩, l', h1, h2, h3⟩ | ⟨⟨u, hk⟩, h3⟩ | ⟨hj, e1, h1, h2, -⟩
    · obtain rfl := hself hca ht h3
      exact ⟨.inl (by rw [hk]; rfl), h1, h2⟩
    · exfalso
      have hs := stop_terminal A hL (hi.trans (congrArg some hk))
      rw [← hk] at hs
      exact disjoint_left.mp (at_st hca (hl.trans_eq hs)) ht h3
    · have hf := hself hca ht h2
      obtain ⟨-, -, -, -, h3, -⟩ := jump_read hca hj rfl hv
      exact ⟨.inr hj, hf.ge, by rw [h3, ← hf]; exact Nat.lt_succ_self _⟩
  rcases nest A.unique ho ⟨r, hrm, hr, .refl⟩ hca hcr with h | h | h
  · -- the piece belongs to a caller below
    rcases Relation.ReflTransGen.cases_head h with h' | ⟨w, ⟨s, rfl⟩, hw⟩
    · exact absurd h' heq
    · obtain ⟨d, hd, hsub⟩ := under_some hw hcr
      obtain ⟨l', e', hl', he', hn⟩ := mem_entered hrm hw hd
      have h1 := hsub hin
      rw [hn] at h1
      obtain rfl := hself hca ht (child_at hca he' h1)
      exact .inl hl'
  · -- the piece belongs to a caller above
    exfalso
    rcases Relation.ReflTransGen.cases_head h with h' | ⟨w, ⟨s, rfl⟩, hw⟩
    · exact absurd h'.symm heq
    · obtain ⟨d, hd, hsub⟩ := under_some hw hca
      obtain ⟨r1, hr1, -, hu1⟩ := ho
      obtain ⟨l', e', hl', he', hn⟩ := mem_entered hr1 (hw.trans hu1) hd
      have h1 := hsub hna
      rw [hn] at h1
      have h2 := child_at hcr he' h1
      rcases hcase with ⟨⟨u, v, hk⟩, l2, h3, h4, h5⟩ | ⟨⟨u, hk⟩, h3⟩ | ⟨-, e1, h3, h4, h5⟩
      · obtain rfl := hself hcr h5 h2
        rw [hk] at h3 h4
        exact absurd (sweep_free A hL rfl hl' (hi.trans (congrArg some hk)) h3) (not_le.mpr h4)
      · have hs := terminal_free A hL rfl hl' (hi.trans (congrArg some hk))
        rw [← hk] at hs
        exact disjoint_left.mp (at_st hcr hs) h2 h3
      · obtain rfl := hself hcr h4 h2
        obtain rfl := Option.some.inj (h3.symm.trans he')
        exact h5 h1
  · exact (disjoint_left.mp h hna hin).elim

/-- A detached disk with a triangle has a flag. -/
theorem volume_flag {n : ℕ+} {M : ST1.Decorated n} {D : EmbeddedDisk M} (hD : Exact D)
    (h : diskVolume D.filling.2 ≠ 0) : ∃ t, (.inl t : TutteSide M) ∈ range D.dart := by
  have h1 := P84.crossed_card D.filling.2
  by_contra hn
  have h2 : IsEmpty {d // diskCrossed D.filling.2 d} := ⟨fun d => hn (by
    obtain ⟨t, ht⟩ := (hD.2.1 d.1).1 d.2
    exact ⟨t, d.1, ht⟩)⟩
  rw [Nat.card_of_isEmpty] at h1
  omega

/-- A caller with a seen step has a request which is not central. -/
theorem occurs_of_seen (A : Adm x P (mosaicRequests c.key.requests) m) {a : S12.Address}
    {l : ℕ} (hl : l < stopStep c x P m a) : Occurs (mosaicRequests c.key.requests) a := by
  by_contra hn
  have h0 : ∀ r ∈ mosaicRequests c.key.requests, Under a r.address → IsCentral r := fun r hr hu => by
    by_contra h; exact hn ⟨r, hr, h, hu⟩
  have : stopStep c x P m a ≤ 0 := by
    refine foldr_max_le fun k hk => ?_
    rcases List.mem_append.mp hk with h | h
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
      obtain ⟨hp, hpa⟩ := List.mem_filter.mp hp
      rw [decide_eq_true_eq] at hpa
      obtain ⟨i, hi, he⟩ := piece_read hp
      obtain ⟨t, u, h1⟩ := h0 _ (List.mem_of_getElem? hi) (by rw [hpa]; exact .refl)
      rw [he, h1]; exact le_rfl
    · obtain ⟨l', hl', -⟩ := List.mem_map.mp h
      obtain ⟨s, e, i, r, -, hi, hr, -, hu, -⟩ := entered_data A rfl hl'
      exact absurd (h0 r (List.mem_of_getElem? hi) (.head ⟨s, rfl⟩ hu)) hr
  omega

theorem ring_of_jump {r : MosaicRequest} (h : r.isJump = true) : isRing r = true ∨ ∃ a ε, r = .bridge a ε := by
  cases r <;> simp_all [MosaicRequest.isJump, isRing]

/-- The central cut exists. -/
theorem cut_exists (A : Adm x P (mosaicRequests c.key.requests) m) :
    ∃ pair, embeddedCut (markedLoop x) = some pair := by
  obtain ⟨i, r, hr, -⟩ := A.cover (centreOf x x.2.2)
  have hv := A.valid i r hr
  by_cases hc : IsCentral r
  · obtain ⟨t, u, rfl⟩ := hc
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hv.2.1
    change mosaicState x [] 0 = some z at hz
    cases hn : mosaicCaller x [] with
    | none => simp [mosaicState, hn] at hz
    | some c => exact cut_of hn
  · exact cut_of (caller_of hv hc).choose_spec

/-- **Nothing is forgotten**; only admissibility and `LiveSweeps` are used. -/
theorem filled_of (H : finiteMosaicAdmissible x P c.key.requests m)
    (hS : LiveSweeps (finiteMosaicPieces x P c.key.requests m)) : Filled c x P m := by
  have A := adm_of H
  have hL := lively_of hS
  refine ⟨fun a _ i e he hi hno hen => ?_, fun i hi => ?_, ?_, ?_, ?_⟩
  · have hocc := occurs_of_seen A hi
    have key : ∀ t, (.inl t : TutteSide (ST1.representative x.2.1.1.1)) ∉ At x a i := by
      intro t ht
      rcases step_owner A hL hi hocc ht with h | ⟨j, r, hj, hra, hk, h1, h2⟩
      · exact hen h
      · refine hno _ (piece_mem hj) ?_ ?_ ⟨h1, h2⟩ <;> rw [request_eq]
        · exact hra
        · exact hk
    obtain ⟨ca, hca⟩ : ∃ ca, mosaicCaller x a = some ca := by
      cases h : mosaicCaller x a with
      | none => simp [mosaicTrace, h] at he
      | some ca => exact ⟨ca, rfl⟩
    obtain ⟨z, hz, hpe, hx, -, -⟩ := step_data hca he
    constructor
    · cases hs : e.step with
      | bridge s j => exact ⟨s, j, rfl⟩
      | face s runs =>
        exfalso
        have h0 : 0 < runs.length := by
          have h1 := hpe.2.2.2.1
          rw [hs] at h1
          exact (Option.ite_none_right_eq_some.mp h1).1.1
        obtain ⟨t, ht⟩ := ring_letter hpe hx hs h0
        refine key t (exposed_at hca he hz ?_).1
        unfold exposedOperation
        rw [hs]
        exact Or.inl (slice_outer hs _ _ (ht ⟨P874.centre, rfl⟩))
    · by_contra hv
      obtain ⟨t, ht⟩ := volume_flag (exact_event hx hpe).1 hv
      exact key t (child_at hca he ht)
  · obtain ⟨pair, hp⟩ := cut_exists A
    obtain ⟨k, rfl⟩ := (central_panel hp).2.2.1 i hi
    obtain ⟨j, hj, h⟩ := central_full A hp k
    obtain ⟨t, u, hj⟩ := mem_centrals.mp hj
    rw [span_eq hj] at h
    exact ⟨_, piece_mem hj, ⟨t, u, request_eq _ _⟩, Finset.mem_Ico.mp h⟩
  · intro p hp hj e he s runs hs o ho
    obtain ⟨i, hi, hpe⟩ := piece_read hp
    have hv := A.valid i _ hi
    have hR : isRing p.request = true := by
      rcases ring_of_jump hj with h | ⟨a, ε, h⟩
      · exact h
      · exfalso
        rw [h] at hv hpe
        obtain ⟨e', s', j', hev, hs', -⟩ := bridge_kind hv
        rw [hpe, hev, List.mem_singleton] at he
        subst he
        rw [hs] at hs'; cases hs'
    obtain ⟨-, e', -, -, -, -, he', -, hev, -⟩ := ring_read hR hv
    have hee : e = e' := by
      rw [hpe] at he
      exact List.mem_singleton.mp (hev ▸ he)
    subst hee
    obtain ⟨i', r', hi', h1, h2, h3, h4, h5⟩ := ring_full A (mem_rings.mpr ⟨_, hi, hR, rfl⟩)
      (by rw [firstAt_eq hi]; exact he') hs ho
    rw [firstAt_eq hi, firstAt_eq hi', ← hpe] at h3
    refine ⟨_, piece_mem hi', ?_, ?_, h3, h4, h5⟩ <;> rw [request_eq]
    · exact h2
    · exact (ring_jump h1).1
  · intro p hp a t hr
    obtain ⟨i, hi, hpe⟩ := piece_read hp
    rw [hr] at hi hpe
    rw [hpe]
    exact stop_terminal A hL hi
  · rintro a - l hl p hp ha hk ⟨h1, h2⟩
    obtain ⟨i, hi, hpe⟩ := piece_read hp
    generalize p.request = r at hi hpe ha hk
    cases r with
    | sweep b t u =>
      obtain rfl : b = a := ha
      rw [hpe] at h1 h2
      exact absurd (sweep_free A hL rfl hl hi h1) (not_le.mpr h2)
    | _ => cases hk

end CriticalFK.P1597

/-- `P1302.Gap5`. -/
theorem CriticalFK.P1597.Gap5_of : CriticalFK.P1302.Gap5 :=
  fun _ _ _ _ _ _ _ _ hR _ hB => CriticalFK.P1597.filled_of hR.1 hB.2.2.2.2.2.2

#print axioms CriticalFK.P1597.Gap5_of
