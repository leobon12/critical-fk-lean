import CriticalFK.P1629Syntax

/-! P1629: piece 6 of the plan, the text of the first schedule: normal form, and a child with a request behind every jump. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1629
open I01 P873 P865
open P872 (Cut ringBlock)

section joined
variable {N : ℕ} {L L' : List Named} {Q Q' : S12.Address → ℚ → ℚ → Prop} {K K' : S12.Address → ℚ}

/-- Where a request of the long schedule comes from. -/
theorem joined_from {bs : List Block} {i : ℕ} {r : MosaicRequest} (h : (joined bs)[i]? = some r) :
    ∃ (f k : ℕ) (b : Block) (r' : MosaicRequest), bs[f]? = some b ∧ b.q[k]? = some r' ∧ i = place bs f k ∧ r = renReq (place bs f) id r' := by
  rw [joined, List.getElem?_map] at h
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨b, r', h1, h2, h3⟩ := slot_block he
  exact ⟨e.1, e.2, b, r', h1, h2, h3, by simp [reqAt, h1, h2]⟩

theorem blocks_get {f : ℕ} {b : Block} (h : (blocks N L L')[f]? = some b) : (f = 0 ∧ b = ringBlock N) ∨
    ∃ k e, f = k + 1 ∧ (L ++ L')[k]? = some e ∧ b = e.2 := by
  rcases f with - | k
  · exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  · have h : ((L ++ L').map Prod.snd)[k]? = some b := h
    rw [List.getElem?_map] at h
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h
    exact .inr ⟨k, e, rfl, he, rfl⟩

/-- Both trees at once. -/
structure Both (Q : S12.Address → ℚ → ℚ → Prop) (A : List Named) (K : S12.Address → ℚ) : Prop where
  pos : ∀ a, 0 < K a
  block : ∀ e ∈ A, ∃ (κ : ℚ) (D : ℕ) (cuts : List Cut), 0 < D ∧ Q e.1 κ (K e.1) ∧ e.2 = keyedBlock (ownKeys e.1) e.1 κ D cuts ∧
    ∀ s, s ∈ kidLabels (K e.1) cuts ↔ child e.1 s ∈ A.map Prod.fst
  parent : ∀ b s, child b s ∈ A.map Prod.fst → b ∈ A.map Prod.fst
  nodup : (A.map Prod.fst).Nodup

theorem both_of (h : Facts Q [] L K) (h' : Facts Q [0] L' K') : ∃ K, Both Q (L ++ L') K := by
  have hL : ∀ a ∈ L.map Prod.fst, a.take 1 ≠ [0] := fun a ha h0 => by
    -- the address is the root or stands below a child of the root
    have key : ∀ (k : ℕ) (a : S12.Address), a.length = k → a ∈ L.map Prod.fst → a.take 1 ≠ [0] := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro a hk ha h0
        rcases h.parent a ha with rfl | ⟨b, s, rfl, hb⟩
        · simp at h0
        · rw [child_length] at hk
          rcases Nat.eq_zero_or_pos b.length with hb0 | hb0
          · have : (child b s).take 1 = child b s := List.take_of_length_le (by rw [child_length]; omega)
            exact child_not_red b s (this ▸ h0)
          · refine ih b.length (by omega) b rfl hb ?_
            rw [← child_take b s, List.take_take, min_eq_left hb0, h0]
    exact key _ a rfl ha h0
  have hL' : ∀ a ∈ L'.map Prod.fst, a.take 1 = [0] := fun a ha => (h'.start a ha).2
  let K0 : S12.Address → ℚ := fun a => if a ∈ L'.map Prod.fst then K' a else K a
  have e1 : ∀ a ∈ L.map Prod.fst, K0 a = K a := fun a ha => ite_eq_right fun ha' => hL a ha (hL' a ha')
  have e2 : ∀ a ∈ L'.map Prod.fst, K0 a = K' a := fun a ha => ite_eq_left ha
  have take_child : ∀ a s, a ≠ [] → (child a s).take 1 = a.take 1 := fun a s ha => by
    have : 1 ≤ a.length := List.length_pos_iff.2 ha
    conv_rhs => rw [← child_take a s, List.take_take, min_eq_left this]
  have cross : ∀ a ∈ L.map Prod.fst, ∀ s, child a s ∉ L'.map Prod.fst := fun a ha s h1 => by
    have h2 := hL' _ h1
    rcases eq_or_ne a [] with rfl | h0
    · have : (child [] s).take 1 = child [] s := List.take_of_length_le (by rw [child_length]; simp)
      exact child_not_red _ _ (this ▸ h2)
    · exact hL a ha (take_child a s h0 ▸ h2)
  have cross' : ∀ a ∈ L'.map Prod.fst, ∀ s, child a s ∉ L.map Prod.fst := fun a ha s h1 => by
    have h0 : a ≠ [] := by rintro rfl; have := hL' _ ha; simp at this
    exact hL _ h1 (take_child a s h0 ▸ hL' a ha)
  refine ⟨K0, fun a => ?_, fun e he => ?_, fun b s hb => ?_, ?_⟩
  · simp only [K0]; split_ifs
    · exact h'.pos a
    · exact h.pos a
  · rw [List.map_append]
    rcases List.mem_append.1 he with he | he
    · have hm := List.mem_map_of_mem (f := Prod.fst) he
      obtain ⟨κ, D, cuts, a1, a2, a3, a4⟩ := h.block e he
      refine ⟨κ, D, cuts, a1, by rw [e1 _ hm]; exact a2, a3, fun s => ?_⟩
      rw [e1 _ hm, a4, List.mem_append]
      exact ⟨.inl, fun h => h.resolve_right (cross _ hm s)⟩
    · have hm := List.mem_map_of_mem (f := Prod.fst) he
      obtain ⟨κ, D, cuts, a1, a2, a3, a4⟩ := h'.block e he
      refine ⟨κ, D, cuts, a1, by rw [e2 _ hm]; exact a2, a3, fun s => ?_⟩
      rw [e2 _ hm, a4, List.mem_append]
      exact ⟨.inr, fun h => h.resolve_left (cross' _ hm s)⟩
  · rw [List.map_append, List.mem_append] at hb ⊢
    rcases hb with hb | hb
    · rcases h.parent _ hb with h1 | ⟨b', s', h1, h2⟩
      · exact absurd h1 (child_ne b s)
      · exact .inl ((child_inj h1).1 ▸ h2)
    · rcases h'.parent _ hb with h1 | ⟨b', s', h1, h2⟩
      · exact absurd h1 (child_not_red b s)
      · exact .inr ((child_inj h1).1 ▸ h2)
  · rw [List.map_append]
    exact h.nodup.append h'.nodup (List.disjoint_left.2 fun a h1 h2 => hL a h1 (hL' a h2))

variable (hB : Both Q (L ++ L') K)
include hB

/-- A request with a caller, seen from its block. -/
theorem request_block {i : ℕ} {r : MosaicRequest} (h : (joined (blocks N L L'))[i]? = some r) :
    (∃ k, k < N ∧ i = place (blocks N L L') 0 k ∧ (ringBlock N).q[k]? = some (.central (P872.ringCut N k) (P872.ringCut N (k + 1))) ∧ IsCentral r) ∨
    ∃ (f k : ℕ) (e : Named) (r' : MosaicRequest), (L ++ L')[f]? = some e ∧ e.2.q[k]? = some r' ∧ i = place (blocks N L L') (f + 1) k ∧
      r = renReq (place (blocks N L L') (f + 1)) id r' ∧ r.address = e.1 ∧ ¬ IsCentral r ∧ (blocks N L L')[f + 1]? = some e.2 := by
  obtain ⟨f, k, b, r', h1, h2, h3, h4⟩ := joined_from h
  rcases blocks_get h1 with ⟨rfl, rfl⟩ | ⟨f, e, rfl, he, rfl⟩
  · obtain ⟨g1, rfl⟩ := P872.ring_get h2
    exact .inl ⟨k, g1, h3, h2, _, _, h4⟩
  · obtain ⟨κ, D, cuts, -, -, g3, -⟩ := hB.block e (List.mem_of_getElem? he)
    have hn := (keyed_named (ownKeys e.1) e.1 κ D cuts).2 r' (by rw [← g3]; exact List.mem_of_getElem? h2)
    refine .inr ⟨f, k, e, r', he, h2, h3, h4, by rw [h4, renReq_address]; exact hn.1, ?_, h1⟩
    rintro ⟨t, u, h5⟩
    rw [h4] at h5
    refine hn.2 ?_
    cases r' <;> simp [renReq] at h5
    exact ⟨_, _, rfl⟩

theorem same_block {f f' : ℕ} {e e' : Named} (h : (L ++ L')[f]? = some e) (h' : (L ++ L')[f']? = some e') (he : e.1 = e'.1) : f = f' ∧ e = e' := by
  have h1 : ((L ++ L').map Prod.fst)[f]? = some e.1 := by rw [List.getElem?_map, h]; rfl
  have h2 : ((L ++ L').map Prod.fst)[f']? = some e.1 := by rw [List.getElem?_map, h', he]; rfl
  obtain ⟨g1, g2⟩ := List.getElem?_eq_some_iff.1 h1
  obtain ⟨g3, g4⟩ := List.getElem?_eq_some_iff.1 h2
  have : f = f' := (hB.nodup.getElem_inj_iff).1 (g2.trans g4.symm)
  subst this
  exact ⟨rfl, Option.some.inj (h.symm.trans h')⟩

theorem occurs_name {n : S12.Address} (h : Occurs (joined (blocks N L L')) n) : n ∈ (L ++ L').map Prod.fst := by
  obtain ⟨r, hr, hc, hu⟩ := h
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hr
  rcases request_block hB hi with ⟨_, _, _, _, h⟩ | ⟨f, k, e, r', h1, -, -, -, h2, -⟩
  · exact absurd h hc
  · have hm : r.address ∈ (L ++ L').map Prod.fst := h2 ▸ List.mem_map_of_mem (List.mem_of_getElem? h1)
    induction hu using Relation.ReflTransGen.head_induction_on with
    | refl => exact hm
    | head h _ ih => obtain ⟨s, rfl⟩ := h; exact hB.parent _ _ ih

/-- A caller in the schedule has its chain. -/
theorem name_served {n : S12.Address} (hn : n ∈ (L ++ L').map Prod.fst) : ∃ (f : ℕ) (e : Named) (κ : ℚ) (D : ℕ) (cuts : List Cut) (S J : List ℕ), (L ++ L')[f]? = some e ∧ e.1 = n ∧
    e.2 = keyedBlock (ownKeys n) n κ D cuts ∧ Q n κ (K n) ∧ (∀ s, s ∈ kidLabels (K n) cuts ↔ child n s ∈ (L ++ L').map Prod.fst) ∧
    Served (joined (blocks N L L')) n S J ∧ Collected (joined (blocks N L L')) n κ e.2.q (place (blocks N L L') (f + 1)) S J := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hn
  obtain ⟨f, hf⟩ := List.mem_iff_getElem?.1 he
  obtain ⟨κ, D, cuts, g1, g2, g3, g4⟩ := hB.block e he
  have hb : (blocks N L L')[f + 1]? = some e.2 := by
    change ((L ++ L').map Prod.snd)[f]? = _
    rw [List.getElem?_map, hf]; rfl
  have hs := sits hb (by rw [g3]; exact (keyed_named _ _ _ _ _).1.1)
  obtain ⟨S, J, h1, -, -, h2⟩ := walk_schedule (Q := joined (blocks N L L')) (σ := place (blocks N L L') (f + 1)) (g := ownKeys e.1) (n := e.1) (κ := κ) g1 cuts .start 0 0 [] []
    .nil fun i r hr => by rw [Nat.zero_add, (hs i).1, g3]; exact congrArg (Option.map _) hr
  refine ⟨f, e, κ, D, cuts, S, J, hf, rfl, g3, g2, g4, h1, ?_⟩
  rw [g3]
  simp only [Nat.zero_add] at h2
  exact h2

theorem normal_joined (hN : 0 < N) : NormalQ (joined (blocks N L L')) := by
  constructor
  · intro n hn
    obtain ⟨f, e, κ, D, cuts, S, J, h1, rfl, h3, -, -, h4, h5⟩ := name_served hB (occurs_name hB hn)
    have key : ∀ i r, (joined (blocks N L L'))[i]? = some r → r.address = e.1 → ¬ IsCentral r →
        ∃ k r', e.2.q[k]? = some r' ∧ i = place (blocks N L L') (f + 1) k ∧ r = renReq (place (blocks N L L') (f + 1)) id r' := fun i r hr ha hc => by
      rcases request_block hB hr with ⟨_, _, _, _, h⟩ | ⟨f', k, e', r', g1, g2, g3, g4, g5, -⟩
      · exact absurd h hc
      · obtain ⟨rfl, rfl⟩ := same_block hB h1 g1 (ha.symm.trans g5)
        exact ⟨k, r', g2, g3, g4⟩
    refine ⟨S, J, h4, fun i t u hi => ?_, fun i κ' hi => ?_, fun i κ' t u hi => ?_⟩
    · obtain ⟨k, r', g1, rfl, g3⟩ := key i _ hi rfl (by rintro ⟨_, _, h⟩; cases h)
      cases r' <;> simp [renReq] at g3
      obtain ⟨rfl, -⟩ := g3
      exact h5.sweep k _ _ g1
    · obtain ⟨k, r', g1, rfl, g3⟩ := key i _ hi rfl (by rintro ⟨_, _, h⟩; cases h)
      cases r' <;> simp [renReq] at g3
      obtain ⟨rfl, -⟩ := g3
      exact h5.bridge k _ g1
    · obtain ⟨k, r', g1, rfl, g3⟩ := key i _ hi rfl (by rintro ⟨_, _, h⟩; cases h)
      have g4 := g1
      rw [h3] at g4
      obtain ⟨g5, -⟩ := schedule_jump cuts .start 0 0 k r' g4
      cases r' <;> simp [renReq] at g3
      obtain ⟨rfl, rfl, -⟩ := g3
      obtain ⟨_, _, -, -, ⟨-, h⟩ | ⟨-, _, _, h⟩⟩ := g5 rfl
      · cases h
      · cases h
        exact h5.chunk k _ _ g1
  · have hs := sits (bs := blocks N L L') (f := 0) (b := ringBlock N) rfl (by simp [ringBlock])
    obtain ⟨C, c1, c2⟩ := slices_of (q := joined (blocks N L L')) (mk := .central) (T := fun k => renTime (place (blocks N L L') 0) id (P872.ringCut N k))
      (τ := place (blocks N L L') 0) (N := N) (by simp [P872.ringCut, renTime]) (fun k hk => by
        rw [(hs k).1, ringBlock, List.getElem?_map, List.getElem?_range hk]; rfl) N le_rfl
    refine ⟨C, ?_, fun i t u hi => ?_⟩
    · simpa [P872.ringCut, renTime, hN.ne'] using c1
    · rcases request_block hB hi with ⟨k, g1, rfl, -⟩ | ⟨_, _, _, _, _, _, _, _, _, h, _⟩
      · exact c2 k g1
      · exact absurd ⟨t, u, rfl⟩ h
  · intro r hr a
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hr
    rcases request_block hB hi with ⟨_, _, _, _, t, u, rfl⟩ | ⟨f, k, e, r', g1, g2, g3, g4, -⟩
    · exact ⟨by simp, by simp⟩
    · obtain ⟨κ, D, cuts, -, -, g5, -⟩ := hB.block e (List.mem_of_getElem? g1)
      rw [g5] at g2
      have h1 := (keyed_named (ownKeys e.1) e.1 κ D cuts).1.2.2 r' (List.mem_of_getElem? g2)
      have h2 := (schedule_jump cuts .start 0 0 k r' g2).2
      constructor
      · intro h; rw [h] at g4
        cases r' <;> simp [renReq] at g4
        exact h1 _ rfl
      · intro κ' h; rw [h] at g4
        cases r' <;> simp [renReq] at g4
        exact h2 _ _ rfl
  · refine ⟨K, hB.pos, fun n s hs => ?_⟩
    have h1 := occurs_name hB hs
    obtain ⟨f, e, κ, D, cuts, S, J, -, -, -, -, h2, -⟩ := name_served (N := N) hB (hB.parent _ _ h1)
    obtain ⟨m, f, ρ, -, h3⟩ := kid_label ((h2 s).2 h1)
    exact ⟨f, ρ, h3⟩

end joined

/-- **Piece 6.** -/
theorem filled_joined {N : ℕ} {L L' : List Named} {K : S12.Address → ℚ} {x : PalmSample} {P : ℝ} {u : Seeds} (hB : Both (SameCut x P) (L ++ L') K)
    (H : finiteMosaicAdmissible x P (code (blocks N L L')) (u, joinedRanks (blocks N L L'))) :
    FilledAt x P (joined (blocks N L L')) (u, joinedRanks (blocks N L L')) := by
  have A := adm_of H
  rw [requests_code] at A
  intro i r hr hj
  rcases request_block hB hr with ⟨_, _, _, _, t, v, rfl⟩ | ⟨f, k, e, r', g1, g2, g3, g4, g5, -, g6⟩
  · cases hj
  · obtain ⟨f', e', κ, D, cuts, S, J, h1, h2, h3, h4, h5, -, -⟩ := name_served (N := N) hB (List.mem_map_of_mem (List.mem_of_getElem? g1))
    obtain ⟨rfl, rfl⟩ := same_block hB g1 h1 h2.symm
    have hs := sits g6 (by rw [h3]; exact (keyed_named _ _ _ _ _).1.1)
    have g2' := g2
    rw [h3] at g2'
    obtain ⟨φ, ρ, m1, m2, m3⟩ := (schedule_jump cuts .start 0 0 k r' g2').1 (by rw [g4, renReq_isJump] at hj; exact hj)
    have hrank : (joinedRanks (blocks N L L'))[i]? = some ρ := by rw [g3, (hs k).2, h3]; exact m2
    have hask : P1311.asks r = some (e.1, κ, φ) := by
      rcases m3 with ⟨rfl, rfl⟩ | ⟨rfl, t, v, rfl⟩ <;> rw [g4] <;> rfl
    have hv := A.valid i r hr
    obtain ⟨⟨l, ev⟩, hle⟩ := Option.isSome_iff_exists.1 (P1311.jump_piece hask hv)
    simp only [hrank, Option.getD_some] at hle
    have hfirst : firstAt x P (u, joinedRanks (blocks N L L')) (joined (blocks N L L')) i = l := by
      rw [firstAt_eq hr]
      rcases m3 with ⟨rfl, rfl⟩ | ⟨rfl, t, v, rfl⟩ <;> rw [g4] <;>
        simp only [renReq, readMosaicPiece, MosaicRequest.address, hrank, Option.getD_some, hle]
    have hle' := hle
    unfold mosaicJump at hle'
    obtain ⟨l', q1, hle'⟩ := Option.bind_eq_some_iff.1 hle'
    obtain ⟨ev', q2, hle'⟩ := Option.bind_eq_some_iff.1 hle'
    cases Option.some.inj hle'
    obtain ⟨c, hc⟩ := caller_of hv (by rintro ⟨_, _, h⟩; rw [h] at hj; cases hj)
    rw [g5] at hc
    have hchild := mosaicCaller_jump hc (hB.pos e.1) (by rw [h4 φ]; exact q1) q2
    have hname : child e.1 (Encodable.encode (φ, K e.1, ρ)) ∈ (L ++ L').map Prod.fst :=
      (h5 _).1 (List.mem_toFinset.2 (List.mem_filterMap.2 ⟨_, m1, rfl⟩))
    obtain ⟨_, _, _, _, _, S', J', -, -, -, -, -, ⟨i', t', hi', -⟩, -⟩ := name_served (N := N) hB hname
    refine ⟨_, _, ev, ?_, by rw [g5]; exact hchild, by rw [hfirst, g5]; exact q2, by rw [P505.detachedCaller_disk]⟩
    rw [g5]
    exact occurs_terminal hi' .refl

theorem syntax_of (N : ℕ) (L L' : List Named) (hN : 0 < N) (h1 : Grown (fun _ _ _ => True) [] L) (h2 : Grown (fun _ _ _ => True) [0] L') :
    NormalQ (joined (blocks N L L')) ∧ ∀ (x : PalmSample) (P : ℝ) (u : Seeds), Grown (SameCut x P) [] L → Grown (SameCut x P) [0] L' →
      finiteMosaicAdmissible x P (code (blocks N L L')) (u, joinedRanks (blocks N L L')) →
        FilledAt x P (joined (blocks N L L')) (u, joinedRanks (blocks N L L')) := by
  constructor
  · obtain ⟨_, k1⟩ := h1.facts
    obtain ⟨_, k2⟩ := h2.facts
    obtain ⟨_, h⟩ := both_of k1 k2
    exact normal_joined h hN
  · intro x P u h1 h2 H
    obtain ⟨_, k1⟩ := h1.facts
    obtain ⟨_, k2⟩ := h2.facts
    obtain ⟨_, h⟩ := both_of k1 k2
    exact filled_joined h H

end CriticalFK.P1629
#print axioms CriticalFK.P1629.syntax_of
