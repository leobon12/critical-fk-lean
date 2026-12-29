import CriticalFK.P2277Way

/-! P2277: the piece which uses up a dart at a step of a way to the solid piece k (`owner`): it works at this very step, and it is older than k. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2277
open I01 S03 P1856 P2051 P2052 P872 P873 P2045 P2138 P2129 P2246
open P865 (request_eq isRing Under Occurs)

variable {S : Scene}

/-- Sweeps and jumps of one caller do not overlap. -/
theorem sep_all {i r i' r'} (hs : (pc S i r).Separate (pc S i' r')) (g : (∃ n t u, r = .sweep n t u) ∨ r.isJump = true) (g' : (∃ n t u, r' = .sweep n t u) ∨ r'.isJump = true)
    (hn : r.address = r'.address) : (pc S i r).last ≤ (pc S i' r').first ∨ (pc S i' r').last ≤ (pc S i r).first ∨ (r.isJump = true ∧ r'.isJump = true ∧ (pc S i r).first = (pc S i' r').first) := by
  unfold MosaicPiece.Separate at hs
  rw [request_eq, request_eq] at hs
  have key : ∀ {A B C D F G : Prop}, (r.address = r'.address → A ∨ B ∨ (C ∧ D ∧ F ∧ G)) → A ∨ B ∨ (C ∧ D ∧ F) := fun h => (h hn).imp id (Or.imp id fun h => ⟨h.1, h.2.1, h.2.2.1⟩)
  rcases g with ⟨_, _, _, rfl⟩ | g <;> rcases g' with ⟨_, _, _, rfl⟩ | g'
  · exact key hs
  · cases r' <;> simp only [MosaicRequest.isJump, Bool.false_eq_true] at g' <;> exact key hs
  · cases r <;> simp only [MosaicRequest.isJump, Bool.false_eq_true] at g <;> exact key hs
  · cases r <;> simp only [MosaicRequest.isJump, Bool.false_eq_true] at g <;> cases r' <;> simp only [MosaicRequest.isJump, Bool.false_eq_true] at g' <;> exact key hs

/-- Nothing comes after a terminal. -/
theorem sep_stop {i r i' n t} (hs : (pc S i r).Separate (pc S i' (.terminal n t))) (hn : r.address = n) :
    ¬ (∃ n t, r = .terminal n t) ∧ ((∃ n t u, r = .sweep n t u) ∨ r.isJump = true → (pc S i r).last ≤ (pc S i' (.terminal n t)).first) := by
  unfold MosaicPiece.Separate at hs
  rw [request_eq, request_eq] at hs
  constructor
  · rintro ⟨n', t', rfl⟩; exact hs hn
  · rintro (⟨_, _, _, rfl⟩ | g)
    · exact hs hn
    · cases r <;> simp only [MosaicRequest.isJump, Bool.false_eq_true] at g <;> exact hs hn

theorem jump_last (hF : S.Fit) {k i r} (H : Num S k i r) (hj : r.isJump = true) : (pc S i r).last = (pc S i r).first + 1 := by
  have hV := (adm hF).valid i r H.2
  obtain ⟨c, hc⟩ := P865.caller_of hV (by rintro ⟨_, _, rfl⟩; cases hj)
  obtain ⟨e, z, -, -, h, -⟩ := jump_read hc hj rfl hV
  exact h

theorem worker {r : MosaicRequest} (h : Real r ∨ ∃ a ε, r = .bridge a ε) : ((∃ n t u, r = .sweep n t u) ∨ r.isJump = true) ∨ ∃ n t, r = .terminal n t := by
  rcases h with (h | h | h) | ⟨a, ε, rfl⟩
  · exact .inl (.inl h)
  · exact .inr h
  · exact .inl (.inr (P865.ring_jump h).1)
  · exact .inl (.inr rfl)

theorem first_lt (hF : S.Fit) {k i r} (H : Num S k i r) (h : (∃ n t u, r = .sweep n t u) ∨ r.isJump = true) : (pc S i r).first < (pc S i r).last := by
  rcases h with ⟨n, t, u, rfl⟩ | h
  · obtain ⟨z, w, W⟩ := H.swept hF; exact W.lt
  · rw [jump_last hF H h]; exact Nat.lt_succ_self _

theorem cons_jump {i r} (hj : r.isJump = true) {d} (hd : d ∈ Cs S i r) : ∃ e, (mosaicTrace S.real.sample r.address)[(pc S i r).first]? = some e ∧
    d ∈ At S.real.sample r.address (pc S i r).first ∧ d ∉ range e.child.dart := by
  cases r <;> simp only [MosaicRequest.isJump, Bool.false_eq_true] at hj <;> (obtain ⟨e, h1, h2, h3⟩ := hd; exact ⟨e, h1, h2, h3⟩)

/-- The piece works at the step j of the caller m. -/
def Works (S : Scene) (i : ℕ) (r : MosaicRequest) (m : S12.Address) (j : ℕ) : Prop :=
  r.address = m ∧ (((∃ n t u, r = .sweep n t u) ∧ (pc S i r).first ≤ j ∧ j < (pc S i r).last) ∨ (r.isJump = true ∧ (pc S i r).first = j))

/-- **The piece which uses up a dart at a step of a way to k works at this step**, if the dart is not in the disk which is cut off. -/
theorem owner (hF : S.Fit) {k i r F i' r'} (H : Num S k i r) (hs : Solid S k) (hc : ∀ t u, r ≠ .central t u) (H' : Num S F i' r') (hk' : Real r' ∨ ∃ a ε, r' = .bridge a ε)
    {m : S12.Address} {j : ℕ} {e} (he : (mosaicTrace S.real.sample m)[j]? = some e) {q} (g : Go S.real.sample (m,j) q) (hw : Way S.real.sample q (Ks S i r)) {d}
    (hd : d ∈ Cs S i' r') (h1 : d ∈ At S.real.sample m j) (h2 : d ∉ range e.child.dart) : Works S i' r' m j := by
  have A := adm hF
  have hk := kind_of hF H hs hc
  obtain ⟨c, hcm⟩ := P1118.caller_of_trace he
  obtain ⟨c', hcf⟩ := P865.caller_of (A.valid i' r' H'.2) (not_c hk')
  obtain ⟨zk, hzk, -⟩ := front_state hF H hk
  obtain ⟨ck, hck⟩ := P1118.caller_of_state hzk
  have hdf := cons_st hF H' hd
  have hag := after_go g hw
  have hum : Under m r.address := by
    rcases hag with ⟨h, -⟩ | ⟨l, -, h⟩
    · exact h ▸ .refl
    · exact h.under
  -- the state of k lies in the first state after the step
  have hK : St S.real.sample r.address (pc S i r).first ⊆ St S.real.sample q.1 q.2 := hw.sub
  have hKm : St S.real.sample r.address (pc S i r).first ⊆ nameDarts S.real.sample m := (hK.trans g.sub).trans (st_sub hcm _)
  have hne : F ≠ k := by
    rintro rfl
    obtain rfl : i = i' := Option.some.inj (H.1.symm.trans H'.1)
    obtain rfl : r = r' := Option.some.inj (H.2.symm.trans H'.2)
    have h3 := hK hdf
    cases g with
    | on he' => exact Set.disjoint_left.1 (at_st hcm (Nat.lt_succ_self j)) h1 h3
    | down he' hd' h' =>
      cases he.symm.trans he'
      rw [st_name hd', P865.nameDarts_eq hd', h'] at h3
      exact h2 h3
  have hi : i ≠ i' := fun h => hne (K19.member_unique hF H'.1 (h ▸ H.1))
  have o1 : Occurs (rq S) m := ⟨r, List.mem_of_getElem? H.2, not_c hk, hum⟩
  have o2 : Occurs (rq S) r'.address := ⟨r', List.mem_of_getElem? H'.2, not_c hk', .refl⟩
  have hsame : r'.address = m := by
    by_contra hnm
    rcases P865.nest A.unique o1 o2 hcm hcf with h | h | h
    · rcases Relation.ReflTransGen.cases_head h with h | ⟨w, ⟨s, rfl⟩, hw'⟩
      · exact hnm h.symm
      · obtain ⟨cs, hcs, h3⟩ := P865.under_some hw' hcf
        obtain ⟨l, e', he', -, h4, h5⟩ := P865.child_darts hcs
        have h6 := h4 ▸ h3 (st_sub hcf _ hdf)
        obtain rfl : l = j := by by_contra hl; exact Set.disjoint_left.1 (at_disj hcm hl) (h5 h6) h1
        cases he.symm.trans he'
        exact h2 h6
    · rcases Relation.ReflTransGen.cases_head h with h | ⟨w, ⟨s, rfl⟩, hw'⟩
      · exact hnm h
      · obtain ⟨cs, hcs, h3⟩ := P865.under_some hw' hcm
        obtain ⟨l, e', he', -, h4, h5⟩ := P865.child_darts hcs
        have h6 := h4 ▸ h3 (st_sub hcm _ (at_sub _ h1))
        have h7 := hKm.trans (h3.trans h4.le)
        rcases worker hk' with (hr | hr) | hr
        · refine own_out hF H hs hc H' hne (.inr ⟨hr, l, e', ?_, ?_, he', h7⟩)
          all_goals
            obtain ⟨n, t, u, rfl⟩ := hr
            obtain ⟨l', g1, g2, g3⟩ := hd
            obtain rfl : l' = l := by by_contra hl; exact Set.disjoint_left.1 (at_disj hcf hl) g3 (h5 h6)
            assumption
        · obtain ⟨e₁, g1, g2, g3⟩ := cons_jump hr hd
          obtain rfl : (pc S i' r').first = l := by by_contra hl; exact Set.disjoint_left.1 (at_disj hcf hl) g2 (h5 h6)
          cases he'.symm.trans g1
          exact g3 h6
        · refine own_out hF H hs hc H' hne (.inl ⟨hr, ?_⟩)
          obtain ⟨n, t, rfl⟩ := hr
          have g1 : (pc S i' (.terminal n t)).first ≤ l := by
            by_contra hl; exact Set.disjoint_left.1 (at_st hcf (not_le.1 hl)) (h5 h6) hdf
          obtain ⟨y, hy, -⟩ := at_sub _ (h5 h6)
          exact (h7.trans h5).trans ((at_sub _).trans (way_on hy g1).sub)
    · exact Set.disjoint_left.1 h (st_sub hcm _ (at_sub _ h1)) (st_sub hcf _ hdf)
  refine ⟨hsame, ?_⟩
  subst hsame
  rcases worker hk' with (hr | hr) | hr
  · refine .inl ⟨hr, ?_⟩
    obtain ⟨n, t, u, rfl⟩ := hr
    obtain ⟨l', g1, g2, g3⟩ := hd
    obtain rfl : l' = j := by by_contra hl; exact Set.disjoint_left.1 (at_disj hcf hl) g3 h1
    exact ⟨g1, g2⟩
  · obtain ⟨e₁, -, g2, -⟩ := cons_jump hr hd
    refine .inr ⟨hr, ?_⟩
    by_contra hl; exact Set.disjoint_left.1 (at_disj hcf hl) g2 h1
  · exfalso
    obtain ⟨n, t, rfl⟩ := hr
    have g1 : (pc S i' (.terminal n t)).first ≤ j := by
      by_contra hl; exact Set.disjoint_left.1 (at_st hcf (not_le.1 hl)) h1 hdf
    rcases hag with ⟨h3, h4⟩ | ⟨l, h3, h4⟩
    · obtain ⟨g2, g3⟩ := sep_stop (A.separate i r i' _ H.2 H'.2 hi) h3.symm
      have g4 := (worker hk).resolve_right g2
      have := first_lt hF H g4
      have := g3 g4
      simp only at h4
      omega
    · obtain ⟨e₁, g2, g3⟩ := h4.sub hck
      have g4 := child_at hcf g2
      obtain ⟨y, hy, -, -, -, -⟩ := step_data hcf g2
      exact own_out hF H hs hc H' hne (.inl ⟨⟨_, _, rfl⟩, (st_sub hck _).trans ((g3.trans g4).trans ((at_sub _).trans (way_on hy (g1.trans h3)).sub))⟩)

/-- Such a piece is older than k. -/
theorem Works.elder {k i r F i' r'} (H : Num S k i r) (H' : Num S F i' r') {m j q} (h : Works S i' r' m j) (g : Go S.real.sample (m,j) q) (hw : Way S.real.sample q (Ks S i r)) : Elder S F k := by
  have hag := after_go g hw
  refine ⟨_, _, H'.piece, H.piece, ?_, fun hn => ?_⟩
  · rw [request_eq, request_eq, h.1]
    rcases hag with ⟨h, -⟩ | ⟨l, -, h⟩
    · exact h ▸ List.prefix_rfl
    · exact under_prefix h.under
  · rw [request_eq, request_eq, h.1] at hn
    rcases hag with ⟨-, h3⟩ | ⟨l, -, h3⟩
    · rcases h.2 with ⟨-, h4, -⟩ | ⟨-, h4⟩
      · exact h4.trans_lt h3
      · exact h4 ▸ h3
    · exact absurd hn h3.ne
end CriticalFK.P2277
