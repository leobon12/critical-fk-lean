import CriticalFK.P2277Owner
import CriticalFK.P2247Root

/-! P2277: the base which is lost at a step of a way to k is used up by a piece older than k (`eat`), and the way from the door of an older piece to k (`start_of`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2277
open I01 S03 P1856 P2051 P2052 P872 P873 P2045 P2138 P2129 P2246 P2247
open P865 (request_eq isRing Under Occurs)

variable {S : Scene}

theorem opp_opp' (t : Fl S) : label S (opp S (opp S t)) = label S t := by
  change sideNumber (bs S.map (opp S (opp S t))) = sideNumber (bs S.map t)
  rw [opp_bs, opp_bs]; exact congrArg _ (P70.tutteFlip_involutive _ _)

/-- A base on the rim before a step and on no rim after it. -/
theorem lost {n : S12.Address} {l : ℕ} {z e} (hz : mosaicState S.real.sample n l = some z) (he : (mosaicTrace S.real.sample n)[l]? = some e) {u : Fl S}
    (h : label S u ∈ z.disk.boundary) (h1 : label S u ∉ e.after.disk.boundary) (h2 : label S u ∉ e.child.boundary) :
    bs S.map u ∈ At S.real.sample n l ∧ bs S.map u ∉ range e.child.dart ∧ .inl u ∉ St S.real.sample n l := by
  obtain ⟨c, hc⟩ := P1118.caller_of_trace he
  obtain ⟨z', hz', hv, -, hsp, hw⟩ := step_data hc he
  cases hz.symm.trans hz'
  have f := P1118.state_fit hz
  have fa := P1118.state_fit hw
  have fc := P1118.child_fit he
  obtain ⟨g1, g2⟩ := (bd_iff f.exact f.injective).1 h
  refine ⟨⟨z, e, hz, he, g1, fun h3 => h1 ((bd_iff fa.exact fa.injective).2 ⟨h3, fun h4 => g2 (hsp.after h4)⟩)⟩,
    fun h3 => h2 ((bd_iff fc.exact fc.injective).2 ⟨h3, fun h4 => g2 (hsp.child h4)⟩), ?_⟩
  rintro ⟨z', hz', h3⟩
  cases hz.symm.trans hz'; exact g2 h3

/-- The central ring lies outside of all callers. -/
theorem central_far (hF : S.Fit) {F i a b} (H : Num S F i (.central a b)) {t : Fl S} (ht : Side (P1856.rawSides (pc S i (.central a b))) t) {n : S12.Address} {c}
    (hc : mosaicCaller S.real.sample n = some c) : .inl t ∉ nameDarts S.real.sample n := by
  intro h1
  obtain ⟨pair, hp⟩ := P865.cut_of hc
  have h2 := H.side_whole hF ht ⟨P874.centre, rfl⟩
  unfold MosaicPiece.cell MosaicPiece.panel at h2
  simp only [request_eq] at h2
  exact (P874.central_split S.real.sample hp).2.2.2 _ _ t h2 (P865.in_roots hp hc h1)

/-- No sweep which begins before the state p ends after it. -/
def Clear (S : Scene) (p : Pos) : Prop := ∀ F i a b, Num S F i (.sweep p.1 a b) → p.2 < (pc S i (.sweep p.1 a b)).last → p.2 ≤ (pc S i (.sweep p.1 a b)).first

/-- **Who uses up a base which is lost.** -/
theorem eat (hF : S.Fit) {Z : Set ℂ} (hZ : S.Covers Z) (hC : Closed S Z) {k i r} (H : Num S k i r) (hs : Solid S k) (hc : ∀ t u, r ≠ .central t u) {p : Pos} (hp : Clear S p)
    {m : S12.Address} {j : ℕ} (hw0 : Way S.real.sample p (m,j)) {z e} (hz : mosaicState S.real.sample m j = some z) (he : (mosaicTrace S.real.sample m)[j]? = some e)
    {q} (g : Go S.real.sample (m,j) q) (hw : Way S.real.sample q (Ks S i r)) {u : Fl S} (hu0 : .inl u ∉ St S.real.sample p.1 p.2)
    (hu : label S u ∈ z.disk.boundary) (h1 : label S u ∉ e.after.disk.boundary) (h2 : label S u ∉ e.child.boundary)
    (n1 : (S.tile u ∩ IGBlueprint.pt '' Z).Nonempty) (n2 : (S.tile (opp S u) ∩ IGBlueprint.pt '' Z).Nonempty) : ∃ F, Elder S F k ∧ Uses S F (label S u) := by
  obtain ⟨c, hcm⟩ := P1118.caller_of_trace he
  obtain ⟨b1, b2, b3⟩ := lost hz he hu h1 h2
  have hx := child_exact he
  have t1 : bs S.map (opp S u) ∈ At S.real.sample m j := by rw [opp_bs]; exact at_flip.2 b1
  have t2 : bs S.map (opp S u) ∉ range e.child.dart := by rw [opp_bs]; exact fun h => b2 ((flip_iff hx).1 h)
  -- a sweep at this step has the label at a slot
  have sweep : ∀ {F i' r'}, Num S F i' r' → Works S i' r' m j → (∃ n t u, r' = .sweep n t u) → bs S.map u ∈ Cs S i' r' ∧ .inl u ∉ Cs S i' r' := by
    rintro F i' r' H' ⟨rfl, hW⟩ ⟨n, a, b, rfl⟩
    rcases hW with ⟨-, g1, g2⟩ | ⟨h, -⟩
    swap
    · cases h
    refine ⟨⟨j, g1, g2, b1⟩, fun h => hu0 ?_⟩
    have h3 := cons_st hF H' h
    rcases hw0.shape with ⟨g3, g4⟩ | g3
    · obtain ⟨n0, l0⟩ := p
      obtain rfl : n0 = n := g3
      obtain ⟨w, w', W⟩ := H'.swept hF
      exact (way_on W.before (hp F i' a b H' (lt_of_le_of_lt g4 g2))).sub h3
    · exact g3 (st_sub hcm _ h3)
  have slot : ∀ {F i' r'}, Num S F i' r' → Works S i' r' m j → (∃ n t u, r' = .sweep n t u) → ∃ F, Elder S F k ∧ Uses S F (label S u) := fun {F i' r'} H' hW hr =>
    ⟨F, hW.elder H H' g hw, .inl ((H'.slot_iff hF (.inl hr) u).2 (sweep H' hW hr))⟩
  have split : ∀ {i' r'}, Works S i' r' m j → (∃ n t u, r' = .sweep n t u) ∨ (r'.isJump = true ∧ (pc S i' r').first = j) := fun hW => hW.2.imp (·.1) id
  have jring : ∀ {r' : MosaicRequest}, Real r' → r'.isJump = true → isRing r' = true := by
    rintro r' (⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | h) hj
    · cases hj
    · cases hj
    · exact h
  -- a jump at this step uses up only darts of this state
  have jst : ∀ {i' r'}, Works S i' r' m j → r'.isJump = true → (pc S i' r').first = j → ∀ {d}, d ∈ Cs S i' r' → d ∈ St S.real.sample m j := by
    rintro i' r' ⟨rfl, -⟩ hj hl d hd
    obtain ⟨-, -, h, -⟩ := cons_jump hj hd
    rw [hl] at h; exact at_sub _ h
  obtain ⟨⟨F, n, b⟩, ha⟩ := seen hF hZ n2
  obtain ⟨i', r', H', hT⟩ := num_of_flag ha
  by_cases hin : .inl (opp S u) ∈ St S.real.sample m j
  · have g1 : .inl (opp S u) ∈ At S.real.sample m j := (at_iff he).2 ⟨hin, fun h => ((at_iff he).1 t1).2 (base_mem (after_exact he) h)⟩
    have g2 : .inl (opp S u) ∉ range e.child.dart := fun h => t2 (base_mem hx h)
    have hnc : ∀ a b, r' ≠ .central a b := by
      rintro a b rfl
      exact central_far hF H' hT hcm (st_sub hcm _ hin)
    have hr := H'.real hF hT hnc
    have hW := owner hF H hs hc H' (.inl hr) he g hw (H'.side_cons hF hnc hT) g1 g2
    rcases split hW with h | ⟨h, hl⟩
    · exact slot H' hW h
    · have hri := jring hr h
      have hcs : bs S.map (opp S u) ∈ Cs S i' r' := by
        obtain ⟨rfl, -⟩ := hW
        exact (ring_cons hri).2 ⟨e, by rw [hl]; exact he, by rw [hl]; exact ⟨t1, t2⟩⟩
      obtain ⟨-, ⟨y, h3⟩, -⟩ := root_out hF H' hri ha hcs
      rw [opp_opp'] at h3
      refine ⟨F, hW.elder H H' g hw, .inr ⟨.inr ?_, y, 0, h3⟩⟩
      have := H'.req
      cases r' <;> simp only [isRing, Bool.false_eq_true] at hri
      · exact .inl ⟨_, _, this⟩
      · exact .inr ⟨_, _, _, _, this⟩
  · obtain ⟨a₁, ha₁⟩ := seen hF hZ n1
    obtain ⟨i₁, r₁, H₁, hU⟩ := num_of_flag ha₁
    rcases H₁.used_or_open hF hU with h | ⟨y₁, p₁, h⟩
    · exfalso
      have hnc : ∀ a b, r₁ ≠ .central a b := by rintro a b rfl; exact h
      have hW := owner hF H hs hc H₁ (.inl (H₁.real hF hU hnc)) he g hw h b1 b2
      have h3 := H₁.side_cons hF hnc hU
      rcases split hW with h | ⟨h, hl⟩
      · exact (sweep H₁ hW h).2 h3
      · exact b3 (jst hW h hl h3)
    rcases H'.used_or_open hF hT with h' | ⟨y₂, p₂, h'⟩
    · have hnc : ∀ a b, r' ≠ .central a b := by rintro a b rfl; exact h'
      have hW := owner hF H hs hc H' (.inl (H'.real hF hT hnc)) he g hw h' t1 t2
      rcases split hW with h | ⟨h, hl⟩
      · exact slot H' hW h
      · exact absurd (jst hW h hl (H'.side_cons hF hnc hT)) hin
    obtain ⟨K, ⟨y, b, y', b', h3, -⟩ | ⟨⟨a, ε, h3⟩, ⟨y, b, h4⟩, -⟩⟩ := hC.used u n1 (open_of ha₁ h) (open_of ha h')
    · obtain ⟨i₂, r₂, H₂, hr⟩ := num_of_slot h3
      have h5 := ((H₂.slot_iff hF hr u).1 ⟨y, b, h3⟩).1
      have hW := owner hF H hs hc H₂ (.inl (hr.imp id .inl)) he g hw h5 b1 b2
      exact ⟨K, hW.elder H H₂ g hw, .inl ⟨y, b, h3⟩⟩
    · have hT : Takes S K (label S u) := ⟨.inl ⟨a, ε, h3⟩, y, b, h4⟩
      obtain ⟨i₂, r₂, z₂, e₂, H₂, hj, -, -, k1, k2, -, k3, k4, k5⟩ := jump_state hF hT
      obtain rfl := Option.some.inj (H₂.req.symm.trans h3)
      obtain ⟨c1, c2, -⟩ := lost k1 k2 k3 k4 k5
      have hW := owner hF H hs hc H₂ (.inr ⟨_, _, rfl⟩) he g hw ⟨e₂, k2, c1, c2⟩ b1 b2
      exact ⟨K, hW.elder H H₂ g hw, .inr hT⟩
end CriticalFK.P2277
