import CriticalFK.P2129Cell
import CriticalFK.P865Rings

/-! P2129: two different pieces of the block which both have a flag use up different darts, except two slices of one ring (`cons_meet`). If one piece works below a disk
which the other caller cuts off, this disk is used up by the other piece, so the flags of the first lie in the second (`below`). A piece without flags is excluded: a sweep
which cuts off point disks only can run inside a disk which belongs to another piece. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2129
open I01 S03 P1856 P2051 P872 P873 P2045 P2138
open P865 (Adm request_eq isRing Occurs Under)

/-- Requests of the kinds which can have flags and a caller. -/
def Real (r : MosaicRequest) : Prop := (∃ n t u, r = .sweep n t u) ∨ (∃ n t, r = .terminal n t) ∨ isRing r = true

section
variable {x : PalmSample} {P : ℝ} {q : MosaicRequests} {m : MosaicMarks} {i : ℕ} {r : MosaicRequest}

theorem not_central (hr : Real r) : ¬ P874.IsCentral r := by rintro ⟨t, u, rfl⟩; rcases hr with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | h <;> cases h

theorem ring_cons (h : isRing r = true) {d} : d ∈ Cons x P q m i r ↔ ∃ e, (mosaicTrace x r.address)[(readMosaicPiece x P q m i r).first]? = some e ∧
    d ∈ At x r.address (readMosaicPiece x P q m i r).first \ range e.child.dart := by
  cases r <;> simp only [isRing, Bool.false_eq_true] at h <;> rfl

/-- Sweeps and slices use up darts of their steps. -/
theorem cons_span (hv : (readMosaicPiece x P q m i r).Valid P q m) (hr : (∃ n t u, r = .sweep n t u) ∨ isRing r = true) {d} (hd : d ∈ Cons x P q m i r) :
    ∃ l, (readMosaicPiece x P q m i r).first ≤ l ∧ l < (readMosaicPiece x P q m i r).last ∧ d ∈ At x r.address l := by
  rcases hr with ⟨n, t, u, rfl⟩ | hr
  · exact hd
  · obtain ⟨_, _, _, _, _, -, -, -, -, h, -⟩ := P865.ring_read hr hv
    refine ⟨_, le_rfl, by omega, ?_⟩
    obtain ⟨e, -, h, -⟩ := (ring_cons hr).1 hd; exact h

/-- What `Separate` says about sweeps and slices of one caller. -/
theorem sep_steps {i' : ℕ} {r' : MosaicRequest} (hs : (readMosaicPiece x P q m i r).Separate (readMosaicPiece x P q m i' r'))
    (g : (∃ n t u, r = .sweep n t u) ∨ isRing r = true) (g' : (∃ n t u, r' = .sweep n t u) ∨ isRing r' = true) (hn : r.address = r'.address) :
    (readMosaicPiece x P q m i r).last ≤ (readMosaicPiece x P q m i' r').first ∨ (readMosaicPiece x P q m i' r').last ≤ (readMosaicPiece x P q m i r).first ∨
      (r.isJump = true ∧ r'.isJump = true ∧ (readMosaicPiece x P q m i r).first = (readMosaicPiece x P q m i' r').first) := by
  generalize hp : readMosaicPiece x P q m i r = p at hs ⊢
  generalize hp' : readMosaicPiece x P q m i' r' = p' at hs ⊢
  have e : p.request = r := by rw [← hp, request_eq]
  have e' : p'.request = r' := by rw [← hp', request_eq]
  clear hp hp'
  unfold MosaicPiece.Separate at hs
  rw [e, e'] at hs
  have key : ∀ {A B C D F G : Prop}, (r.address = r'.address → A ∨ B ∨ (C ∧ D ∧ F ∧ G)) → A ∨ B ∨ (C ∧ D ∧ F) :=
    fun h => (h hn).imp id (Or.imp id fun h => ⟨h.1, h.2.1, h.2.2.1⟩)
  rcases g with ⟨_, _, _, rfl⟩ | g <;> rcases g' with ⟨_, _, _, rfl⟩ | g'
  · exact key hs
  · cases r' <;> simp only [isRing, Bool.false_eq_true] at g' <;> exact key hs
  · cases r <;> simp only [isRing, Bool.false_eq_true] at g <;> exact key hs
  · cases r <;> simp only [isRing, Bool.false_eq_true] at g <;> cases r' <;> simp only [isRing, Bool.false_eq_true] at g' <;> exact key hs

theorem cons_sub {d} (hv : (readMosaicPiece x P q m i r).Valid P q m) (hr : Real r) (hd : d ∈ Cons x P q m i r) :
    ∃ c, mosaicCaller x r.address = some c ∧ d ∈ nameDarts x r.address := by
  obtain ⟨c, hc⟩ := P865.caller_of hv (not_central hr)
  refine ⟨c, hc, ?_⟩
  rcases or_assoc.2 (or_rotate.1 hr) with h | h
  · obtain ⟨n, t, rfl⟩ | h := h
    · exact st_sub hc _ hd
    · obtain ⟨l, -, -, h⟩ := cons_span hv (.inr h) hd; exact st_sub hc _ (at_sub _ h)
  · obtain ⟨l, -, -, h⟩ := cons_span hv (.inl h) hd; exact st_sub hc _ (at_sub _ h)
end

section scene
variable {S : Scene}

theorem Num.occurs {k i r} (H : Num S k i r) (hr : Real r) : Occurs (rq S) r.address :=
  ⟨r, List.mem_of_getElem? H.2, not_central hr, .refl⟩

/-- A piece with a flag is a sweep, a terminal or a slice. -/
theorem Num.real (hF : S.Fit) {k i r} (H : Num S k i r) {t} (h : Side (P1856.rawSides (pc S i r)) t) (hc : ∀ t u, r ≠ .central t u) : Real r := by
  rcases sweep_or r with (h | h) | ⟨a, rfl⟩ | ⟨a, ε, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, ε, rfl⟩ | ⟨a, ε, b, c, rfl⟩
  · exact .inl h
  · exact .inr (.inl h)
  · obtain ⟨u, h, -⟩ := h; simp [P1856.rawSides, MosaicPiece.sides, request_eq] at h
  · exfalso
    have h1 := H.side_whole hF h ⟨P874.centre, rfl⟩
    unfold MosaicPiece.cell at h1
    rw [request_eq] at h1
    dsimp only at h1
    cases hb : (pc S i (.bridge a ε)).before with
    | none => simp [hb] at h1
    | some z => rw [hb] at h1; exact P874.edge_centre h1
  · exact absurd rfl (hc a b)
  · exact .inr (.inr rfl)
  · exact .inr (.inr rfl)

/-- The first piece works below a disk which the caller of the second one cuts off. -/
theorem below (hF : S.Fit) {k i r k' i' r'} (H : Num S k i r) (H' : Num S k' i' r') (hk : k ≠ k') (hr : Real r) (hr' : Real r')
    {t} (ht : Side (P1856.rawSides (pc S i r)) t) (hc : ∀ t u, r ≠ .central t u) {s : ℕ} (hs : Under (child r'.address s) r.address) {d} (hd : d ∈ Cs S i r) (hd' : d ∈ Cs S i' r') : False := by
  have A := adm hF
  have hv := A.valid i r H.2
  have hv' := A.valid i' r' H'.2
  obtain ⟨c, hca, h1⟩ := cons_sub hv hr hd
  obtain ⟨c', hcb, h2⟩ := P865.under_some hs hca
  obtain ⟨l, e, he, -, h3, h4⟩ := P865.child_darts hcb
  obtain ⟨c0, hc0⟩ := P1118.caller_of_trace he
  have d1 : d ∈ range e.child.dart := h3 ▸ h2 h1
  have t1 : .inl t ∈ range e.child.dart := h3 ▸ h2 (cons_sub hv hr (H.side_cons hF hc ht)).choose_spec.2
  -- the second piece uses up the whole disk
  rcases hr' with h | ⟨n, u, rfl⟩ | h
  · obtain ⟨l', g1, g2, g3⟩ := cons_span hv' (.inl h) hd'
    obtain rfl : l' = l := by
      by_contra hl; exact disjoint_left.1 (at_disj hc0 hl) g3 (h4 d1)
    refine hk (apart hF H H' ht (H'.cons_side hF (.inl h) ?_))
    obtain ⟨n, a, b, rfl⟩ := h
    exact ⟨l', g1, g2, h4 t1⟩
  · refine hk (apart hF H H' ht (H'.cons_side hF (.inr ⟨n, u, rfl⟩) ?_))
    have h5 : (pc S i' (.terminal n u)).first ≤ l := by
      by_contra hl; exact disjoint_left.1 (at_st hc0 (not_le.1 hl)) (h4 d1) hd'
    obtain ⟨z, hz, h6⟩ := at_sub _ (h4 t1)
    obtain ⟨w, hw, -⟩ := (show d ∈ St S.real.sample n (pc S i' (.terminal n u)).first from hd')
    exact ⟨w, hw, (state_anti hc0 h5 hw hz).2 h6⟩
  · obtain ⟨e', he', g1, g2⟩ := (ring_cons h).1 hd'
    have h5 : (pc S i' r').first = l := by
      by_contra hl; exact disjoint_left.1 (at_disj hc0 hl) g1 (h4 d1)
    rw [h5] at he'
    cases he.symm.trans he'
    exact g2 d1

/-- **Different pieces with flags use up different darts**, except slices of one ring. -/
theorem cons_meet (hF : S.Fit) {k i r k' i' r'} (H : Num S k i r) (H' : Num S k' i' r') (hk : k ≠ k')
    {t t'} (ht : Side (P1856.rawSides (pc S i r)) t) (ht' : Side (P1856.rawSides (pc S i' r')) t') {d} (hd : d ∈ Cs S i r) (hd' : d ∈ Cs S i' r') :
    isRing r = true ∧ isRing r' = true ∧ r.address = r'.address ∧ (pc S i r).first = (pc S i' r').first := by
  have A := adm hF
  have hv := A.valid i r H.2
  have hv' := A.valid i' r' H'.2
  have hc : ∀ t u, r ≠ .central t u := by rintro a b rfl; exact hd
  have hc' : ∀ t u, r' ≠ .central t u := by rintro a b rfl; exact hd'
  have hr := H.real hF ht hc
  have hr' := H'.real hF ht' hc'
  have hi : i ≠ i' := fun h => hk (K19.member_unique hF H.1 (h ▸ H'.1))
  obtain ⟨c, hca, h1⟩ := cons_sub hv hr hd
  obtain ⟨c', hca', h1'⟩ := cons_sub hv' hr' hd'
  have hn : r.address = r'.address := by
    by_contra hne
    rcases P865.nest A.unique (H.occurs hr) (H'.occurs hr') hca hca' with h | h | h
    · rcases Relation.ReflTransGen.cases_head h with h | ⟨w, ⟨s, rfl⟩, hw⟩
      · exact hne h
      · exact below hF H' H hk.symm hr' hr ht' hc' hw hd' hd
    · rcases Relation.ReflTransGen.cases_head h with h | ⟨w, ⟨s, rfl⟩, hw⟩
      · exact hne h.symm
      · exact below hF H H' hk hr hr' ht hc hw hd hd'
    · exact disjoint_left.1 h h1 h1'
  have hs := A.separate i r i' r' H.2 H'.2 hi
  unfold MosaicPiece.Separate at hs
  rw [request_eq, request_eq] at hs
  have nt : ((∃ n t u, r = .sweep n t u) ∨ isRing r = true) → ((∃ n t u, r' = .sweep n t u) ∨ isRing r' = true) →
      isRing r = true ∧ isRing r' = true ∧ r.address = r'.address ∧ (pc S i r).first = (pc S i' r').first := fun g g' => by
    obtain ⟨l, a1, a2, a3⟩ := cons_span hv g hd
    obtain ⟨l', b1, b2, b3⟩ := cons_span hv' g' hd'
    rw [← hn] at b3
    obtain rfl : l = l' := by by_contra hl; exact disjoint_left.1 (at_disj hca hl) a3 b3
    have : _ := sep_steps (A.separate i r i' r' H.2 H'.2 hi) g g' hn
    rcases this with h | h | ⟨j1, j2, h⟩
    · omega
    · omega
    · refine ⟨?_, ?_, hn, h⟩
      · rcases g with ⟨_, _, _, rfl⟩ | g
        · cases j1
        · exact g
      · rcases g' with ⟨_, _, _, rfl⟩ | g
        · cases j2
        · exact g
  -- terminals
  have tm : ∀ {i r i' r'}, (pc S i r).Valid S.real.scale (rq S) S.real.marks → ((∃ n t u, r = .sweep n t u) ∨ isRing r = true) → (∃ n u, r' = .terminal n u) → r.address = r'.address →
      (pc S i r).last ≤ (pc S i' r').first → d ∈ Cs S i r → d ∈ Cs S i' r' → ∀ c, mosaicCaller S.real.sample r.address = some c → False := by
    rintro i r i' r' hv g ⟨n, u, rfl⟩ hn hl hd hd' c hc
    obtain ⟨l, a1, a2, a3⟩ := cons_span hv g hd
    obtain rfl : r.address = n := hn
    exact disjoint_left.1 (at_st hc (a2.trans_le hl)) a3 hd'
  rcases hr with g | ⟨n, u, rfl⟩ | g <;> rcases hr' with g' | ⟨n', u', rfl⟩ | g'
  · exact nt (.inl g) (.inl g')
  · refine (tm hv (.inl g) ⟨_, _, rfl⟩ hn ?_ hd hd' _ hca).elim
    obtain ⟨n, a, b, rfl⟩ := g; exact hs hn
  · exact nt (.inl g) (.inr g')
  · refine (tm hv' (.inl g') ⟨_, _, rfl⟩ hn.symm ?_ hd' hd _ hca').elim
    obtain ⟨n, a, b, rfl⟩ := g'; exact hs hn.symm
  · exact (hs hn).elim
  · refine (tm hv' (.inr g') ⟨_, _, rfl⟩ hn.symm ?_ hd' hd _ hca').elim
    cases r' <;> simp only [isRing, Bool.false_eq_true] at g' <;> exact hs hn.symm
  · exact nt (.inr g) (.inl g')
  · refine (tm hv (.inr g) ⟨_, _, rfl⟩ hn ?_ hd hd' _ hca).elim
    cases r <;> simp only [isRing, Bool.false_eq_true] at g <;> exact hs hn
  · exact nt (.inr g) (.inr g')
end scene
end CriticalFK.P2129
