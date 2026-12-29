import CriticalFK.P1514Letter

/-! P1514: who covers a triangle which one step of a named caller takes off. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1514
open I01 S03 P873 P872 P865

variable {x y : PalmSample} {P P' : ℝ} {q : MosaicRequests} {m : MosaicMarks}

/-- Below a child there is a name only if the child has a request. -/
theorem occurs_below {b : S12.Address} {s : ℕ} {k : S12.Address} (hk : Named q k) (hu : Under (child b s) k) :
    Occurs q (child b s) := by
  rcases hk with rfl | rfl | hk
  · have := hu.length.1; rw [child_length] at this; simp at this
  · have h1 := hu.length
    rw [child_length] at h1
    have hb : b = [] := List.length_eq_zero_iff.mp (by
      have h2 : b.length + 1 ≤ 1 := h1.1
      omega)
    subst hb
    have := h1.2
    simp [child] at this
  · exact hk.up hu

theorem named_parent {b : S12.Address} {s : ℕ} (h : Occurs q (child b s)) : Named q b :=
  named_up (.single ⟨s, rfl⟩) h

/-- The piece which has the centre of a triangle of step `l` of its own caller. -/
theorem centre_at {i r c} (hc : mosaicCaller x r.address = some c) (hi : q[i]? = some r)
    (hv : (readMosaicPiece x P q m i r).Valid P q m) (hr : ¬ IsCentral r) {t}
    (ht : centreOf x t ∈ (readMosaicPiece x P q m i r).cell) {l} (hl : (.inl t) ∈ At x r.address l) :
    Covers x P m q i r r.address l ∨ (r.isJump = true ∧ firstAt x P m q i = l ∧
      ∀ e : PeelEvent (ST1.representative x.2.1.1.1), (mosaicTrace x r.address)[l]? = some e →
        (.inl t) ∉ range e.child.dart) := by
  have hself : ∀ {l'}, (.inl t) ∈ At x r.address l' → l' = l := fun h => by
    by_contra h'
    exact Set.disjoint_left.mp (at_disj hc h') h hl
  rcases centre_cases hv hr ht with ⟨hk, l', h1, h2, h3⟩ | ⟨hk, h2⟩ | ⟨hj, e, he, h2, h3⟩
  · obtain rfl := hself h3
    exact .inl ⟨hi, .inl ⟨hk, by rw [firstAt_eq hi]; exact h1, by rw [lastAt_eq hi]; exact h2⟩⟩
  · exact .inl ⟨hi, .inr ⟨hk, by rw [firstAt_eq hi]; exact st_at_le hc hl h2⟩⟩
  · have h4 := hself h2
    refine .inr ⟨hj, by rw [firstAt_eq hi]; exact h4, fun e' he' => ?_⟩
    rw [h4] at he
    rwa [Option.some.inj (he'.symm.trans he)]

theorem centre_name {i r c} (hc : mosaicCaller x r.address = some c)
    (hv : (readMosaicPiece x P q m i r).Valid P q m) (hr : ¬ IsCentral r) {t}
    (ht : centreOf x t ∈ (readMosaicPiece x P q m i r).cell) : (.inl t) ∈ nameDarts x r.address := by
  rcases centre_cases hv hr ht with ⟨-, l', -, -, h⟩ | ⟨-, h⟩ | ⟨-, e1, -, h, -⟩
  · exact st_sub hc _ (at_sub _ h)
  · exact st_sub hc _ h
  · exact st_sub hc _ (at_sub _ h)

/-- **Who covers.** -/
theorem who (A : Adm x P q m) (S : Sit x P q m) (B : Births x q) {n} (hn : Named q n) {l t}
    (ht : (.inl t) ∈ At x n l) :
    (∃ i r, Covers x P m q i r n l) ∨
    (∃ s, Occurs q (child n s) ∧ birthStep x n s = l ∧ ∀ e : PeelEvent (ST1.representative x.2.1.1.1),
      (mosaicTrace x n)[l]? = some e → (.inl t) ∈ range e.child.dart) ∨
    (∃ a s i r, Occurs q (child a s) ∧ Under (child a s) n ∧ Covers x P m q i r a (birthStep x a s)) ∨
    (∃ i r, q[i]? = some r ∧ r.address = n ∧ r.isJump = true ∧ firstAt x P m q i = l ∧
      centreOf x t ∈ (readMosaicPiece x P q m i r).cell ∧ ∀ e : PeelEvent (ST1.representative x.2.1.1.1),
      (mosaicTrace x n)[l]? = some e → (.inl t) ∉ range e.child.dart) := by
  obtain ⟨c, hc⟩ := S.caller hn
  obtain ⟨i, r, hi, hcell⟩ := A.cover (centreOf x t)
  have hv := A.valid i r hi
  have hd : (.inl t) ∈ nameDarts x n := st_sub hc _ (at_sub _ ht)
  have hr : ¬ IsCentral r := by
    rintro ⟨t1, u1, rfl⟩
    obtain ⟨pair, hp⟩ := cut_of hc
    exact (P874.central_split x hp).2.2.2 _ _ t hcell (in_roots hp hc hd)
  obtain ⟨c', hc'⟩ := caller_of hv hr
  have hd' := centre_name hc' hv hr hcell
  have ho := occurs_of hi hr
  rcases nest S B hn (named_of_occurs ho) with rfl | ⟨s, hu⟩ | ⟨s, hu⟩ | h
  · rcases centre_at hc' hi hv hr hcell ht with h | ⟨h1, h2, h3⟩
    · exact .inl ⟨i, r, h⟩
    · exact .inr (.inr (.inr ⟨i, r, hi, rfl, h1, h2, hcell, h3⟩))
  · obtain ⟨e, -, -, he, k1, k2⟩ := below_birth hu hc'
    have hb : birthStep x n s = l := by
      by_contra h'
      exact Set.disjoint_left.mp (at_disj hc h') (k2 (k1 hd')) ht
    refine .inr (.inl ⟨s, ho.up hu, hb, fun e' he' => ?_⟩)
    rw [hb] at he
    rw [Option.some.inj (he'.symm.trans he)]
    exact k1 hd'
  · obtain ⟨e, -, -, he, k1, k2⟩ := below_birth hu hc
    rcases centre_at hc' hi hv hr hcell (k2 (k1 hd)) with h | ⟨-, -, h3⟩
    · exact .inr (.inr (.inl ⟨_, s, i, r, occurs_below hn hu, hu, h⟩))
    · exact (h3 e he (k1 hd)).elim
  · exact (Set.disjoint_left.mp h hd hd').elim

/-- A ring slice, if its caller peels a face there. -/
theorem ring_of_face {i r} (hj : r.isJump = true) {t}
    (ht : centreOf x t ∈ (readMosaicPiece x P q m i r).cell) : isRing r = true := by
  cases r with
  | bridge a ε =>
    exfalso
    cases hb : (readMosaicPiece x P q m i (.bridge a ε)).before with
    | none =>
      have h : (readMosaicPiece x P q m i (.bridge a ε)).cell = ∅ := by
        unfold MosaicPiece.cell; rw [request_eq]; simp [hb]
      rw [h] at ht; exact ht.elim
    | some z =>
      have h : (readMosaicPiece x P q m i (.bridge a ε)).cell = activeEdgeTrace z := by
        unfold MosaicPiece.cell; rw [request_eq]; simp [hb]
      rw [h] at ht; exact P874.edge_centre ht
  | face a ε => rfl
  | chunk a ε t u => rfl
  | _ => simp [MosaicRequest.isJump] at hj

/-- The slices of the ring of the caller `n` at the step `l`. -/
def SliceAt (x : PalmSample) (P : ℝ) (m : MosaicMarks) (q : MosaicRequests) (n : S12.Address) (l : ℕ) (a b : ℝ) : Prop :=
  ∃ i r, q[i]? = some r ∧ r.address = n ∧ isRing r = true ∧ firstAt x P m q i = l ∧ cuts m r = (a, b)

/-- **Every base of a ring at a birth is in a slice**, or a sweep or terminal takes the step. -/
theorem ring_covered (A : Adm x P q m) (S : Sit x P q m) (B : Births x q) {n} (hn : Named q n) {l e side runs}
    (he : (mosaicTrace x n)[l]? = some e) (hs : e.step = .face side runs)
    (h1 : ¬ ∃ i r, Covers x P m q i r n l)
    (h2 : ¬ ∃ a s i r, Occurs q (child a s) ∧ Under (child a s) n ∧ Covers x P m q i r a (birthStep x a s))
    {o : ℕ} (ho : o < runs.length) :
    ∃ a b, SliceAt x P m q n l a b ∧ ⌊(runs.length : ℝ) * a⌋₊ ≤ o ∧ o < ⌊(runs.length : ℝ) * b⌋₊ := by
  obtain ⟨c, hc⟩ := S.caller hn
  obtain ⟨z, hz, hpe, hx, -, -⟩ := step_data hc he
  obtain ⟨t, ht⟩ := ring_letter hpe hx hs ho
  have ht0 : centreOf x t ∈ (facePanel x.2.1 z e).slice o (o + 1) := ht ⟨P874.centre, rfl⟩
  have h3 := exposed_at hc he hz (t := t) (by
    unfold exposedOperation
    rw [hs]
    exact .inl (slice_outer hs _ _ ht0))
  rcases who A S B hn h3.1 with h | ⟨s, -, -, h⟩ | h | ⟨i, r, hi, ha, hj, hf, hcell, -⟩
  · exact (h1 h).elim
  · exact (h3.2 (h e he)).elim
  · exact (h2 h).elim
  · have hr := ring_of_face hj hcell
    have hv := A.valid i r hi
    have hf' := hf
    rw [firstAt_eq hi] at hf'
    subst ha
    rw [← hf'] at he hz
    obtain ⟨-, -, -, k⟩ := ring_at hr hv he hz hs
    obtain ⟨k1, k2⟩ := k hcell ht0
    obtain ⟨g1, g2⟩ := ring_outer hr hv he hs
    exact ⟨_, _, ⟨i, r, hi, rfl, hr, hf, rfl⟩, g1 ▸ k1, g2 ▸ k2⟩

end CriticalFK.P1514
