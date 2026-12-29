import CriticalFK.P2224Ring
import CriticalFK.P2129Meet
import CriticalFK.P2132Plan

/-! P2224: `P2132.Gap1`. A slice of a ring is an interval of the cyclic word of its panel (`Cut`, `cut_of`). `RimOrder` is the lemma on the ring (`P2224.near`) read at positions; two
slices with one common loop belong to one ring (`one_ring`: the loop stays in the darts which the ring uses up, `P2129.cons_meet`), and there `Separate` makes the intervals disjoint. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2224
open I01 S03 P1856 P2051 P2129 P2132 P872 P873 P2138 P2045
open P865 (Adm request_eq isRing)

variable {S : Scene}

/-- The piece number k shows an interval lo ≤ base < hi of the ring r; its triangles are the flags φ i b. -/
structure Cut (S : Scene) (k : ℕ) (r : RingPanel S.map) (φ : Fin r.length → Bool → Fl S) (lo hi : ℕ) : Prop where
  ringed : Ringed r φ
  read : ∀ y p t, At S (k,y) p t → ∃ i b, t = φ i b ∧ (places r lo hi (decide (y = 0)))[p]? = some i

theorem cut_read {k : ℕ} {r : RingPanel S.map} {φ : Fin r.length → Bool → Fl S} (R : Ringed r φ) {lo hi : ℕ}
    (h : ∀ y, rim S k y = ([r.interface lo hi true,r.interface lo hi false][y]?).getD []) : Cut S k r φ lo hi := by
  refine ⟨R, fun y p t a => ?_⟩
  have h1 := a.2
  dsimp only at h1
  rw [h y] at h1
  match y with
  | 0 => exact read_place R h1
  | 1 => exact read_place R h1
  | y + 2 => simp at h1

theorem ring_rim {k i r} (H : Num S k i r) (hr : isRing r = true ∨ IsCentral r) (y : ℕ) :
    rim S k y = ([(pc S i r).panel.interface (pc S i r).outerStart (pc S i r).outerStop true,(pc S i r).panel.interface (pc S i r).outerStart (pc S i r).outerStop false][y]?).getD [] := by
  unfold P2051.rim
  rw [H.piece, Option.map_some, Option.getD_some, request_eq]
  rcases hr with hr | ⟨a, b, rfl⟩
  · cases r <;> simp only [isRing, Bool.false_eq_true] at hr <;> rfl
  · dsimp only; unfold MosaicPiece.outputs; rw [request_eq]

/-- A slice of a designated ring. -/
theorem cut_ring {k i r z e s runs φ} (H : Num S k i r) (hr : isRing r = true) (L : Sliced S i r z e s runs φ) :
    Cut S k (facePanel S.real.sample.2.1 z e) φ (pc S i r).outerStart (pc S i r).outerStop :=
  cut_read L.ringed fun y => by rw [ring_rim H (.inl hr), L.panel]

theorem central_eq {i a b} : (pc S i (.central a b)).panel = centralPanel S.real.sample := by unfold MosaicPiece.panel; rw [request_eq]

/-- A slice of the central ring. -/
theorem cut_central {k i a b φ} (H : Num S k i (.central a b)) (R : Ringed (centralPanel S.real.sample) φ) :
    Cut S k (centralPanel S.real.sample) φ (pc S i (.central a b)).outerStart (pc S i (.central a b)).outerStop :=
  cut_read R fun y => by rw [ring_rim H (.inr ⟨a, b, rfl⟩), central_eq]

theorem cut_of (hF : S.Fit) {k} (h : IsRing S k) : ∃ r φ lo hi, Cut S k r φ lo hi := by
  obtain ⟨r, h1, h2⟩ := h
  obtain ⟨i, H⟩ := num_of_request h1
  rcases h2 with h2 | ⟨a, b, rfl⟩
  · obtain ⟨z, e, s, runs, φ, L⟩ := H.sliced hF h2
    exact ⟨_, _, _, _, cut_ring H h2 L⟩
  · obtain ⟨φ, R⟩ := central_ringed S.real.sample
    exact ⟨_, _, _, _, cut_central H R⟩

/-- **One rim of a ring.** -/
theorem rim_order {k : ℕ} {r φ lo hi} (C : Cut S k r φ lo hi) (y : ℕ) : RimOrder S (k,y) := by
  have s := places_sorted (r := r) lo hi (decide (y = 0))
  refine ⟨fun p p₁ p' t t₁ t' a a₁ _ _ _ _ => ?_, fun L p₀ p p' t₀ t t' a₀ a a' h0 h1 _ ⟨w, hw⟩ => ?_, fun L p p' p₁ t t' t₁ a a' a₁ h0 h1 _ ⟨w, hw⟩ => ?_⟩
  · obtain ⟨i, b, rfl, -⟩ := C.read _ _ _ a
    obtain ⟨j, c, rfl, -⟩ := C.read _ _ _ a₁
    exact one_loop C.ringed _ _ _ _
  · obtain ⟨i₀, b₀, rfl, e₀⟩ := C.read _ _ _ a₀
    obtain ⟨i, b, rfl, e⟩ := C.read _ _ _ a
    obtain ⟨j, c, rfl, e'⟩ := C.read _ _ _ a'
    have g0 := pos_gap s e₀ e h0
    have g1 := pos_gap s e e' h1
    have := j.isLt
    rcases near C.ringed w hw with h | h
    · left; omega
    · right; omega
  · obtain ⟨i, b, rfl, e⟩ := C.read _ _ _ a
    obtain ⟨j, c, rfl, e'⟩ := C.read _ _ _ a'
    obtain ⟨i₁, b₁, rfl, e₁⟩ := C.read _ _ _ a₁
    have g0 := pos_gap s e e' h0
    have g1 := pos_gap s e' e₁ h1
    have := i₁.isLt
    rcases near C.ringed w hw with h | h
    · left; omega
    · right; omega

/-! ### Two slices -/

/-- What a piece uses up is closed under steps of the loop. -/
theorem cons_loop {i r} {t u : Fl S} (h : Same S t u) (ht : .inl t ∈ Cs S i r) : .inl u ∈ Cs S i r := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact ht
  | cons h w ih =>
    refine ih ?_
    rcases step_cases h with rfl | rfl
    · exact cons_flip.2 ht
    · exact cons_seam.2 ht

theorem at_side {k i r y p t} (H : Num S k i r) (a : At S (k,y) p t) : Side (P1856.rawSides (pc S i r)) t := (H.place t).1 a.1

/-- A designated ring and the central ring are different loops. -/
theorem no_central (hF : S.Fit) {k i r k' i' a b} (H : Num S k i r) (hr : isRing r = true) (H' : Num S k' i' (.central a b)) {y p y' p' t t'}
    (h : At S (k,y) p t) (h' : At S (k',y') p' t') (hs : Same S t t') : False := by
  have hv := (adm hF).valid i r H.2
  have hc : ∀ t u, r ≠ .central t u := by rintro _ _ rfl; cases hr
  have h1 := cons_loop hs (H.side_cons hF hc (at_side H h))
  obtain ⟨c, hc, h2⟩ := cons_sub hv (.inr (.inr hr)) h1
  obtain ⟨pair, hp⟩ := P865.cut_of hc
  have h3 : whole (pc S i' (.central a b)) t' := H'.side_whole hF (at_side H' h')
  have h4 := h3 ⟨P874.centre, rfl⟩
  unfold MosaicPiece.cell at h4
  rw [request_eq] at h4
  dsimp only at h4
  rw [central_eq] at h4
  exact (P874.central_split _ hp).2.2.2 _ _ _ h4 (P865.in_roots hp hc h2)

/-- **The ends of the slices.** -/
theorem slice_ends (hF : S.Fit) : SliceEnds S := by
  rintro k k' y ⟨r, h1, h2⟩ ⟨r', h1', h2'⟩ hk L p p' t t' a a' hw
  obtain ⟨i, H⟩ := num_of_request h1
  obtain ⟨i', H'⟩ := num_of_request h1'
  have A := adm hF
  have hi : i ≠ i' := fun h => hk (K19.member_unique hF H.1 (h ▸ H'.1))
  have hsep := A.separate i r i' r' H.2 H'.2 hi
  -- two disjoint intervals of one ring
  have main : ∀ {r : RingPanel S.map} {φ lo hi lo' hi'}, Cut S k r φ lo hi → Cut S k' r φ lo' hi' → hi ≤ lo' ∨ hi' ≤ lo →
      p ≤ L ∨ ∀ p₀ t₀, At S (k,y) p₀ t₀ → p₀ ≤ p + L := by
    intro r φ lo hi lo' hi' C C' hd
    obtain ⟨w, hw⟩ := hw
    obtain ⟨j, b, rfl, e⟩ := C.read _ _ _ a
    obtain ⟨j', b', rfl, e'⟩ := C'.read _ _ _ a'
    have g := mem_places e'
    refine (leave C.ringed e (j := j') (by omega) w hw).imp id fun h p₀ t₀ a₀ => ?_
    obtain ⟨i₀, -, -, e₀⟩ := C.read _ _ _ a₀
    exact h p₀ i₀ e₀
  rcases h2 with hr | ⟨x, x', rfl⟩ <;> rcases h2' with hr' | ⟨u, u', rfl⟩
  · have hc : ∀ t u, r ≠ .central t u := by rintro _ _ rfl; cases hr
    have hc' : ∀ t u, r' ≠ .central t u := by rintro _ _ rfl; cases hr'
    obtain ⟨-, -, hn, hf⟩ := cons_meet hF H H' hk (at_side H a) (at_side H' a') (cons_loop hw.same (H.side_cons hF hc (at_side H a)))
      (H'.side_cons hF hc' (at_side H' a'))
    obtain ⟨z, e, s, runs, φ, D⟩ := H.sliced hF hr
    obtain ⟨z', e', s', runs', φ', D'⟩ := H'.sliced hF hr'
    have hz : z = z' := Option.some.inj (D.state.symm.trans (by rw [hn, hf]; exact D'.state))
    have he : e = e' := Option.some.inj (D.trace.symm.trans (by rw [hn, hf]; exact D'.trace))
    subst hz he
    refine main (cut_ring H hr D) ⟨D.ringed, (cut_read D.ringed fun y => by rw [ring_rim H' (.inl hr'), D'.panel]).read⟩ ?_
    obtain ⟨_, _, _, _, _, -, -, -, -, l1, -⟩ := P865.ring_read hr (A.valid i r H.2)
    obtain ⟨_, _, _, _, _, -, -, -, -, l2, -⟩ := P865.ring_read hr' (A.valid i' r' H'.2)
    have l1 : (pc S i r).last = (pc S i r).first + 1 := l1
    have l2 : (pc S i' r').last = (pc S i' r').first + 1 := l2
    unfold MosaicPiece.Separate at hsep
    rw [request_eq, request_eq] at hsep
    have key : (pc S i r).last ≤ (pc S i' r').first ∨ (pc S i' r').last ≤ (pc S i r).first ∨ (r.isJump = true ∧ r'.isJump = true ∧ (pc S i r).first = (pc S i' r').first ∧
        ((pc S i r).outerStop ≤ (pc S i' r').outerStart ∨ (pc S i' r').outerStop ≤ (pc S i r).outerStart)) := by
      cases r <;> simp only [isRing, Bool.false_eq_true] at hr <;> cases r' <;> simp only [isRing, Bool.false_eq_true] at hr' <;> exact hsep hn
    rcases key with h | h | ⟨-, -, -, h⟩
    · omega
    · omega
    · exact h
  · exact (no_central hF H hr H' a a' hw.same).elim
  · exact (no_central hF H' hr' H a' a hw.same.symm).elim
  · obtain ⟨φ, R⟩ := central_ringed S.real.sample
    refine main (cut_central H R) (cut_central H' R) ?_
    unfold MosaicPiece.Separate at hsep
    rw [request_eq, request_eq] at hsep
    exact hsep

/-- **`P2132.Gap1`.** -/
theorem Gap1_of : CriticalFK.P2132.Gap1 := fun _ _ hF _ =>
  ⟨fun q h => by obtain ⟨_, _, _, _, C⟩ := cut_of hF h; exact rim_order C q.2, slice_ends hF⟩

end CriticalFK.P2224
#print axioms CriticalFK.P2224.Gap1_of
