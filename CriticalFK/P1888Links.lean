import CriticalFK.P1830Defs
import CriticalFK.P872Root
import CriticalFK.P85Loops

/-! P1888, one finite map: the links of the central loop are the letters of the central ring, one for one, and the whole flag of a link lies in
the slice of its letter. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1888
open I01 S03 ST1

section ring
variable {n : ℕ+} {m : MarkedLoop n} {k l : ℕ} {w : RingWord k l} {D : Disk k} {E : Disk l}
  {e : TutteSide (representative m.map) ≃ RingDart D E}

/-- Every flag of the loop is a dart of the ring. -/
theorem on_ring (H : RingInOriginal m w D E e) {t : Flag n}
    (ht : (interfaceGraph (representative m.map).1.val (representative m.map).2).connectedComponentMk t = m.loop) :
    ∃ i b, e (.inl t) = .inr (i, b) := by
  have h1 : ∀ a, (∃ i b, e (.inl a) = .inr (i, b)) → ∃ i b, e (.inl (across (representative m.map).1.val 1 a)) = .inr (i, b) := by
    rintro a ⟨i, b, h⟩
    have h2 : e (.inl (across (representative m.map).1.val 1 a)) = ringFlip D E (e (.inl a)) := H.1 (.inl a)
    rw [h2, h]
    cases b
    exacts [⟨_, _, rfl⟩, ⟨_, _, rfl⟩]
  have h2 : ∀ a, (∃ i b, e (.inl a) = .inr (i, b)) → ∃ i b, e (.inl (seam (representative m.map) a)) = .inr (i, b) := by
    rintro a ⟨i, b, h⟩
    obtain ⟨u, hu, hau⟩ := P872.ring_triangle H h
    exact ⟨i, P872.ring_partner H hu ((P872.triangle_seam a).trans hau)⟩
  have b1 : ∀ a, across (representative m.map).1.val 1 (across (representative m.map).1.val 1 a) = a := fun a => by
    simpa using congrArg id (P70.across_involutive (representative m.map).1.val 1 a)
  have key : ∀ {a b : Flag n}, (interfaceGraph (representative m.map).1.val (representative m.map).2).Adj a b →
      (∃ i c, e (.inl a) = .inr (i, c)) → ∃ i c, e (.inl b) = .inr (i, c) := by
    rintro a b ⟨-, (h | h) | (h | h)⟩ ha
    · rw [← h]; exact h1 _ ha
    · rw [← h]; exact h2 _ ha
    · rw [show b = across (representative m.map).1.val 1 a by rw [← h, b1]]; exact h1 _ ha
    · rw [show b = seam (representative m.map) a by rw [← h]; exact (P70.seam_involutive _ b).symm]; exact h2 _ ha
  obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact (m.onLoop.trans ht.symm)
  have hs : ∃ i b, e (.inl m.start) = .inr (i, b) := by obtain ⟨i, -, h⟩ := H.2.2.2; exact ⟨i, true, h⟩
  clear ht
  revert hs p
  generalize m.start = s
  intro p hs
  induction p with
  | nil => exact hs
  | cons h _ ih => exact ih (key h hs)
end ring

variable {x : PalmSample}

/-- **Links and letters.** -/
theorem central_links {pair} (h : embeddedCut (markedLoop x) = some pair) :
    ∃ ι : Flag (ST4.size x.1) → Fin (centralPanel x).length,
      (∀ t ∈ P85.starts (representative x.2.1.1.1) (markedLoop x).loop,
        t ∈ (centralPanel x).sliceFlags ((centralPanel x).baseIndex (ι t)) ((centralPanel x).baseIndex (ι t) + 1)) ∧
      InjOn ι (P85.starts (representative x.2.1.1.1) (markedLoop x).loop) ∧
      (P85.starts (representative x.2.1.1.1) (markedLoop x).loop).card = (centralPanel x).length := by
  unfold embeddedCut at h
  dsimp only at h
  cases hq : selectedCut (markedLoop x)
      (bluePerimeter (ST1.representative (markedLoop x).map) (markedLoop x).loop)
      (redPerimeter (ST1.representative (markedLoop x).map) (markedLoop x).loop) with
  | none => rw [hq] at h; simp only [bind, Option.bind] at h; contradiction
  | some q =>
    rw [hq] at h
    simp only [bind, Option.bind] at h
    split at h
    case isFalse => contradiction
    case isTrue hex =>
    have hp : centralPanel x = ⟨palmBlue x + palmRed x, palmBlue x,
        (fun i => ((List.ofFn q.1.val).take (i.val+1)).count true - 1),
        (fun i => crossedFlag (hex.choose.symm (.inr (i,q.1.val i)))),
        (fun i => (ringBase q.1 q.2.1 q.2.2 i).map (fun a => sideNumber (hex.choose.symm a))), q.1.val⟩ := by
      unfold centralPanel palmBlue palmRed
      dsimp only
      rw [hq]
      exact dite_eq_left hex
    have H := hex.choose_spec
    set e := hex.choose
    obtain ⟨i₀, -, -⟩ := H.2.2.2
    have key : ∀ t : Flag (ST4.size x.1), ∃ i : Fin (palmBlue x + palmRed x), t ∈ P85.starts (representative x.2.1.1.1) (markedLoop x).loop →
        ∃ u, e.symm (.inr (i, q.1.val i)) = .inl u ∧ triangleOf (representative x.2.1.1.1) t = triangleOf (representative x.2.1.1.1) u := by
      intro t
      by_cases ht : t ∈ P85.starts (representative x.2.1.1.1) (markedLoop x).loop
      · obtain ⟨i, b, hi⟩ := on_ring H (Finset.mem_filter.1 ht).2.1
        exact ⟨i, fun _ => P872.ring_triangle H hi⟩
      · exact ⟨i₀, fun h => absurd h ht⟩
    choose ι hι using key
    generalize centralPanel x = r at hp ⊢
    subst hp
    refine ⟨ι, fun t ht => ?_, fun t ht t' ht' he => ?_, P85.starts_card _ _⟩
    · obtain ⟨u, h1, h2⟩ := hι t ht
      exact ⟨ι t, le_rfl, Nat.lt_succ_self _, u, by dsimp only; rw [h1]; rfl, h2⟩
    · obtain ⟨u, h1, h2⟩ := hι t ht
      obtain ⟨u', h1', h2'⟩ := hι t' ht'
      rw [← he, h1] at h1'
      cases h1'
      rcases P874.triangle_flags (h2.trans h2'.symm) with h3 | h3
      · exact h3.symm
      · have b1 := (Finset.mem_filter.1 ht).2.2
        have b2 := (Finset.mem_filter.1 ht').2.2
        rw [h3, P70.seam_bit, b1] at b2
        cases b2

/-- A sum over the links is a sum over the letters. -/
theorem links_sum {ι : Flag (ST4.size x.1) → Fin (centralPanel x).length} {S : Finset (Flag (ST4.size x.1))} (hi : InjOn ι S)
    (hc : S.card = (centralPanel x).length) (G : Fin (centralPanel x).length → ℝ) : ∑ t ∈ S, G (ι t) = ∑ i, G i := by
  have : S.image ι = Finset.univ := Finset.eq_univ_of_card _ (by rw [Finset.card_image_of_injOn hi, hc, Fintype.card_fin])
  rw [← this, Finset.sum_image hi]

theorem links_eq (x : PalmSample) : P1830.linksOf (P704.bareOf x) (P1830.loopThrough (P704.bareOf x) x.2.2) =
    P85.starts (representative x.2.1.1.1) (markedLoop x).loop := by
  ext t
  exact ⟨fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 h).2⟩,
    fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 h).2⟩⟩

end CriticalFK.P1888
#print axioms CriticalFK.P1888.central_links
#print axioms CriticalFK.P1888.links_eq
