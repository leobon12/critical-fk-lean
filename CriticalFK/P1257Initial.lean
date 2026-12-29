import CriticalFK.P506Plan
import CriticalFK.P490Near

/-! P1257: `P506.Gap1` (initial geometry of the joined disk) for BOTH boundary colours. Replaces
`P1281.Gap1_of`, which was written for the blue colour. The lemmas on the ring are those of `P490Cap`
and `P490Near` with the colour of the anchor as a parameter; the assembly is the one of P1281. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1257.Initial
open ST1 S03 I01 P490

section
variable {D : S08.Filling} {J : JoinedDisk D.1 D.2} {red : Bool}

theorem ring_flag (h : Coloured.ExactAt red J) (y : Fin (D.1+0) × Bool) : ∃ t, J.darts (.inl t) = .inr y := by
  obtain ⟨t, ht⟩ := (h.2.2.2.1 (J.darts.symm (.inr y))).2 (by rw [Equiv.apply_symm_apply]; trivial)
  exact ⟨t, by rw [← ht, Equiv.apply_symm_apply]⟩

theorem ring_seam (h : Coloured.ExactAt red J) {t : Flag (ST4.size J.index)} {i : Fin (D.1+0)} (ht : J.darts (.inl t) = .inr (i, true)) :
    P70.firstFlag (mp J) t ∧ J.darts (.inl (seam (mp J) t)) = .inr (i, false) := by
  have h1 := h.2.2.1 (.inl t)
  rw [ht, cap_next] at h1
  by_cases h2 : P70.firstFlag (mp J) t
  · refine ⟨h2, ?_⟩
    rw [← h1]; exact congrArg J.darts (ite_eq_left h2).symm
  · have h3 : tutteNext (mp J) (.inl t) = .inr (triangleOf (mp J) t) := ite_eq_right h2
    rw [h3] at h1
    obtain ⟨u, hu⟩ := (h.2.2.2.1 (.inr (triangleOf (mp J) t))).2 (by rw [h1]; trivial)
    cases hu

theorem ring_seam' (h : Coloured.ExactAt red J) {t : Flag (ST4.size J.index)} {i : Fin (D.1+0)} (ht : J.darts (.inl t) = .inr (i, false)) :
    J.darts (.inl (seam (mp J) t)) = .inr (i, true) := by
  obtain ⟨u, hu⟩ := ring_flag h (i, true)
  have h1 := (ring_seam h hu).2
  have : t = seam (mp J) u := Sum.inl.inj (J.darts.injective (ht.trans h1.symm))
  rw [this, P70.seam_involutive]; exact hu

theorem ring_ind (h : Coloured.ExactAt red J) {Q : Flag (ST4.size J.index) → Prop} (h0 : Q J.anchor)
    (h1 : ∀ t, Ring J t → Q t → Q (across (mp J).1.val 1 t)) (h2 : ∀ t, Ring J t → Q t → Q (seam (mp J) t))
    {t : Flag (ST4.size J.index)} (ht : Ring J t) : Q t := by
  obtain ⟨i₀, hi, ha⟩ := h.2.2.2.2
  have key : ∀ i, ∀ t, J.darts (.inl t) = .inr (i, true) → Q t := by
    refine cyclic_ind hi (fun t ht => ?_) fun i ih t ht => ?_
    · obtain rfl := Sum.inl.inj (J.darts.injective (ht.trans ha.symm)); exact h0
    · obtain ⟨u, hu⟩ := ring_flag h (i, true)
      have h3 : J.darts (.inl (across (mp J).1.val 1 u)) = .inr (cyclicNext i, false) := by
        have := h.2.1 (.inl u); rw [hu] at this; exact this
      have h4 := ring_seam' h h3
      obtain rfl := Sum.inl.inj (J.darts.injective (ht.trans h4.symm))
      exact h2 _ ⟨_, h3⟩ (h1 _ ⟨_, hu⟩ (ih u hu))
  obtain ⟨⟨i, _ | _⟩, ht⟩ := ht
  · have h4 := ring_seam' h ht
    have := h2 _ ⟨_, h4⟩ (key i _ h4)
    rwa [P70.seam_involutive] at this
  · exact key i t ht

/-- The first ring flags carry the colour of the anchor. -/
theorem ring_bit (h : Coloured.ExactAt red J) {t : Flag (ST4.size J.index)} (ht : Ring J t) :
    t.2 = red ↔ P70.firstFlag (mp J) t := by
  obtain ⟨i₀, hi, ha⟩ := h.2.2.2.2
  refine ring_ind h (Q := fun t => (t.2 = red ↔ P70.firstFlag (mp J) t)) ?_ ?_ ?_ ht
  · exact iff_of_true h.1 (ring_seam h ha).1
  · rintro t ⟨⟨i, b⟩, ht⟩ hq
    have h5 := h.2.1 (.inl t)
    rw [ht] at h5
    rw [P70.across_bit]
    have hfirst : ∀ {u : Flag (ST4.size J.index)} {i b}, J.darts (.inl u) = .inr (i, b) →
        (P70.firstFlag (mp J) u ↔ b = true) := by
      intro u i b hu
      cases b
      · have h6 := (ring_seam h (ring_seam' h hu)).1
        rw [P70.firstFlag_seam] at h6
        simpa using h6
      · simpa using (ring_seam h hu).1
    rw [hfirst ht] at hq
    cases b
    · rw [hfirst (show J.darts (.inl (across (mp J).1.val 1 t)) = .inr (cyclicPrev i, true) from h5)]
      cases red <;> cases h7 : t.2 <;> simp_all
    · rw [hfirst (show J.darts (.inl (across (mp J).1.val 1 t)) = .inr (cyclicNext i, false) from h5)]
      cases red <;> cases h7 : t.2 <;> simp_all
  · intro t _ hq
    rw [P70.seam_bit, P70.firstFlag_seam, ← hq]
    cases red <;> cases t.2 <;> simp

theorem darts_next (h : Coloured.ExactAt red J) {x : TutteSide (mp J)} {d : DiskDart D.2} (hx : J.darts x = .inl (.inl d)) :
    (∃ i, boundaryDart D.2 i.val = some d ∧ J.darts (tutteNext (mp J) x) = .inr (i, true)) ∨
      (¬ Slot D.2 d ∧ J.darts (tutteNext (mp J) x) = .inl (.inl (diskNext D.2 d))) := by
  rw [h.2.2.1, hx]
  by_cases H : ∃ i, ringBase (capWord D.1) D.2 pointDisk i = some (.inl (.inl d))
  · left
    refine ⟨H.choose, ?_, by simp only [ringNext]; rw [dite_eq_left H]; rfl⟩
    have h1 := H.choose_spec
    rw [cap_base] at h1
    obtain ⟨a, ha, he⟩ := Option.map_eq_some_iff.1 h1
    rw [ha]; exact congrArg some (Sum.inl.inj (Sum.inl.inj he))
  · right
    refine ⟨fun h1 => H ?_, by simp only [ringNext]; rw [dite_eq_right H]⟩
    obtain ⟨m, hm, h1⟩ := h1.lt
    exact ⟨⟨m, hm⟩, by rw [cap_base, h1]; rfl⟩

theorem ring_base (h : Coloured.ExactAt red J) {x : TutteSide (mp J)} {i : Fin (D.1+0)} (hx : J.darts x = .inr (i, false)) :
    ∃ d, boundaryDart D.2 i.val = some d ∧ J.darts (tutteNext (mp J) x) = .inl (.inl d) := by
  obtain ⟨d, hd⟩ := bd_exists D.2 (by have := i.isLt; omega) i.val
  refine ⟨d, hd, ?_⟩
  rw [h.2.2.1, hx]
  simp only [ringNext]
  rw [ite_eq_right (show ¬ false = (capWord D.1).val i from Bool.false_ne_true), cap_base, hd]; rfl

theorem link_origin (h : Coloured.ExactAt red J) {x : TutteSide (mp J)} {i : Fin (D.1+0)} (hx : J.darts x = .inr (i, true)) :
    ∃ d, boundaryDart D.2 (i.val + 1) = some d ∧ S48.origin J d = sideOrigin (mp J) x := by
  have h1 : J.darts (tutteFlip (mp J) x) = .inr (cyclicNext i, false) := by rw [h.2.1, hx]; rfl
  obtain ⟨d, h2, h3⟩ := ring_base h h1
  refine ⟨d, ?_, by rw [origin_eq h3, origin_turn]⟩
  rw [← h2, ← P160.boundary_mod]; rfl

theorem origin_Turn (h : Coloured.ExactAt red J) : Turn D (S48.origin J) := by
  intro a
  obtain ⟨x, hx⟩ := J.darts.surjective (.inl (.inl a))
  have hy : J.darts (tutteFlip (mp J) x) = .inl (.inl (diskFlip D.2 a)) := by rw [h.2.1, hx]; rfl
  rw [origin_eq hx, ← origin_turn (mp J) x]
  rcases darts_next h hy with ⟨i, h1, h2⟩ | ⟨-, h2⟩
  · obtain ⟨d, h3, h4⟩ := link_origin h h2
    rw [← h4]
    have := (bd_next D.2 h1).symm.trans h3
    rw [Option.some.inj this]
  · exact origin_eq h2

end

theorem Gap1_of : CriticalFK.P506.Gap1 := by
  intro red p D J h
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · obtain ⟨i, -, -⟩ := h.2.2.2.2
    exact Fin.elim0 i
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    exact Sum.inl.inj (Sum.inl.inj (J.darts.symm.injective hab))
  · intro a
    apply J.darts.injective
    change J.darts (J.darts.symm (.inl (.inl (diskFlip D a)))) = _
    rw [Equiv.apply_symm_apply, h.2.1]
    change _ = ringFlip D pointDisk (J.darts (J.darts.symm (.inl (.inl a))))
    rw [Equiv.apply_symm_apply]
    rfl
  · intro a ha
    rcases darts_next (D := ⟨p, D⟩) h
        (J.darts.apply_symm_apply (.inl (.inl a))) with ⟨i, hi, _⟩ | ⟨_, hn⟩
    · exact (ha i.val (by simpa only [Coloured.interiorAt, JoinedDisk.interior, Nat.add_zero] using i.isLt) hi).elim
    · apply J.darts.injective
      exact (J.darts.apply_symm_apply _).trans hn.symm
  · intro a
    exact ((h.2.2.2.1 (J.darts.symm (.inl (.inl a)))).trans
      (by rw [Equiv.apply_symm_apply]; rfl)).symm
  · exact Initial.origin_Turn (D := ⟨p, D⟩) h
  · intro i a ha
    have hs : P490.Slot D a := ⟨i, ha⟩
    obtain ⟨x, hx⟩ := J.darts.surjective (.inl (.inl a))
    cases x with
    | inl t =>
      have hcross := (h.2.2.2.1 (.inl t)).1 ⟨t, rfl⟩
      rw [hx] at hcross
      exact (hs.uncrossed hcross).elim
    | inr q =>
      refine ⟨q, ?_, ?_⟩
      · change J.darts.symm (.inl (.inl a)) = .inr q
        rw [← hx, Equiv.symm_apply_apply]
      · rcases darts_next (D := ⟨p, D⟩) h hx with ⟨j, _, hj⟩ | ⟨hn, _⟩
        · have hr : P490.Ring (D := ⟨p, D⟩) J
              (triangleFlag (representative J.sample.1) q) := ⟨_, hj⟩
          have h1 := (ring_bit (D := ⟨p, D⟩) h hr).2 (P70.triangleFlag_first _ _)
          change _ = !(!red)
          rw [h1, Bool.not_not]
        · exact (hn hs).elim

#print axioms Gap1_of

end CriticalFK.P1257.Initial
