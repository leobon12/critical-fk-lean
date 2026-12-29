import CriticalFK.P73FaceRingData

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open Equiv ST1 S03 P84 P84.RingData

theorem ring_base_cycle {R I : Type} [Finite R] [Finite I] (G : RingData R I) (i : I) (x : R)
    (h : G.p.SameCycle (G.base i) x) : ∃ j, G.base j = x := by
  exact same_forward (fun x => ∃ j, G.base j = x)
    (by rintro _ ⟨j, rfl⟩; obtain ⟨j', -, hj'⟩ := G.p_base j; exact ⟨j', hj'.symm⟩)
    h ⟨i, rfl⟩

variable {s l : ℕ} (D : Disk s) (E : Disk l) (k : ℕ) (hk : 0 < k) (hle : k ≤ s+1)
  (w : RingWord k l)

abbrev faceRoot : FaceOuter D E := .inl (.inl (.inr ()))

theorem faceRing_base_uncrossed (i : Fin (k+l)) :
    ¬ faceOuterCrossed D E ((faceRing D E k hk hle w).base i) := by
  cases hi : w.val i
  · obtain ⟨n, d, hd, he⟩ := faceRing_red D E k hk hle w i hi
    rw [he]
    obtain ⟨c, hc, hb⟩ := disk_color E
    exact (hb n d hd).2
  · rw [faceRing_blue D E k hk hle w i hi]
    exact chord_boundary_uncrossed D k hk hle _ (Or.inl
      ((permGraph_reachable_iff _ _ _).mp (permGraph_iterate _ _ _)))

theorem faceRoot_not_base (i : Fin (k+l)) :
    (faceRing D E k hk hle w).base i ≠ faceRoot D E := by
  cases hi : w.val i
  · obtain ⟨n, d, hd, he⟩ := faceRing_red D E k hk hle w i hi
    rw [he]; exact Sum.inr_ne_inl
  · rw [faceRing_blue D E k hk hle w i hi]
    intro h
    have he := Sum.inl.inj h
    have ht := (permGraph_reachable_iff _ _ _).mp
      (permGraph_iterate (chordFace D k) (.inr ()) (rk w.val i.val true))
    rw [he] at ht
    exact chordFace_separate D k hk hle ht.symm

theorem faceOuter_tri (x : FaceOuter D E)
    (hx : ∀ i, (faceRing D E k hk hle w).base i ≠ x)
    (hr : ¬ (faceOuterPerm D E k).SameCycle (faceRoot D E) x) :
    Tri (faceOuterPerm D E k) (faceOuterCrossed D E) x := by
  let G := faceRing D E k hk hle w
  rcases x with x | x
  · have hn : ¬ (chordFace D k).SameCycle (.inr ()) x := by
      intro h
      obtain ⟨i, hi⟩ := (word_blue w).mpr hk
      have hb := faceRing_blue D E k hk hle w i hi
      have ht := (permGraph_reachable_iff _ _ _).mp
        (permGraph_iterate (chordFace D k) (.inr ()) (rk w.val i.val true))
      have hc : G.p.SameCycle (G.base i) (.inl x) := by
        rw [hb]
        exact (P182.sum_same_ll _ _ _ _).mpr (ht.symm.trans h)
      obtain ⟨j, hj⟩ := ring_base_cycle G i _ hc
      exact hx j hj
    have hr' : ¬ (chordFace D k).SameCycle (.inl (.inr ())) x := by
      intro h
      exact hr ((P182.sum_same_ll _ _ _ _).mpr h)
    exact (Tri.map (Sum.inl : ChordDart D → FaceOuter D E) Sum.inl_injective
      (fun _ => rfl) (fun _ => Iff.rfl)).mp (chord_tri D k hk hle x hn hr')
  · rcases disk_cases E with ⟨-, h⟩ | ⟨r, c, h, hbd⟩
    · exact isEmptyElim x
    · have hn : ¬ (dP E).SameCycle r x := by
        intro hs
        obtain ⟨i, hi⟩ := (word_red w).mpr h.pos
        obtain ⟨n, d, hd, he⟩ := faceRing_red D E k hk hle w i hi
        rw [hbd] at hd
        cases hd
        have ht := (permGraph_reachable_iff _ _ _).mp (permGraph_iterate (dP E) r n)
        have hc : G.p.SameCycle (G.base i) (.inr x) := by
          rw [he]
          exact (P182.sum_same_rr _ _ _ _).mpr (ht.symm.trans hs)
        obtain ⟨j, hj⟩ := ring_base_cycle G i _ hc
        exact hx j hj
      exact (Tri.map (Sum.inr : DiskDart E → FaceOuter D E) Sum.inr_injective
        (fun _ => rfl) (fun _ => Iff.rfl)).mp (h.tri x hn)

theorem faceRing_coloring : ∃ c : (faceRing D E k hk hle w).Y → Bool,
    Col (faceRing D E k hk hle w).gFlip (faceRing D E k hk hle w).gNext
      (Sum.elim (faceOuterCrossed D E) (fun _ => True)) c ∧
    ∀ x, (faceRing D E k hk hle w).nextP.SameCycle (.inl (faceRoot D E)) x → c x = true := by
  let G := faceRing D E k hk hle w
  obtain ⟨cD, hcD, hbD⟩ := chord_coloring D k hk hle
  obtain ⟨cE, hcE, hbE⟩ := disk_color E
  let cR : FaceOuter D E → Bool := Sum.elim cD (fun x => !cE x)
  have hcR : Col G.a G.p (faceOuterCrossed D E) cR := by
    constructor
    · rintro (x | x)
      · exact hcD.1 x
      · exact congrArg Bool.not (hcE.1 x)
    · rintro (x | x)
      · exact hcD.2 x
      · change diskCrossed E x ↔ (!cE x) ≠ !cE (dA E x)
        rw [hcE.2 x]
        simp
  have hb : ∀ i, cR (G.base i) = G.w i := by
    intro i
    cases hi : w.val i
    · obtain ⟨n, d, hd, he⟩ := faceRing_red D E k hk hle w i hi
      rw [he]
      change (!cE d) = w.val i
      rw [(hbE n d hd).1, hi]; rfl
    · rw [faceRing_blue D E k hk hle w i hi]
      change cD _ = w.val i
      rw [hi]
      exact hbD _ (Or.inl ((permGraph_reachable_iff _ _ _).mp (permGraph_iterate _ _ _)))
  refine ⟨Sum.elim cR Prod.snd, ring_coloring G _ _ hcR hb, ?_⟩
  intro x hx
  obtain ⟨z, rfl, hz⟩ := (ring_outer_cycle G (faceRoot D E)
    (faceRoot_not_base D E k hk hle w) _).mp hx
  rcases z with z | z
  · exact hbD z (Or.inr ((P182.sum_same_ll _ _ _ _).mp hz))
  · exact (P182.sum_same_lr _ _ _ _ hz).elim

#print axioms faceOuter_tri
#print axioms faceRing_coloring
end CriticalFK.P73
