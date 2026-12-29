import CriticalFK.P73RingBoundaryCycles

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open ST1 S03 Equiv P84

variable {R : Type} {m m' : ℕ}

def reindexFinRing (h : m = m') (G : RingData R (Fin m)) : RingData R (Fin m') := h ▸ G

theorem reindexFinRing_a (h : m = m') (G : RingData R (Fin m)) : (reindexFinRing h G).a = G.a := by cases h; rfl
theorem reindexFinRing_p (h : m = m') (G : RingData R (Fin m)) : (reindexFinRing h G).p = G.p := by cases h; rfl
theorem reindexFinRing_w (h : m = m') (G : RingData R (Fin m)) (i : Fin m') :
    (reindexFinRing h G).w i = G.w (finCongr h.symm i) := by cases h; rfl
theorem reindexFinRing_base (h : m = m') (G : RingData R (Fin m)) (i : Fin m') :
    (reindexFinRing h G).base i = G.base (finCongr h.symm i) := by cases h; rfl
theorem reindexFinRing_s (h : m = m') (G : RingData R (Fin m)) (hs : G.s = cycP m) :
    (reindexFinRing h G).s = cycP m' := by cases h; exact hs

theorem reindexFinRing_count (h : m = m') (G : RingData R (Fin m)) (b : Bool) :
    (Finset.univ.filter (fun i => (reindexFinRing h G).w i = b)).card =
      (Finset.univ.filter (fun i => G.w i = b)).card := by cases h; rfl

def reindexFinRingEquiv (h : m = m') (G : RingData R (Fin m)) : (reindexFinRing h G).Y ≃ G.Y :=
  sumCongr (Equiv.refl R) (prodCongr (finCongr h.symm) (Equiv.refl Bool))

theorem reindexFinRing_iso (h : m = m') (G : RingData R (Fin m)) (cr : R → Prop) :
    Iso (reindexFinRing h G).gFlip (reindexFinRing h G).gNext (Sum.elim cr (fun _ => True))
      G.gFlip G.gNext (Sum.elim cr (fun _ => True)) (reindexFinRingEquiv h G) := by
  cases h
  have he : reindexFinRingEquiv rfl G = Equiv.refl G.Y := by
    apply Equiv.ext
    rintro (x | ⟨i,b⟩) <;> rfl
  rw [he]
  refine ⟨fun _ => rfl, fun _ => rfl, ?_⟩
  rintro (x | y) <;> rfl

end CriticalFK.P73
