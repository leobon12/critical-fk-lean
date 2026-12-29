import CriticalFK.P73ChordRigidity
import CriticalFK.P84Unique

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open Equiv ST1 S03 P84 P84.RingData

def crossMate {A : Type} (p : A → A) (cr : A → Prop) (x : A) : A :=
  if cr (p x) then p x else p (p x)

theorem crossMate_iso {A B : Type} {a p : A → A} {a' p' : B → B}
    {cr : A → Prop} {cr' : B → Prop} {e : A ≃ B} (h : Iso a p cr a' p' cr' e) (x : A) :
    e (crossMate p cr x) = crossMate p' cr' (e x) := by
  unfold crossMate
  rw [← h.face, ← h.cross]
  split_ifs <;> simp only [h.face]

theorem crossMate_ring {R I : Type} [Finite I] (G : RingData R I) (cr : G.Y → Prop)
    (hl : ∀ i b, cr (.inr (i, b))) (hb : ∀ i, ¬ cr (.inl (G.base i))) (i : I) (b : Bool) :
    crossMate G.gNext cr (.inr (i,b)) = .inr (i,!b) := by
  by_cases h : b = G.w i
  · subst b
    simp only [crossMate, G.gNext_same, hl, ↓reduceIte]
  · have he : b = !G.w i := by revert h; cases b <;> cases G.w i <;> simp
    subst b
    simp only [crossMate, G.gNext_diff, hb, ↓reduceIte, G.gNext_base, Bool.not_not]

def ringWalk {A : Type} (a p : A → A) (cr : A → Prop) : A → A := fun x => crossMate p cr (a x)

theorem ringWalk_iso {A B : Type} {a p : A → A} {a' p' : B → B}
    {cr : A → Prop} {cr' : B → Prop} {e : A ≃ B} (h : Iso a p cr a' p' cr' e) :
    Function.Semiconj e (ringWalk a p cr) (ringWalk a' p' cr') := by
  intro x
  rw [ringWalk, crossMate_iso h, h.flip]
  rfl

theorem ringWalk_link {R I : Type} [Finite I] (G : RingData R I) (cr : G.Y → Prop)
    (hl : ∀ i b, cr (.inr (i,b))) (hb : ∀ i, ¬ cr (.inl (G.base i))) (i : I) :
    ringWalk G.gFlip G.gNext cr (.inr (i,true)) = .inr (G.s i,true) := by
  change crossMate G.gNext cr (.inr (G.s i,false)) = _
  exact crossMate_ring G cr hl hb _ false

theorem cycP_period {m : ℕ} (i : Fin m) : Function.minimalPeriod (cycP m) i = m := by
  rw [← cycleSize_eq_period]
  have e : {j : Fin m // (cycP m).SameCycle i j} ≃ Fin m :=
    Equiv.subtypeUnivEquiv (fun _ => cycP_trans _ _)
  exact (Nat.card_congr e).trans (by simp)

theorem ringWalk_period {R : Type} {m : ℕ} (G : RingData R (Fin m)) (hs : G.s = cycP m)
    (cr : G.Y → Prop) (hl : ∀ i b, cr (.inr (i,b)))
    (hb : ∀ i, ¬ cr (.inl (G.base i))) (i : Fin m) :
    Function.minimalPeriod (ringWalk G.gFlip G.gNext cr) (.inr (i,true)) = m := by
  let f : Fin m → G.Y := fun j => .inr (j,true)
  have hf : Function.Injective f := by intro x y h; exact congrArg Prod.fst (Sum.inr.inj h)
  have hc : Function.Semiconj f (cycP m) (ringWalk G.gFlip G.gNext cr) := by
    intro j
    rw [show f j = .inr (j,true) from rfl, ringWalk_link G cr hl hb, hs]
  have he : Function.minimalPeriod (ringWalk G.gFlip G.gNext cr) (f i) =
      Function.minimalPeriod (cycP m) i := by
    rw [Function.minimalPeriod_eq_minimalPeriod_iff]
    intro n
    change (ringWalk G.gFlip G.gNext cr)^[n] (f i) = f i ↔ (cycP m)^[n] i = i
    rw [← (hc.iterate_right n).eq i, hf.eq_iff]
  exact he.trans (cycP_period i)

theorem ring_iso_length {R R' : Type} {m m' : ℕ}
    (G : RingData R (Fin m)) (G' : RingData R' (Fin m'))
    (hs : G.s = cycP m) (hs' : G'.s = cycP m')
    (cr : G.Y → Prop) (cr' : G'.Y → Prop)
    (hl : ∀ i b, cr (.inr (i,b))) (hb : ∀ i, ¬ cr (.inl (G.base i)))
    (hl' : ∀ i b, cr' (.inr (i,b))) (hb' : ∀ i, ¬ cr' (.inl (G'.base i)))
    (e : G.Y ≃ G'.Y) (h : Iso G.gFlip G.gNext cr G'.gFlip G'.gNext cr' e)
    (i : Fin m) (i' : Fin m') (hi : e (.inr (i,true)) = .inr (i',true)) : m = m' := by
  have hp := period_iso e (ringWalk_iso h) (.inr (i,true))
  rw [hi, ringWalk_period G hs cr hl hb, ringWalk_period G' hs' cr' hl' hb'] at hp
  exact hp.symm

theorem ring_iso_counts {R R' : Type} {m m' : ℕ}
    (G : RingData R (Fin m)) (G' : RingData R' (Fin m'))
    (hs : G.s = cycP m) (hs' : G'.s = cycP m')
    (cr : G.Y → Prop) (cr' : G'.Y → Prop)
    (hl : ∀ i b, cr (.inr (i,b))) (hb : ∀ i, ¬ cr (.inl (G.base i)))
    (hl' : ∀ i b, cr' (.inr (i,b))) (hb' : ∀ i, ¬ cr' (.inl (G'.base i)))
    (e : G.Y ≃ G'.Y) (h : Iso G.gFlip G.gNext cr G'.gFlip G'.gNext cr' e)
    (i : Fin m) (i' : Fin m') (hi : e (.inr (i,true)) = .inr (i',true))
    (hi0 : i.val = 0) (hi0' : i'.val = 0) :
    m = m' ∧ (Finset.univ.filter (fun i => G.w i = true)).card =
      (Finset.univ.filter (fun i => G'.w i = true)).card := by
  have hm := ring_iso_length G G' hs hs' cr cr' hl hb hl' hb' e h i i' hi
  subst m'
  have hii : i' = i := Fin.ext (hi0'.trans hi0.symm)
  subst i'
  have hw := (ring_rigid G G' (hs.trans hs'.symm) cr cr' hl hb hl' hb' e h i hi).1
  exact ⟨rfl, by rw [hw]⟩

#print axioms ring_iso_length
end CriticalFK.P73
