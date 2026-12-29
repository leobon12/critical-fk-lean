import CriticalFK.P1612Chain
import CriticalFK.S48DefsSphere

/-! P1612: the replacement goes through the central ring. -/
noncomputable section
open Set
open scoped Classical ENNReal
namespace CriticalFK.P1612
open I01 S03 S08 S48 P490

section
variable {k l : ℕ} {A A' : Disk k} {B B' : Disk l} {ρ : DiskDart A → DiskDart A' → Prop}
  {σ : DiskDart B → DiskDart B' → Prop}

/-- Related darts of two rings. -/
abbrev RR (ρ : DiskDart A → DiskDart A' → Prop) (σ : DiskDart B → DiskDart B' → Prop) :
    RingDart A B → RingDart A' B' → Prop := Sum.LiftRel (Sum.LiftRel ρ σ) Eq

theorem ring_base (hA : Good ⟨k,A⟩ ⟨k,A'⟩ ρ) (hB : Good ⟨l,B⟩ ⟨l,B'⟩ σ) (w : RingWord k l) (i : Fin (k+l)) :
    (ringBase w A B i = none ∧ ringBase w A' B' i = none) ∨
      ∃ a a', ringBase w A B i = some (.inl a) ∧ ringBase w A' B' i = some (.inl a') ∧ Sum.LiftRel ρ σ a a' := by
  unfold ringBase
  split_ifs
  · rcases hA.bd (wordRank w i true) with ⟨h1, h2⟩ | ⟨a, a', h1, h2, h3⟩ <;> dsimp only at h1 h2
    · exact .inl ⟨by rw [h1]; rfl, by rw [h2]; rfl⟩
    · exact .inr ⟨_, _, by rw [h1]; rfl, by rw [h2]; rfl, .inl h3⟩
  · rcases hB.bd ((l - wordRank w i false) % l) with ⟨h1, h2⟩ | ⟨a, a', h1, h2, h3⟩ <;> dsimp only at h1 h2
    · exact .inl ⟨by rw [h1]; rfl, by rw [h2]; rfl⟩
    · exact .inr ⟨_, _, by rw [h1]; rfl, by rw [h2]; rfl, .inr h3⟩

theorem ring_next (hA : Good ⟨k,A⟩ ⟨k,A'⟩ ρ) (hB : Good ⟨l,B⟩ ⟨l,B'⟩ σ) (w : RingWord k l) :
    ∀ a a', RR ρ σ a a' → RR ρ σ (ringNext w A B a) (ringNext w A' B' a') := by
  rintro _ _ (h | rfl)
  · rename_i a a'
    have hb : ∀ i, ringBase w A B i = some (.inl a) ↔ ringBase w A' B' i = some (.inl a') := by
      intro i
      rcases ring_base hA hB w i with ⟨h1, h2⟩ | ⟨b, b', h1, h2, h3⟩
      · simp [h1, h2]
      · rw [h1, h2, Option.some_inj, Option.some_inj, Sum.inl.injEq, Sum.inl.injEq]
        exact lift_one hA.one hB.one _ _ _ _ h3 h
    by_cases hx : ∃ i, ringBase w A B i = some (.inl a)
    · have hx' : ∃ i, ringBase w A' B' i = some (.inl a') := hx.imp fun i => (hb i).1
      have he : hx.choose = hx'.choose := by simp only [hb]
      simp only [ringNext]
      rw [dite_eq_left hx, dite_eq_left hx', he]
      exact .inr rfl
    · have hx' : ¬ ∃ i, ringBase w A' B' i = some (.inl a') := fun ⟨i, hi⟩ => hx ⟨i, (hb i).2 hi⟩
      simp only [ringNext]
      rw [dite_eq_right hx, dite_eq_right hx']
      rcases h with h | h
      · exact .inl (.inl (hA.next _ _ h))
      · exact .inl (.inr (hB.next _ _ h))
  · rename_i y
    obtain ⟨i, b⟩ := y
    simp only [ringNext]
    by_cases hc : b = w.val i
    · rw [ite_eq_left hc, ite_eq_left hc]; exact .inr rfl
    · rw [ite_eq_right hc, ite_eq_right hc]
      rcases ring_base hA hB w i with ⟨h1, h2⟩ | ⟨b, b', h1, h2, h3⟩
      · rw [h1, h2]; exact .inr rfl
      · rw [h1, h2]; exact .inl h3
end

section
variable {D F : Filling} {k l : ℕ}

theorem tw_ring_left {A A' : Disk k} {ι ι' ρ} (h : DT D F ⟨k,A⟩ ⟨k,A'⟩ ι ι' ρ) (B : Disk l) (w : RingWord k l) :
    Tw D F (ringFlip A B) (ringNext w A B) (ringCrossed A B) (ringFlip A' B) (ringNext w A' B) (ringCrossed A' B)
      (fun b => .inl (.inl (ι b))) (fun b => .inl (.inl (ι' b))) (RR ρ (Eq : DiskDart B → _ → Prop)) := by
  refine h.tw.lift (gl := ringFlip A B) (gl' := ringFlip A' B) (j := fun c => .inl (.inl c))
    (j' := fun c => .inl (.inl c))
    (Sum.inl_injective.comp Sum.inl_injective) (Sum.inl_injective.comp Sum.inl_injective) (fun _ => rfl)
    (fun _ => rfl) ?_ ?_ ?_ ?_ (lift_one (lift_one h.good.one eq_one) eq_one)
    (ring_next h.good (Good.eq ⟨l,B⟩) w) ?_ ?_
  · rintro c ((c' | c') | b) <;> simp
  · rintro ((c' | c') | b) c <;> simp
  · rintro ((c | c) | b) hn
    · exact absurd ⟨c, rfl⟩ hn
    · exact ⟨_, .inl (.inr rfl)⟩
    · exact ⟨_, .inr rfl⟩
  · rintro ((c | c) | b) hn
    · exact absurd ⟨c, rfl⟩ hn
    · exact ⟨_, .inl (.inr rfl)⟩
    · exact ⟨_, .inr rfl⟩
  · rintro _ _ ((x | rfl) | rfl) hn
    · exact absurd ⟨_, rfl⟩ hn
    · exact .inl (.inr rfl)
    · rename_i y; obtain ⟨i, _ | _⟩ := y <;> exact .inr rfl
  · rintro _ _ ((x | rfl) | rfl)
    · exact h.tw.cross _ _ x
    · rfl
    · rfl

theorem tw_ring_right {B B' : Disk l} {ι ι' ρ} (h : DT D F ⟨l,B⟩ ⟨l,B'⟩ ι ι' ρ) (A : Disk k) (w : RingWord k l) :
    Tw D F (ringFlip A B) (ringNext w A B) (ringCrossed A B) (ringFlip A B') (ringNext w A B') (ringCrossed A B')
      (fun b => .inl (.inr (ι b))) (fun b => .inl (.inr (ι' b))) (RR (Eq : DiskDart A → _ → Prop) ρ) := by
  refine h.tw.lift (gl := ringFlip A B) (gl' := ringFlip A B') (j := fun c => .inl (.inr c))
    (j' := fun c => .inl (.inr c))
    (Sum.inl_injective.comp Sum.inr_injective) (Sum.inl_injective.comp Sum.inr_injective) (fun _ => rfl)
    (fun _ => rfl) ?_ ?_ ?_ ?_ (lift_one (lift_one eq_one h.good.one) eq_one)
    (ring_next (Good.eq ⟨k,A⟩) h.good w) ?_ ?_
  · rintro c ((c' | c') | b) <;> simp
  · rintro ((c' | c') | b) c <;> simp
  · rintro ((c | c) | b) hn
    · exact ⟨_, .inl (.inl rfl)⟩
    · exact absurd ⟨c, rfl⟩ hn
    · exact ⟨_, .inr rfl⟩
  · rintro ((c | c) | b) hn
    · exact ⟨_, .inl (.inl rfl)⟩
    · exact absurd ⟨c, rfl⟩ hn
    · exact ⟨_, .inr rfl⟩
  · rintro _ _ ((rfl | x) | rfl) hn
    · exact .inl (.inl rfl)
    · exact absurd ⟨_, rfl⟩ hn
    · rename_i y; obtain ⟨i, _ | _⟩ := y <;> exact .inr rfl
  · rintro _ _ ((rfl | x) | rfl)
    · rfl
    · exact h.tw.cross _ _ x
    · rfl
end

end CriticalFK.P1612
