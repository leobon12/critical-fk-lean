import CriticalFK.P1612Twin
import CriticalFK.P656EventPlaced

/-! P1612: the replacement goes through one bridge, one exposed ring and one rerooting. -/
noncomputable section
open Set
open scoped Classical ENNReal
namespace CriticalFK.P1612
open I01 S03 S08 S48 P490

/-- Related darts of two bridge joins. -/
abbrev BR {A A' B B' : Filling} (ρ : DiskDart A.2 → DiskDart A'.2 → Prop) (σ : DiskDart B.2 → DiskDart B'.2 → Prop) :
    BridgeDart A.2 B.2 → BridgeDart A'.2 B'.2 → Prop := Sum.LiftRel (Sum.LiftRel ρ σ) Eq

abbrev FR {A A' B B' : Filling} (ρ : DiskDart A.2 → DiskDart A'.2 → Prop) (σ : DiskDart B.2 → DiskDart B'.2 → Prop)
    (m : ℕ) : FaceDart A.2 B.2 m → FaceDart A'.2 B'.2 m → Prop := Sum.LiftRel (BR ρ σ) Eq

section
variable {A A' B B' : Filling} {ρ : DiskDart A.2 → DiskDart A'.2 → Prop} {σ : DiskDart B.2 → DiskDart B'.2 → Prop}

theorem lift_one {X Y X' Y' : Type} {r : X → X' → Prop} {s : Y → Y' → Prop}
    (h : ∀ a b a' b', r a a' → r b b' → (a = b ↔ a' = b')) (h' : ∀ a b a' b', s a a' → s b b' → (a = b ↔ a' = b')) :
    ∀ a b a' b', Sum.LiftRel r s a a' → Sum.LiftRel r s b b' → (a = b ↔ a' = b') := by
  rintro _ _ _ _ (h1 | h1) (h2 | h2)
  · simpa using h _ _ _ _ h1 h2
  · simp
  · simp
  · simpa using h' _ _ _ _ h1 h2

theorem eq_one {X : Type} : ∀ a b a' b' : X, a = a' → b = b' → (a = b ↔ a' = b') := by
  rintro _ _ _ _ rfl rfl; rfl

theorem bridge_next (hA : Good A A' ρ) (hB : Good B B' σ) : ∀ a a', BR ρ σ a a' →
    BR ρ σ (bridgeNext A.2 B.2 a) (bridgeNext A'.2 B'.2 a') := by
  rintro _ _ ((h | h) | rfl)
  · rename_i a a'
    have h1 := hA.bd_iff h (A.1 - 1)
    rw [next_left, next_left, show A'.1 - 1 = A.1 - 1 by rw [hA.per]]
    by_cases hc : boundaryDart A.2 (A.1 - 1) = some a
    · rw [ite_eq_left hc, ite_eq_left (h1.1 hc)]; exact .inr rfl
    · rw [ite_eq_right hc, ite_eq_right fun hx => hc (h1.2 hx)]; exact .inl (.inl (hA.next _ _ h))
  · rename_i a a'
    have h1 := hB.bd_iff h (B.1 - 1)
    rw [next_right, next_right, show B'.1 - 1 = B.1 - 1 by rw [hB.per]]
    by_cases hc : boundaryDart B.2 (B.1 - 1) = some a
    · rw [ite_eq_left hc, ite_eq_left (h1.1 hc)]; exact .inr rfl
    · rw [ite_eq_right hc, ite_eq_right fun hx => hc (h1.2 hx)]; exact .inl (.inr (hB.next _ _ h))
  · rename_i b
    cases b
    · rcases hA.bd 0 with ⟨h1, h2⟩ | ⟨a, a', h1, h2, h3⟩
      · simp only [bridgeNext, h1, h2]; exact .inr rfl
      · simp only [bridgeNext, h1, h2]; exact .inl (.inl h3)
    · rcases hB.bd 0 with ⟨h1, h2⟩ | ⟨a, a', h1, h2, h3⟩
      · simp only [bridgeNext, h1, h2]; exact .inr rfl
      · simp only [bridgeNext, h1, h2]; exact .inl (.inr h3)

theorem face_base (hA : Good A A' ρ) (hB : Good B B' σ) (w : List Bool) (i : Fin w.length) :
    (faceBase A.2 B.2 w i = none ∧ faceBase A'.2 B'.2 w i = none) ∨
      ∃ a a', faceBase A.2 B.2 w i = some (.inl a) ∧ faceBase A'.2 B'.2 w i = some (.inl a') ∧ BR ρ σ a a' := by
  cases hw : w[i] with
  | true =>
    rw [ring_base_true hw, ring_base_true hw]
    split_ifs
    · exact .inr ⟨_, _, rfl, rfl, .inr rfl⟩
    · rcases hB.bd (ct w true i.val - 1) with ⟨h1, h2⟩ | ⟨a, a', h1, h2, h3⟩
      · exact .inl ⟨by rw [h1]; rfl, by rw [h2]; rfl⟩
      · exact .inr ⟨_, _, by rw [h1]; rfl, by rw [h2]; rfl, .inl (.inr h3)⟩
  | false =>
    rw [ring_base_false hw, ring_base_false hw, show (A'.1 - ct w false i.val) % A'.1 =
      (A.1 - ct w false i.val) % A.1 by rw [hA.per]]
    rcases hA.bd ((A.1 - ct w false i.val) % A.1) with ⟨h1, h2⟩ | ⟨a, a', h1, h2, h3⟩
    · exact .inl ⟨by rw [h1]; rfl, by rw [h2]; rfl⟩
    · exact .inr ⟨_, _, by rw [h1]; rfl, by rw [h2]; rfl, .inl (.inl h3)⟩

theorem br_one (hA : Good A A' ρ) (hB : Good B B' σ) : ∀ a b a' b', BR ρ σ a a' → BR ρ σ b b' → (a = b ↔ a' = b') :=
  lift_one (lift_one hA.one hB.one) eq_one

theorem face_next (hA : Good A A' ρ) (hB : Good B B' σ) (w : List Bool) : ∀ a a', FR ρ σ w.length a a' →
    FR ρ σ w.length (faceNext A.2 B.2 w a) (faceNext A'.2 B'.2 w a') := by
  rintro _ _ (h | rfl)
  · rename_i a a'
    have hb : ∀ i, faceBase A.2 B.2 w i = some (.inl a) ↔ faceBase A'.2 B'.2 w i = some (.inl a') := by
      intro i
      rcases face_base hA hB w i with ⟨h1, h2⟩ | ⟨b, b', h1, h2, h3⟩
      · simp [h1, h2]
      · rw [h1, h2, Option.some_inj, Option.some_inj, Sum.inl.injEq, Sum.inl.injEq]
        exact br_one hA hB _ _ _ _ h3 h
    by_cases hx : ∃ i, faceBase A.2 B.2 w i = some (.inl a)
    · have hx' : ∃ i, faceBase A'.2 B'.2 w i = some (.inl a') := hx.imp fun i => (hb i).1
      have he : hx.choose = hx'.choose := by simp only [hb]
      simp only [faceNext]
      rw [dite_eq_left hx, dite_eq_left hx']
      have key : ∀ i i' : Fin w.length, i = i' → FR ρ σ w.length (.inr (i,w[i])) (.inr (i',w[i'])) := by
        rintro i _ rfl; exact .inr rfl
      exact key _ _ he
    · have hx' : ¬ ∃ i, faceBase A'.2 B'.2 w i = some (.inl a') := fun ⟨i, hi⟩ => hx ⟨i, (hb i).2 hi⟩
      rw [next_nobase hx, next_nobase hx']
      rcases h with (h | h) | rfl
      · exact .inl (.inl (.inl (hA.next _ _ h)))
      · rename_i a a'
        have h1 := hB.bd_iff h (B.1 - 1)
        dsimp only
        rw [show B'.1 - 1 = B.1 - 1 by rw [hB.per]]
        by_cases hc : boundaryDart B.2 (B.1 - 1) = some a
        · rw [ite_eq_left hc, ite_eq_left (h1.1 hc)]; exact .inl (.inr rfl)
        · rw [ite_eq_right hc, ite_eq_right fun hx => hc (h1.2 hx)]; exact .inl (.inl (.inr (hB.next _ _ h)))
      · rename_i b
        cases b
        · dsimp only
          by_cases hc : (w.filter id).length - 1 < B.1
          · rw [ite_eq_left hc, ite_eq_left (show _ < B'.1 by rw [hB.per]; exact hc)]
            rcases hB.bd ((w.filter id).length - 1) with ⟨h1, h2⟩ | ⟨a, a', h1, h2, h3⟩
            · rw [h1, h2]; exact .inl (.inr rfl)
            · rw [h1, h2]; exact .inl (.inl (.inr h3))
          · rw [ite_eq_right hc, ite_eq_right (show ¬ _ < B'.1 by rw [hB.per]; exact hc)]
            exact .inl (.inr rfl)
        · exact .inl (.inr rfl)
  · rename_i y
    obtain ⟨i, b⟩ := y
    rw [next_ring, next_ring]
    by_cases hc : b = w[i]
    · rw [ite_eq_left hc, ite_eq_left hc]; exact .inr rfl
    · rw [ite_eq_right hc, ite_eq_right hc]
      rcases face_base hA hB w i with ⟨h1, h2⟩ | ⟨b, b', h1, h2, h3⟩
      · rw [h1, h2]; exact .inr rfl
      · rw [h1, h2]; exact .inl h3
end

section
variable {D F C C' : Filling} {ι : DiskDart D.2 → DiskDart C.2} {ι' : DiskDart F.2 → DiskDart C'.2}
  {ρ : DiskDart C.2 → DiskDart C'.2 → Prop}

theorem tw_bridge_left (h : DT D F C C' ι ι' ρ) (E : Filling) :
    Tw D F (bridgeFlip C.2 E.2) (bridgeNext C.2 E.2) (bridgeCrossed C.2 E.2)
      (bridgeFlip C'.2 E.2) (bridgeNext C'.2 E.2) (bridgeCrossed C'.2 E.2)
      (fun b => .inl (.inl (ι b))) (fun b => .inl (.inl (ι' b))) (BR ρ (Eq : DiskDart E.2 → _ → Prop)) := by
  refine h.tw.lift (gl := bridgeFlip C.2 E.2) (gl' := bridgeFlip C'.2 E.2) (j := fun c => .inl (.inl c)) (j' := fun c => .inl (.inl c))
    (Sum.inl_injective.comp Sum.inl_injective) (Sum.inl_injective.comp Sum.inl_injective) (fun _ => rfl)
    (fun _ => rfl) ?_ ?_ ?_ ?_ (br_one h.good (Good.eq E)) (bridge_next h.good (Good.eq E)) ?_ ?_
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
    · exact .inr rfl
  · rintro _ _ ((x | rfl) | rfl)
    · exact h.tw.cross _ _ x
    · rfl
    · rfl

theorem tw_bridge_right (h : DT D F C C' ι ι' ρ) (E : Filling) :
    Tw D F (bridgeFlip E.2 C.2) (bridgeNext E.2 C.2) (bridgeCrossed E.2 C.2)
      (bridgeFlip E.2 C'.2) (bridgeNext E.2 C'.2) (bridgeCrossed E.2 C'.2)
      (fun b => .inl (.inr (ι b))) (fun b => .inl (.inr (ι' b))) (BR (Eq : DiskDart E.2 → _ → Prop) ρ) := by
  refine h.tw.lift (gl := bridgeFlip E.2 C.2) (gl' := bridgeFlip E.2 C'.2) (j := fun c => .inl (.inr c)) (j' := fun c => .inl (.inr c))
    (Sum.inl_injective.comp Sum.inr_injective) (Sum.inl_injective.comp Sum.inr_injective) (fun _ => rfl)
    (fun _ => rfl) ?_ ?_ ?_ ?_ (br_one (Good.eq E) h.good) (bridge_next (Good.eq E) h.good) ?_ ?_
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
    · exact .inr rfl
  · rintro _ _ ((rfl | x) | rfl)
    · rfl
    · exact h.tw.cross _ _ x
    · rfl

theorem tw_face_inner (h : DT D F C C' ι ι' ρ) (E : Filling) (w : List Bool) :
    Tw D F (faceFlip C.2 E.2) (faceNext C.2 E.2 w) (faceCrossed C.2 E.2)
      (faceFlip C'.2 E.2) (faceNext C'.2 E.2 w) (faceCrossed C'.2 E.2)
      (fun b => .inl (.inl (.inl (ι b)))) (fun b => .inl (.inl (.inl (ι' b))))
      (FR ρ (Eq : DiskDart E.2 → _ → Prop) w.length) := by
  have t := tw_bridge_left h E
  have hi : ∀ {X : Filling}, Function.Injective fun c : DiskDart X.2 => (.inl (.inl (.inl c)) : FaceDart X.2 E.2 w.length) :=
    by intro X a b h; exact Sum.inl_injective (Sum.inl_injective (Sum.inl_injective h))
  refine h.tw.lift (gl := faceFlip C.2 E.2) (gl' := faceFlip C'.2 E.2) (j := fun c => .inl (.inl (.inl c))) (j' := fun c => .inl (.inl (.inl c))) hi hi (fun _ => rfl)
    (fun _ => rfl) ?_ ?_ ?_ ?_ (lift_one t.one eq_one) (face_next h.good (Good.eq E) w) ?_ ?_
  · rintro c (((c' | c') | b) | y) <;> simp
  · rintro (((c' | c') | b) | y) c <;> simp
  · rintro (((c | c) | b) | y) hn
    · exact absurd ⟨c, rfl⟩ hn
    · exact ⟨_, .inl (.inl (.inr rfl))⟩
    · exact ⟨_, .inl (.inr rfl)⟩
    · exact ⟨_, .inr rfl⟩
  · rintro (((c | c) | b) | y) hn
    · exact absurd ⟨c, rfl⟩ hn
    · exact ⟨_, .inl (.inl (.inr rfl))⟩
    · exact ⟨_, .inl (.inr rfl)⟩
    · exact ⟨_, .inr rfl⟩
  · rintro _ _ (((x | rfl) | rfl) | rfl) hn
    · exact absurd ⟨_, rfl⟩ hn
    · exact .inl (.inl (.inr rfl))
    · exact .inl (.inr rfl)
    · rename_i y; obtain ⟨i, _ | _⟩ := y <;> exact .inr rfl
  · rintro _ _ (x | rfl)
    · exact t.cross _ _ x
    · rfl

theorem tw_face_outer (h : DT D F C C' ι ι' ρ) (E : Filling) (w : List Bool) :
    Tw D F (faceFlip E.2 C.2) (faceNext E.2 C.2 w) (faceCrossed E.2 C.2)
      (faceFlip E.2 C'.2) (faceNext E.2 C'.2 w) (faceCrossed E.2 C'.2)
      (fun b => .inl (.inl (.inr (ι b)))) (fun b => .inl (.inl (.inr (ι' b))))
      (FR (Eq : DiskDart E.2 → _ → Prop) ρ w.length) := by
  have t := tw_bridge_right h E
  have hi : ∀ {X : Filling}, Function.Injective fun c : DiskDart X.2 => (.inl (.inl (.inr c)) : FaceDart E.2 X.2 w.length) :=
    by intro X a b h; exact Sum.inr_injective (Sum.inl_injective (Sum.inl_injective h))
  refine h.tw.lift (gl := faceFlip E.2 C.2) (gl' := faceFlip E.2 C'.2) (j := fun c => .inl (.inl (.inr c))) (j' := fun c => .inl (.inl (.inr c))) hi hi (fun _ => rfl)
    (fun _ => rfl) ?_ ?_ ?_ ?_ (lift_one t.one eq_one) (face_next (Good.eq E) h.good w) ?_ ?_
  · rintro c (((c' | c') | b) | y) <;> simp
  · rintro (((c' | c') | b) | y) c <;> simp
  · rintro (((c | c) | b) | y) hn
    · exact ⟨_, .inl (.inl (.inl rfl))⟩
    · exact absurd ⟨c, rfl⟩ hn
    · exact ⟨_, .inl (.inr rfl)⟩
    · exact ⟨_, .inr rfl⟩
  · rintro (((c | c) | b) | y) hn
    · exact ⟨_, .inl (.inl (.inl rfl))⟩
    · exact absurd ⟨c, rfl⟩ hn
    · exact ⟨_, .inl (.inr rfl)⟩
    · exact ⟨_, .inr rfl⟩
  · rintro _ _ (((rfl | x) | rfl) | rfl) hn
    · exact .inl (.inl (.inl rfl))
    · exact absurd ⟨_, rfl⟩ hn
    · exact .inl (.inr rfl)
    · rename_i y; obtain ⟨i, _ | _⟩ := y <;> exact .inr rfl
  · rintro _ _ (x | rfl)
    · exact t.cross _ _ x
    · rfl
end

end CriticalFK.P1612
