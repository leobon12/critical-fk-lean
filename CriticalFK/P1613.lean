import CriticalFK.P1613Iso
import CriticalFK.P1158Plan

/-! P1613: rigidity of the samples with an embedded disk (`P1158.Gap2`): the cut code and the disk are
determined by the outside and the filling. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1613
open I01 S03 S08 P490 P659 P1158 P84

section glue
variable {x y : PalmSample} {D : ED x} {D' : ED y} {ρ : Sd x → Sd y → Prop}

theorem slot_out {n : ℕ+} {p : ℕ} {M : ST1.Decorated n} {F : Disk p} {d : DiskDart F → TutteSide M}
    (hi : Function.Injective d) {b} (hb : Slot F b) : ¬ ∃ b', d b' = d b ∧ ¬ Slot F b' :=
  fun ⟨_, h, h'⟩ => h' (hi h ▸ hb)

/-- If the outsides and the fillings agree, the maps are isomorphic, start to start. -/
theorem iso_of_outside (h : Outside x y D D' ρ) (hF : D.filling = D'.filling) :
    ∃ f : Sd x ≃ Sd y, TIso (ST1.representative x.2.1.1.1) (ST1.representative y.2.1.1.1) f ∧
      f (.inl x.2.2) = .inl y.2.2 ∧ ∀ b, f (D.dart b) = D'.dart (hF ▸ b) := by
  rcases D with ⟨F, d, t, c⟩
  rcases D' with ⟨F', d', t', c'⟩
  dsimp only at hF
  subst hF
  -- on the rim both descriptions agree
  have rim : ∀ {b a'}, ρ (d b) a' → d' b = a' := by
    intro b a' h1
    have hs : Slot F.2 b := by
      by_contra hn
      exact (h.left _).1 ⟨a', h1⟩ ⟨b, rfl, hn⟩
    obtain ⟨i, hi⟩ := hs
    exact (h.one _ _ _ _ (h.slots i b b hi hi) h1).1 rfl
  have rim' : ∀ {b a}, ρ a (d' b) → d b = a := by
    intro b a h1
    have hs : Slot F.2 b := by
      by_contra hn
      exact (h.right _).1 ⟨a, h1⟩ ⟨b, rfl, hn⟩
    obtain ⟨i, hi⟩ := hs
    exact (h.one _ _ _ _ (h.slots i b b hi hi) h1).2 rfl
  let R : Sd x → Sd y → Prop := fun a a' => ρ a a' ∨ ∃ b, d b = a ∧ d' b = a'
  have total : ∀ a, ∃ a', R a a' := by
    intro a
    by_cases ha : a ∈ Inner (⟨F, d, t, c⟩ : ED x)
    · obtain ⟨b, hb, -⟩ := ha
      exact ⟨d' b, .inr ⟨b, hb, rfl⟩⟩
    · obtain ⟨a', h1⟩ := (h.left a).2 ha
      exact ⟨a', .inl h1⟩
  have total' : ∀ a', ∃ a, R a a' := by
    intro a'
    by_cases ha : a' ∈ Inner (⟨F, d', t', c'⟩ : ED y)
    · obtain ⟨b, hb, -⟩ := ha
      exact ⟨d b, .inr ⟨b, rfl, hb⟩⟩
    · obtain ⟨a, h1⟩ := (h.right a').2 ha
      exact ⟨a, .inl h1⟩
  have uniq : ∀ {a a' a''}, R a a' → R a a'' → a' = a'' := by
    rintro a a' a'' (h1 | ⟨b, rfl, rfl⟩) (h2 | ⟨b', h2, rfl⟩)
    · exact (h.one _ _ _ _ h1 h2).1 rfl
    · subst h2; exact (rim h1).symm
    · exact rim h2
    · rw [h.inj h2]
  have uniq' : ∀ {a a₂ a'}, R a a' → R a₂ a' → a = a₂ := by
    rintro a a₂ a' (h1 | ⟨b, rfl, rfl⟩) (h2 | ⟨b', rfl, h2⟩)
    · exact (h.one _ _ _ _ h1 h2).2 rfl
    · subst h2; exact (rim' h1).symm
    · exact rim' h2
    · rw [h.inj' h2]
  choose f hf using total
  have hb : Function.Bijective f :=
    ⟨fun a b hab => uniq' (hf a) (hab ▸ hf b), fun a' => (total' a').imp fun a ha => uniq (hf a) ha⟩
  have hd : ∀ b, f (d b) = d' b := fun b => uniq (hf _) (.inr ⟨b, rfl, rfl⟩)
  refine ⟨Equiv.ofBijective f hb, ⟨fun a => uniq (hf _) ?_, fun a => uniq (hf _) ?_, fun a => ?_⟩,
    uniq (hf _) (.inl h.start), hd⟩
  · change R _ (tutteFlip _ (f a))
    by_cases ha : a ∈ Set.range d
    · obtain ⟨b, rfl⟩ := ha
      rw [hd]
      exact .inr ⟨diskFlip F.2 b, h.located.flip b, h.located'.flip b⟩
    · rcases hf a with h1 | ⟨b, h1, -⟩
      · exact .inl (h.flip _ _ h1 ha)
      · exact (ha ⟨b, h1⟩).elim
  · change R _ (tutteNext _ (f a))
    by_cases ha : a ∈ Inner (⟨F, d, t, c⟩ : ED x)
    · obtain ⟨b, rfl, hn⟩ := ha
      change R (tutteNext _ (d b)) (tutteNext _ (f (d b)))
      rw [hd]
      exact .inr ⟨diskNext F.2 b, h.located.next b hn, h.located'.next b hn⟩
    · obtain ⟨a', h1⟩ := (h.left a).2 ha
      rw [uniq (hf a) (.inl h1)]
      exact .inl (h.next _ _ h1)
  · change (∃ u, a = .inl u) ↔ ∃ u, f a = .inl u
    rcases hf a with h1 | ⟨b, h1, h2⟩
    · exact h.link _ _ h1
    · rw [← h1, hd]
      exact (h.located.cross b).symm.trans (h.located'.cross b)

end glue

/-- The anchor does not matter. -/
theorem of_core {x : PalmSample} {E D : ED x} (h : core E = core D) (hl : Located E)
    (hi : Function.Injective E.dart) {a : Sd x} (ha : a ∉ rg E) :
    Located D ∧ Function.Injective D.dart ∧ a ∉ rg D := by
  rcases E with ⟨F, d, t, c⟩
  rcases D with ⟨F', d', t', c'⟩
  cases h
  exact ⟨⟨⟨hl.flip, hl.cross, hl.vertex, hl.color, hl.rim⟩, hl.next⟩, hi, ha⟩

theorem carry_disk (P : ℝ) (l : S12.Address) (x y : PalmSample) (u : Seeds) (D : ED x)
    (hx : palmWeight P x ≠ 0) (hy : palmWeight P y ≠ 0) (hc : readCode x = readCode y)
    (hd : HoleDisk l (withTape x u) D) (hp : 0 < D.filling.1) :
    ∃ (D' : ED y) (ρ : Sd x → Sd y → Prop), Outside x y D D' ρ ∧ D'.filling = D.filling := by
  have bx := (weight_support hx).1
  have hy' := (weight_support hy).1
  obtain ⟨f, hf, h0⟩ := iso_of_code bx hy' hc
  obtain ⟨g, hg, he⟩ := hd
  obtain ⟨hl, hi, hs⟩ : Located D ∧ Function.Injective D.dart ∧ (.inl x.2.2 : Sd x) ∉ rg D :=
    of_core (x := x) (E := g.disk) he (P1311.caller_located (x := withTape x u) bx hg)
      (finiteCaller_valid (x := withTape x u) hg).1 (start_out (x := withTape x u) bx hg)
  have hcol := iso_color (conn x) hf (a := .inl x.2.2) (by rw [h0, start_color bx, start_color hy'])
  have hin : ∀ a, f a ∈ Inner (carry f D y.2.2) ↔ a ∈ Inner D := fun a =>
    exists_congr fun b => and_congr_left fun _ => f.injective.eq_iff
  refine ⟨carry f D y.2.2, fun a a' => a ∉ Inner D ∧ f a = a', ?_, rfl⟩
  exact {
    bit := bx
    bit' := hy'
    pos := hp
    per := rfl
    blue := rfl
    inj := hi
    inj' := f.injective.comp hi
    located := hl
    located' := carry_located hf hcol hl _
    left := fun a => ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨_, h, rfl⟩⟩
    right := fun a' => by
      constructor
      · rintro ⟨a, h, rfl⟩
        exact fun h' => h ((hin a).1 h')
      · intro h
        obtain ⟨a, rfl⟩ := f.surjective a'
        exact ⟨a, fun h' => h ((hin a).2 h'), rfl⟩
    one := by
      rintro a b _ _ ⟨-, rfl⟩ ⟨-, rfl⟩
      exact f.injective.eq_iff.symm
    next := by
      rintro a _ ⟨h, rfl⟩
      refine ⟨?_, hf.face a⟩
      rintro ⟨b, hb, hn⟩
      -- the dart before b in its triangle
      obtain ⟨c, rfl⟩ : ∃ c, diskNext D.filling.2 c = b := ⟨_, (triangle hn).1⟩
      have hc : ¬ Slot D.filling.2 c := fun hc => hn hc.next
      rw [hl.next c hc] at hb
      exact h ⟨c, (P70.tutteNextPerm _).injective hb, hc⟩
    flip := by
      rintro a _ ⟨-, rfl⟩ h
      refine ⟨?_, hf.flip a⟩
      rintro ⟨b, hb, -⟩
      refine h ⟨diskFlip D.filling.2 b, ?_⟩
      rw [hl.flip, hb, P70.tutteFlip_involutive]
    link := by
      rintro a _ ⟨-, rfl⟩
      exact hf.cross a
    color := by
      rintro a _ ⟨-, rfl⟩
      exact (hcol a).symm
    slots := by
      intro i b b' h1 h2
      obtain rfl : b = b' := Option.some.inj (h1.symm.trans h2)
      exact ⟨slot_out hi ⟨i, h1⟩, rfl⟩
    start := ⟨fun ⟨b, hb, _⟩ => hs ⟨b, hb⟩, h0⟩ }

theorem Gap2_of : CriticalFK.P1158.Gap2 := by
  refine ⟨carry_disk, fun P x y D D' ρ hx hy h hF => ?_, fun x D D' ρ h hF => ?_⟩
  · obtain ⟨f, hf, h0, -⟩ := iso_of_outside h hF
    exact code_of_iso h.bit h.bit' hf h0
  · obtain ⟨f, hf, h0, hd⟩ := iso_of_outside h hF
    have hid : TIso (ST1.representative x.2.1.1.1) (ST1.representative x.2.1.1.1) (Equiv.refl _) :=
      ⟨fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl⟩
    have hfi := Iso.rigid (conn x) (P70.tutteFlipPerm _).injective (P70.tutteNextPerm _).injective hf hid h0
    subst hfi
    have hb := h.blue
    rcases D with ⟨F, d, t, c⟩
    rcases D' with ⟨F', d', t', c'⟩
    dsimp only at hF hb
    subst hF hb
    obtain rfl : d = d' := funext hd
    rfl

end CriticalFK.P1613

#print axioms CriticalFK.P1613.Gap2_of
