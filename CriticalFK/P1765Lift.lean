import CriticalFK.P1765Dec
import CriticalFK.P1734Defs

/-! P1765: from corresponding pieces to `DiskLift`. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1765
open S03 I01 S08 S48 P490 P656 P1158 P659

variable {x x' : PalmSample} {D : ED x} {D' : ED x'} {ρ : Sd x → Sd x' → Prop}

/-- Two disks with corresponding darts are equal as fillings, with corresponding embeddings. -/
theorem disk_rel {n m : ℕ+} {M : ST1.Decorated n} {N : ST1.Decorated m} {R : TutteSide M → TutteSide N → Prop} {E : EmbeddedDisk M}
    {E' : EmbeddedDisk N} (per : E'.filling.1 = E.filling.1)
    (slots : ∀ i b b', boundaryDart E.filling.2 i = some b → boundaryDart E'.filling.2 i = some b' → R (E.dart b) (E'.dart b'))
    (tot : ∀ a, ∃ a', R (E.dart a) (E'.dart a')) (tot' : ∀ a', ∃ a, R (E.dart a) (E'.dart a'))
    (one : ∀ a b a' b', R (E.dart a) (E'.dart a') → R (E.dart b) (E'.dart b') → (a = b ↔ a' = b'))
    (flip : ∀ a a', R (E.dart a) (E'.dart a') → R (E.dart (diskFlip _ a)) (E'.dart (diskFlip _ a')))
    (next : ∀ a a', R (E.dart a) (E'.dart a') → R (E.dart (diskNext _ a)) (E'.dart (diskNext _ a')))
    (cross : ∀ a a', R (E.dart a) (E'.dart a') → (diskCrossed E.filling.2 a ↔ diskCrossed E'.filling.2 a')) : DiskRel R E E' := by
  choose g hg using tot
  choose g' hg' using tot'
  let G : DiskDart E.filling.2 ≃ DiskDart E'.filling.2 :=
    ⟨g, g', fun a => (one _ _ _ _ (hg' (g a)) (hg a)).2 rfl, fun a => (one _ _ _ _ (hg (g' a)) (hg' a)).1 rfl⟩
  have h1 : IsReroot E.filling E'.filling 0 G := by
    refine ⟨per.symm, fun a => ?_, fun a => ?_, fun a => cross _ _ (hg a), fun i hi => ?_⟩
    · exact (one _ _ _ _ (hg _) (flip _ _ (hg a))).1 rfl
    · exact (one _ _ _ _ (hg _) (next _ _ (hg a))).1 rfl
    · obtain ⟨b, hb⟩ := bd_exists E.filling.2 (by omega) i
      obtain ⟨b', hb'⟩ := bd_exists E'.filling.2 (by omega) i
      rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega), hb, hb', Option.map_some]
      exact congrArg some ((one _ _ _ _ (hg b) (slots i b b' hb hb')).1 rfl)
  have h2 : IsReroot E.filling E.filling 0 (Equiv.refl _) :=
    ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl, fun i hi => by
      rw [Nat.add_zero, Nat.mod_eq_of_lt hi]; simp⟩
  obtain ⟨F, f, t, b⟩ := E
  obtain ⟨F', f', t', b'⟩ := E'
  obtain rfl : F = F' := P480.Rer.right_unique ⟨_, h2⟩ ⟨_, h1⟩
  refine ⟨rfl, fun a => ?_⟩
  have h3 : G = Equiv.refl _ := P489.reroot_unique h1 h2
  have h4 : g a = a := congrArg (fun e : _ ≃ _ => e a) h3
  have h5 := hg a
  rw [h4] at h5
  exact h5

/-- Number of darts. -/
theorem darts_card (F : Filling) : Fintype.card (DiskDart F.2) = 3 * diskVolume F.2 + F.1 := by
  rw [P73.disk_volume_perimeter]
  obtain ⟨p, u | T⟩ := F
  · rfl
  · simp [DiskDart, ST1.Dart, P73.diskEdges, Nat.mul_comm]

theorem rg_card {E : ED x} (h : Function.Injective E.dart) : (rg E).ncard = 3 * diskVolume E.filling.2 + E.filling.1 := by
  rw [← darts_card, ← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
  exact (Nat.card_congr (Equiv.ofInjective _ h)).symm

theorem inner_card {E : ED x} (h : Function.Injective E.dart) : (Inner E).ncard = 3 * diskVolume E.filling.2 := by
  have h1 : (Inner E).ncard + E.filling.1 = (rg E).ncard := by
    rcases Nat.eq_zero_or_pos E.filling.1 with hp | hp
    · have : Inner E = rg E := by
        ext a; constructor
        · rintro ⟨b, rfl, -⟩; exact ⟨b, rfl⟩
        · rintro ⟨b, rfl⟩; have := pos_of_dart b; omega
      rw [this, hp]; rfl
    have h2 : (Set.range fun i : Fin E.filling.1 => E.dart (slotDart E hp i)).ncard = E.filling.1 := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofInjective _ ?_), Nat.card_eq_fintype_card, Fintype.card_fin]
      intro i j hij
      have h3 := h hij
      exact Fin.ext (bd_inj _ i.2 j.2 ((slotDart_spec E hp i).trans ((congrArg some h3).trans (slotDart_spec E hp j).symm)))
    rw [← h2, ← Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _)]
    · congr 1; ext a; constructor
      · rintro (⟨b, rfl, -⟩ | ⟨i, rfl⟩) <;> exact ⟨_, rfl⟩
      · rintro ⟨b, rfl⟩
        by_cases hb : Slot E.filling.2 b
        · obtain ⟨m, hm, hb⟩ := hb.lt
          exact .inr ⟨⟨m, hm⟩, congrArg E.dart (Option.some.inj ((slotDart_spec E hp m).symm.trans hb))⟩
        · exact .inl ⟨b, rfl, hb⟩
    · rw [Set.disjoint_left]
      rintro _ ⟨b, rfl, hb⟩ ⟨i, hi⟩
      exact hb ⟨i, h hi ▸ slotDart_spec E hp i⟩
  have := rg_card h
  omega

/-- The volumes, if the disks contain D and D'. -/
theorem lift_volume (h : Outside x x' D D' ρ) {E : ED x} {E' : ED x'} (hE : Function.Injective E.dart) (hE' : Function.Injective E'.dart)
    (per : E'.filling.1 = E.filling.1) (mem : ∀ a a', ρ a a' → (a ∈ rg E ↔ a' ∈ rg E')) (hD : rg D ⊆ rg E) (hD' : rg D' ⊆ rg E') :
    diskVolume E'.filling.2 + diskVolume D.filling.2 = diskVolume E.filling.2 + diskVolume D'.filling.2 := by
  have i1 : ∀ {y : PalmSample} (E : ED y), Inner E ⊆ rg E := by rintro y E _ ⟨b, rfl, -⟩; exact ⟨b, rfl⟩
  have h1 : (rg E \ Inner D).ncard = (rg E' \ Inner D').ncard := by
    choose f hf using fun a : {a // a ∉ Inner D} => (h.left a.1).2 a.2
    refine Set.ncard_congr (fun a ha => f ⟨a, ha.2⟩) (fun a ha => ?_) (fun a b ha hb hab => ?_) (fun a' ha' => ?_)
    · exact ⟨(mem _ _ (hf ⟨a, ha.2⟩)).1 ha.1, (h.right _).1 ⟨_, hf ⟨a, ha.2⟩⟩⟩
    · exact (h.one _ _ _ _ (hf ⟨a, ha.2⟩) (hf ⟨b, hb.2⟩)).2 hab
    · obtain ⟨a, ha⟩ := (h.right a').2 ha'.2
      have h2 : a ∉ Inner D := (h.left a).1 ⟨_, ha⟩
      exact ⟨a, ⟨(mem _ _ ha).2 ha'.1, h2⟩, (h.one _ _ _ _ (hf ⟨a, h2⟩) ha).1 rfl⟩
  have h2 := Set.ncard_sdiff_add_ncard_of_subset ((i1 D).trans hD) (Set.toFinite _)
  have h3 := Set.ncard_sdiff_add_ncard_of_subset ((i1 D').trans hD') (Set.toFinite _)
  rw [inner_card h.inj, rg_card hE] at h2
  rw [inner_card h.inj', rg_card hE'] at h3
  omega

/-- What is used of the disk of a state in the comparison. -/
structure Pre (D : ED x) (D' : ED x') (ρ : Sd x → Sd x' → Prop) (T : ED x) (T' : ED x') : Prop where
  loc : Located T
  loc' : Located T'
  inj : Function.Injective T.dart
  inj' : Function.Injective T'.dart
  pos : 0 < T.filling.1
  per : T'.filling.1 = T.filling.1
  slots : ∀ i b b', boundaryDart T.filling.2 i = some b → boundaryDart T'.filling.2 i = some b' → ρ (T.dart b) (T'.dart b')
  mem : ∀ a a', ρ a a' → (a ∈ rg T ↔ a' ∈ rg T')
  emp : Disjoint (rg T) (rg D) → Disjoint (rg T') (rg D')

abbrev sig (ρ : Sd x → Sd x' → Prop) (T : ED x) (T' : ED x') : DiskDart T.filling.2 → DiskDart T'.filling.2 → Prop :=
  fun a a' => ρ (T.dart a) (T'.dart a')
abbrev ex (D T : ED x) : DiskDart T.filling.2 → Prop := fun a => T.dart a ∈ rg D

theorem Pre.bis (h : Outside x x' D D' ρ) {T : ED x} {T' : ED x'} (p : Pre D D' ρ T T') :
    Bis T.filling T'.filling (sig ρ T T') (ex D T) (ex D' T') := by
  have pos' : 0 < T'.filling.1 := by rw [p.per]; exact p.pos
  have one : ∀ a b a' b', sig ρ T T' a a' → sig ρ T T' b b' → (a = b ↔ a' = b') := fun a b a' b' h1 h2 => by
    rw [← p.inj.eq_iff, ← p.inj'.eq_iff]; exact h.one _ _ _ _ h1 h2
  have rel : ∀ a', T'.dart a' ∉ Inner D' → ∃ a, sig ρ T T' a a' := fun a' h1 => by
    obtain ⟨y, hy⟩ := (h.right _).2 h1
    obtain ⟨a, rfl⟩ := (p.mem _ _ hy).2 ⟨a', rfl⟩
    exact ⟨a, hy⟩
  refine ⟨p.pos, p.per, one, fun a a' h1 => ?_, fun a a' h1 h2 => ?_, fun a a' h1 => ?_, p.slots, fun a a' h1 => h.mem h1, fun a' => ?_,
    ?_, ?_, fun h1 a' h2 => ?_⟩
  · by_cases ha : Slot T.filling.2 a
    · obtain ⟨i, hi⟩ := ha
      obtain ⟨b, hb⟩ := bd_exists T'.filling.2 pos' i
      obtain rfl := (one _ _ _ _ (p.slots i a b hi hb) h1).1 rfl
      exact p.slots _ _ _ (bd_next _ hi) (bd_next _ hb)
    · have ha' : ¬ Slot T'.filling.2 a' := by
        rintro ⟨i, hi⟩
        obtain ⟨b, hb⟩ := bd_exists T.filling.2 p.pos i
        obtain rfl := (one _ _ _ _ (p.slots i b a' hb hi) h1).2 rfl
        exact ha ⟨i, hb⟩
      change ρ _ _
      rw [p.loc.next a ha, p.loc'.next a' ha']
      exact h.next _ _ h1
  · change ρ _ _
    rw [p.loc.flip, p.loc'.flip]
    exact h.flip _ _ h1 h2
  · rw [p.loc.cross, p.loc'.cross]; exact h.link _ _ h1
  · by_cases h1 : T'.dart a' ∈ Inner D'
    · obtain ⟨b, hb, -⟩ := h1; exact .inr ⟨b, hb⟩
    · exact .inl (rel a' h1)
  · rintro a' ⟨b, hb⟩
    exact ⟨diskFlip _ b, by rw [h.located'.flip, hb, p.loc'.flip]⟩
  · intro a' h1 h2
    have h3 : T'.dart a' ∈ Inner D' := by by_contra h3; exact h2 (rel a' h3)
    obtain ⟨b, hb, hb'⟩ := h3
    have h4 : ¬ Slot T'.filling.2 a' := by
      rintro ⟨i, hi⟩
      obtain ⟨c, hc⟩ := bd_exists T.filling.2 p.pos i
      exact h2 ⟨c, p.slots i c a' hc hi⟩
    exact ⟨diskNext _ b, by rw [h.located'.next b hb', hb, p.loc'.next a' h4]⟩
  · have h3 := p.emp (Set.disjoint_left.2 (by rintro _ ⟨a, rfl⟩ h3; exact h1 a h3))
    exact Set.disjoint_left.1 h3 ⟨a', rfl⟩ h2

/-- **Corresponding pieces are a `DiskLift`.** -/
theorem half_lift (h : Outside x x' D D' ρ) {T : ED x} {T' : ED x'} (p : Pre D D' ρ T T') (hD : Disjoint (rg T) (rg D) ∨ (rg D ⊆ rg T ∧ rg D' ⊆ rg T'))
    {C : ED x} {C' : ED x'} {f f'} (H : Half (sig ρ T T') (ex D T) (ex D' T') ⟨C.filling, f⟩ ⟨C'.filling, f'⟩)
    (hf : ∀ b, T.dart (f b) = C.dart b) (hf' : ∀ b, T'.dart (f' b) = C'.dart b) (lC : Located C) (lC' : Located C') (hb : C'.blue = C.blue) :
    DiskLift D D' ρ C C' := by
  have iC : Function.Injective C.dart := fun a b hab => H.sub.inj (p.inj (by rw [hf, hf, hab]))
  have iC' : Function.Injective C'.dart := fun a b hab => H.sub'.inj (p.inj' (by rw [hf', hf', hab]))
  have slots : ∀ i b b', boundaryDart C.filling.2 i = some b → boundaryDart C'.filling.2 i = some b' → ρ (C.dart b) (C'.dart b') :=
    fun i b b' h1 h2 => by rw [← hf, ← hf']; exact H.slots i b b' h1 h2
  have mem : ∀ a a', ρ a a' → (a ∈ rg C ↔ a' ∈ rg C') := by
    intro a a' h1
    constructor
    · rintro ⟨b, rfl⟩
      rw [← hf] at h1
      obtain ⟨c, rfl⟩ := (p.mem _ _ h1).1 ⟨_, rfl⟩
      obtain ⟨d, hd⟩ := (H.mem _ _ h1).1 ⟨b, rfl⟩
      exact ⟨d, by rw [← hf']; exact congrArg T'.dart hd⟩
    · rintro ⟨b, rfl⟩
      rw [← hf'] at h1
      obtain ⟨c, rfl⟩ := (p.mem _ _ h1).2 ⟨_, rfl⟩
      obtain ⟨d, hd⟩ := (H.mem _ _ h1).2 ⟨b, rfl⟩
      exact ⟨d, by rw [← hf]; exact congrArg T.dart hd⟩
  refine ⟨H.per, hb, slots, mem, ?_⟩
  rcases H.sep with ⟨h1, h2⟩ | ⟨⟨s, hs⟩, h1, h2⟩
  · have d1 : Disjoint (rg C) (rg D) := Set.disjoint_left.2 (by
      rintro _ ⟨b, rfl⟩ h3; rw [← hf] at h3; exact h1 _ h3 ⟨b, rfl⟩)
    have d2 : Disjoint (rg C') (rg D') := Set.disjoint_left.2 (by
      rintro _ ⟨b, rfl⟩ h3; rw [← hf'] at h3; exact h2 _ h3 ⟨b, rfl⟩)
    have i1 : ∀ {y : PalmSample} (E : ED y), Inner E ⊆ rg E := by rintro y E _ ⟨b, rfl, -⟩; exact ⟨b, rfl⟩
    have one : ∀ a b a' b', ρ (C.dart a) (C'.dart a') → ρ (C.dart b) (C'.dart b') → (a = b ↔ a' = b') := fun a b a' b' h3 h4 => by
      rw [← iC.eq_iff, ← iC'.eq_iff]; exact h.one _ _ _ _ h3 h4
    refine .inl ⟨d1, d2, disk_rel H.per slots (fun a => ?_) (fun a' => ?_) one (fun a a' h3 => ?_) (fun a a' h3 => ?_) (fun a a' h3 => ?_)⟩
    · obtain ⟨y, hy⟩ := (h.left (C.dart a)).2 fun h3 => Set.disjoint_left.1 d1 ⟨a, rfl⟩ (i1 _ h3)
      obtain ⟨b, rfl⟩ := (mem _ _ hy).1 ⟨a, rfl⟩
      exact ⟨b, hy⟩
    · obtain ⟨y, hy⟩ := (h.right (C'.dart a')).2 fun h3 => Set.disjoint_left.1 d2 ⟨a', rfl⟩ (i1 _ h3)
      obtain ⟨b, rfl⟩ := (mem _ _ hy).2 ⟨a', rfl⟩
      exact ⟨b, hy⟩
    · rw [lC.flip, lC'.flip]
      exact h.flip _ _ h3 fun h4 => Set.disjoint_left.1 d1 ⟨a, rfl⟩ h4
    · have hp := pos_of_dart a
      have hp' := pos_of_dart a'
      by_cases ha : Slot C.filling.2 a
      · obtain ⟨i, hi⟩ := ha
        obtain ⟨b, hb⟩ := bd_exists C'.filling.2 hp' i
        obtain rfl := (one _ _ _ _ (slots i a b hi hb) h3).1 rfl
        exact slots _ _ _ (bd_next _ hi) (bd_next _ hb)
      · have ha' : ¬ Slot C'.filling.2 a' := by
          rintro ⟨i, hi⟩
          obtain ⟨b, hb⟩ := bd_exists C.filling.2 hp i
          obtain rfl := (one _ _ _ _ (slots i b a' hb hi) h3).2 rfl
          exact ha ⟨i, hb⟩
        rw [lC.next a ha, lC'.next a' ha']
        exact h.next _ _ h3
    · rw [lC.cross, lC'.cross]; exact h.link _ _ h3
  · obtain ⟨q1, q2⟩ := hD.resolve_left fun h3 => Set.disjoint_left.1 h3 ⟨s, rfl⟩ hs
    have c1 : rg D ⊆ rg C := by
      intro y hy
      obtain ⟨a, rfl⟩ := q1 hy
      obtain ⟨b, hb⟩ := h1 a hy
      exact ⟨b, by rw [← hf]; exact congrArg T.dart hb⟩
    have c2 : rg D' ⊆ rg C' := by
      intro y hy
      obtain ⟨a, rfl⟩ := q2 hy
      obtain ⟨b, hb⟩ := h2 a hy
      exact ⟨b, by rw [← hf']; exact congrArg T'.dart hb⟩
    exact .inr ⟨c1, c2, lift_volume h iC iC' H.per mem c1 c2⟩

end CriticalFK.P1765
