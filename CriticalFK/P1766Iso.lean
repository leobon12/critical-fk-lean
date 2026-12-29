import CriticalFK.P1158Lift
import CriticalFK.P480Reroot

/-! P1766: two embedded disks whose boundary darts correspond, and whose darts have partners under a relation which respects
flips and triangles, have the same filling at related darts. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1766
open S03 S48 I01 P490 P1158

/-- A bijection of darts which respects the structure and the slots is the identity of one filling. -/
theorem filling_iso {F G : S08.Filling} (hp : F.1 = G.1) (f : DiskDart F.2 ≃ DiskDart G.2)
    (h1 : ∀ a, f (diskFlip F.2 a) = diskFlip G.2 (f a)) (h2 : ∀ a, f (diskNext F.2 a) = diskNext G.2 (f a))
    (h3 : ∀ a, diskCrossed F.2 a ↔ diskCrossed G.2 (f a))
    (h4 : ∀ i a, boundaryDart F.2 i = some a → boundaryDart G.2 i = some (f a)) :
    ∃ h : F = G, ∀ a, f a = P659.castDart h a := by
  have hr : P480.Rer 0 F G := by
    refine ⟨f, hp, h1, h2, h3, fun m hm => ?_⟩
    obtain ⟨a, ha⟩ := bd_exists F.2 (by omega) m
    rw [ha, Nat.add_zero, Nat.mod_eq_of_lt (hp ▸ hm), h4 m a ha]; rfl
  have hi : P480.Rer 0 G G := by
    refine ⟨Equiv.refl _, rfl, fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl, fun m hm => ?_⟩
    rw [Nat.add_zero, Nat.mod_eq_of_lt hm]; simp
  obtain rfl := hr.left_unique hi
  refine ⟨rfl, connected F.2 (fun a ha => ?_) (fun a ha => ?_) fun a ha => ?_⟩
  · exact Option.some.inj ((h4 0 a ha).symm.trans ha)
  · rw [h2, ha]; rfl
  · rw [h1, ha]; rfl

/-- **Transport of a whole disk.** -/
theorem disk_rel {n m : ℕ+} {M : ST1.Decorated n} {N : ST1.Decorated m} {R : TutteSide M → TutteSide N → Prop}
    {C : EmbeddedDisk M} {E : EmbeddedDisk N} (hC : P659.Located C) (hE : P659.Located E) (iC : Function.Injective C.dart)
    (iE : Function.Injective E.dart) (hp : E.filling.1 = C.filling.1)
    (one : ∀ a b a' b', R a a' → R b b' → (a = b ↔ a' = b')) (next : ∀ a a', R a a' → R (tutteNext _ a) (tutteNext _ a'))
    (flip : ∀ a a', a ∈ range C.dart → R a a' → R (tutteFlip _ a) (tutteFlip _ a'))
    (link : ∀ a a', R a a' → ((∃ t, a = .inl t) ↔ ∃ t, a' = .inl t))
    (slots : ∀ i b b', boundaryDart C.filling.2 i = some b → boundaryDart E.filling.2 i = some b' → R (C.dart b) (E.dart b')) :
    P659.DiskRel R C E := by
  have sl : ∀ {a b}, R (C.dart a) (E.dart b) → ∀ i, boundaryDart C.filling.2 i = some a ↔ boundaryDart E.filling.2 i = some b := by
    intro a b h i
    have hc := pos_of_dart a
    constructor
    · intro ha
      obtain ⟨b', hb⟩ := bd_exists E.filling.2 (by omega) i
      rw [hb, iE ((one _ _ _ _ (slots i a b' ha hb) h).1 rfl)]
    · intro hb
      obtain ⟨a', ha⟩ := bd_exists C.filling.2 hc i
      rw [ha, iC ((one _ _ _ _ (slots i a' b ha hb) h).2 rfl)]
  have st : ∀ {a b}, R (C.dart a) (E.dart b) → R (C.dart (diskNext _ a)) (E.dart (diskNext _ b)) := by
    intro a b h
    by_cases hs : Slot C.filling.2 a
    · obtain ⟨i, hi⟩ := hs
      exact slots (i+1) _ _ (bd_next _ hi) (bd_next _ ((sl h i).1 hi))
    · have hs' : ¬ Slot E.filling.2 b := fun ⟨i, hi⟩ => hs ⟨i, (sl h i).2 hi⟩
      rw [hC.next a hs, hE.next b hs']
      exact next _ _ h
  have fl : ∀ {a b}, R (C.dart a) (E.dart b) → R (C.dart (diskFlip _ a)) (E.dart (diskFlip _ b)) := by
    intro a b h
    rw [hC.flip, hE.flip]
    exact flip _ _ ⟨a, rfl⟩ h
  have key : ∀ a, ∃ b, R (C.dart a) (E.dart b) := by
    refine connected C.filling.2 (fun a ha => ?_) (fun a ⟨b, h⟩ => ⟨_, st h⟩) fun a ⟨b, h⟩ => ⟨_, fl h⟩
    obtain ⟨b, hb⟩ := bd_exists E.filling.2 (by have := pos_of_dart a; omega) 0
    exact ⟨b, slots 0 a b ha hb⟩
  have onto : ∀ b, ∃ a, R (C.dart a) (E.dart b) := by
    refine connected E.filling.2 (fun b hb => ?_) (fun a ⟨b, h⟩ => ⟨_, st h⟩) fun a ⟨b, h⟩ => ⟨_, fl h⟩
    obtain ⟨a, ha⟩ := bd_exists C.filling.2 (by have := pos_of_dart b; omega) 0
    exact ⟨a, slots 0 a b ha hb⟩
  choose f hf using key
  have hb : Function.Bijective f := by
    refine ⟨fun a b hab => iC ((one _ _ _ _ (hf a) (hf b)).2 (by rw [hab])), fun b => ?_⟩
    obtain ⟨a, ha⟩ := onto b
    exact ⟨a, iE ((one _ _ _ _ (hf a) ha).1 rfl)⟩
  have un : ∀ {a b}, R (C.dart a) (E.dart b) → f a = b := fun {a b} h => iE ((one _ _ _ _ (hf a) h).1 rfl)
  obtain ⟨h, hh⟩ := filling_iso hp.symm (Equiv.ofBijective f hb) (fun a => un (fl (hf a))) (fun a => un (st (hf a)))
    (fun a => by
      change _ ↔ diskCrossed _ (f a)
      rw [hC.cross, hE.cross]; exact link _ _ (hf a))
    (fun i a ha => (sl (hf a) i).1 ha)
  exact ⟨h, fun a => by rw [← hh a]; exact hf a⟩

/-- Two disks of one map with the same slots are equal. -/
theorem core_eq {x : PalmSample} {C E : ED x} (hC : P659.Located C) (hE : P659.Located E) (iC : Function.Injective C.dart)
    (iE : Function.Injective E.dart) (hp : E.filling.1 = C.filling.1) (hb : E.blue = C.blue)
    (slots : ∀ i b b', boundaryDart C.filling.2 i = some b → boundaryDart E.filling.2 i = some b' → C.dart b = E.dart b') :
    core C = core E := by
  obtain ⟨h, hh⟩ := disk_rel (R := Eq) hC hE iC iE hp (fun a b a' b' h h' => by rw [h, h']) (fun a a' h => by rw [h])
    (fun a a' _ h => by rw [h]) (fun a a' h => by rw [h]) slots
  obtain ⟨F, f, t, c⟩ := C
  obtain ⟨G, g, u, d⟩ := E
  dsimp only at h hb hh
  subst h hb
  obtain rfl : f = g := funext hh
  rfl

variable {x x' : PalmSample} {D : ED x} {D' : ED x'} {ρ : Sd x → Sd x' → Prop}

/-- A disk apart from D and its copy. -/
theorem lift_apart (h : Outside x x' D D' ρ) {C : ED x} {E : ED x'} (hd : Disjoint (rg C) (rg D)) (hr : P659.DiskRel ρ C E)
    (hb : E.blue = C.blue) (hp : E.filling.1 = C.filling.1)
    (slots : ∀ i b b', boundaryDart C.filling.2 i = some b → boundaryDart E.filling.2 i = some b' → ρ (C.dart b) (E.dart b')) :
    DiskLift D D' ρ C E := by
  obtain ⟨he, hh⟩ := hr
  have onto : ∀ b, ∃ a, ρ (C.dart a) (E.dart b) := by
    obtain ⟨F, f, t, c⟩ := C
    obtain ⟨G, g, u, d⟩ := E
    dsimp only at he
    subst he
    exact fun b => ⟨b, hh b⟩
  refine ⟨hp, hb, slots, fun a a' h1 => ⟨?_, ?_⟩, .inl ⟨hd, disjoint_left.2 ?_, he, hh⟩⟩
  · rintro ⟨b, rfl⟩
    exact ⟨_, (h.one _ _ _ _ (hh b) h1).1 rfl⟩
  · rintro ⟨b, rfl⟩
    obtain ⟨c, hc⟩ := onto b
    exact ⟨c, (h.one _ _ _ _ hc h1).2 rfl⟩
  · rintro _ ⟨b, rfl⟩ h2
    obtain ⟨c, hc⟩ := onto b
    exact disjoint_left.1 hd ⟨c, rfl⟩ ((h.mem hc).2 h2)

end CriticalFK.P1766
