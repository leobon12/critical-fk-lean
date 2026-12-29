import CriticalFK.P1158Plan
import CriticalFK.P489Embed

/-! P1616: a located disk is determined by the places of its boundary darts, also between two maps which are
related on the darts of the disk; volumes of corresponding disks which contain the replaced disk. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1616
open I01 P594 S03 P1158

section
variable {n m : ℕ+} {M : ST1.Decorated n} {N : ST1.Decorated m}

/-- The relation respects the moves at the darts of E. -/
structure Moves (R : TutteSide M → TutteSide N → Prop) (E : EmbeddedDisk M) : Prop where
  one : ∀ a b a' b', R a a' → R b b' → (a = b ↔ a' = b')
  flip : ∀ a a', R a a' → a ∈ range E.dart → R (tutteFlip M a) (tutteFlip N a')
  next : ∀ a a', R a a' → R (tutteNext M a) (tutteNext N a')
  link : ∀ a a', R a a' → ((∃ t, a = .inl t) ↔ ∃ t, a' = .inl t)

theorem disk_unique {R : TutteSide M → TutteSide N → Prop} {E : EmbeddedDisk M} {E' : EmbeddedDisk N}
    (hR : Moves R E) (hE : P659.Located E) (hE' : P659.Located E') (i : Function.Injective E.dart)
    (i' : Function.Injective E'.dart) (hp : E'.filling.1 = E.filling.1)
    (hs : ∀ k b b', boundaryDart E.filling.2 k = some b → boundaryDart E'.filling.2 k = some b' →
      R (E.dart b) (E'.dart b')) : P659.DiskRel R E E' := by
  rcases E with ⟨⟨p,F⟩,d,t,b⟩
  rcases E' with ⟨⟨p',F'⟩,d',t',b'⟩
  obtain rfl : p' = p := hp
  have hf := hE.flip; have hf' := hE'.flip
  have hc := hE.cross; have hc' := hE'.cross
  have hn := hE.next; have hn' := hE'.next
  dsimp only at i i' hs hf hf' hc hc' hn hn'
  have hsl : ∀ a a', R (d a) (d' a') → (P490.Slot F a ↔ P490.Slot F' a') := by
    intro a a' h
    refine ⟨fun ⟨k, hk⟩ => ?_, fun ⟨k, hk⟩ => ?_⟩
    · obtain ⟨u, hu⟩ := P490.bd_exists F' (P490.pos_of_dart a') k
      exact ⟨k, hu.trans (congrArg some (i' ((hR.one _ _ _ _ (hs k a u hk hu) h).1 rfl)))⟩
    · obtain ⟨u, hu⟩ := P490.bd_exists F (P490.pos_of_dart a) k
      exact ⟨k, hu.trans (congrArg some (i ((hR.one _ _ _ _ (hs k u a' hu hk) h).2 rfl)))⟩
  have sl : ∀ a, P490.Slot F a → ∃ a', R (d a) (d' a') := by
    rintro a ⟨k, hk⟩
    obtain ⟨u, hu⟩ := P490.bd_exists F' (P490.pos_of_dart a) k
    exact ⟨u, hs k a u hk hu⟩
  have sl' : ∀ a', P490.Slot F' a' → ∃ a, R (d a) (d' a') := by
    rintro a' ⟨k, hk⟩
    obtain ⟨u, hu⟩ := P490.bd_exists F (P490.pos_of_dart a') k
    exact ⟨u, hs k u a' hu hk⟩
  have fwd : ∀ a, ∃ a', R (d a) (d' a') := by
    refine P490.connected F (S := fun a => ∃ a', R (d a) (d' a')) (fun a ha => sl a ⟨0, ha⟩) ?_ ?_
    · rintro a ⟨a', ha⟩
      by_cases h1 : P490.Slot F a
      · exact sl _ h1.next
      · refine ⟨diskNext F' a', ?_⟩
        rw [hn a h1, hn' a' fun h => h1 ((hsl a a' ha).2 h)]
        exact hR.next _ _ ha
    · rintro a ⟨a', ha⟩
      exact ⟨diskFlip F' a', by rw [hf, hf']; exact hR.flip _ _ ha ⟨a, rfl⟩⟩
  have bwd : ∀ a', ∃ a, R (d a) (d' a') := by
    refine P490.connected F' (S := fun a' => ∃ a, R (d a) (d' a')) (fun a ha => sl' a ⟨0, ha⟩) ?_ ?_
    · rintro a' ⟨a, ha⟩
      by_cases h1 : P490.Slot F a
      · exact sl' _ ((hsl a a' ha).1 h1).next
      · refine ⟨diskNext F a, ?_⟩
        rw [hn a h1, hn' a' fun h => h1 ((hsl a a' ha).2 h)]
        exact hR.next _ _ ha
    · rintro a' ⟨a, ha⟩
      exact ⟨diskFlip F a, by rw [hf, hf']; exact hR.flip _ _ ha ⟨a, rfl⟩⟩
  choose f hfR using fwd
  have key : ∀ a a', R (d a) (d' a') → f a = a' := fun a a' h => i' ((hR.one _ _ _ _ (hfR a) h).1 rfl)
  have bij : Function.Bijective f := by
    refine ⟨fun a b hab => ?_, fun a' => ?_⟩
    · have h1 := hfR a
      rw [hab] at h1
      exact i ((hR.one _ _ _ _ h1 (hfR b)).2 rfl)
    · obtain ⟨a, ha⟩ := bwd a'
      exact ⟨a, key a a' ha⟩
  have cf : ∀ a, f (diskFlip F a) = diskFlip F' (f a) := fun a =>
    key _ _ (by rw [hf, hf']; exact hR.flip _ _ (hfR a) ⟨a, rfl⟩)
  have cs : ∀ k u u', boundaryDart F k = some u → boundaryDart F' k = some u' → f u = u' := fun k u u' h h' =>
    key _ _ (hs k u u' h h')
  have cn : ∀ a, f (diskNext F a) = diskNext F' (f a) := by
    intro a
    by_cases h1 : P490.Slot F a
    · obtain ⟨k, hk⟩ := h1
      obtain ⟨u, hu⟩ := P490.bd_exists F' (P490.pos_of_dart a) k
      rw [cs k a u hk hu]
      exact cs (k+1) _ _ (P490.bd_next F hk) (P490.bd_next F' hu)
    · refine key _ _ ?_
      rw [hn a h1, hn' _ fun h => h1 ((hsl a _ (hfR a)).2 h)]
      exact hR.next _ _ (hfR a)
  have cc : ∀ a, diskCrossed F a ↔ diskCrossed F' (f a) := fun a => by
    rw [hc, hc']; exact hR.link _ _ (hfR a)
  have c0 : ∀ hp : 0 < p', f (P489.slot F hp 0) = P489.slot F' hp 0 := fun hp =>
    cs 0 _ _ (P489.slot_spec F hp 0) (P489.slot_spec F' hp 0)
  obtain rfl : F = F' := P489.rigid (Equiv.ofBijective f bij) cf cn cc c0
  refine ⟨rfl, fun a => ?_⟩
  have := hfR a
  rwa [P489.auto_id F f cf cn c0 a] at this

/-- Two embedded disks with the same darts. -/
theorem core_of_rel {x : PalmSample} {D E : ED x} (h : P659.DiskRel Eq D E) (hb : D.blue = E.blue) :
    core D = core E := by
  rcases D with ⟨F,d,t,b⟩
  rcases E with ⟨F',d',t',b'⟩
  obtain ⟨h, hd⟩ := h
  dsimp only at h hb
  subst h hb
  have : d = d' := funext hd
  subst this
  rfl
end

variable {x x' : PalmSample} {D : ED x} {D' : ED x'} {ρ : Sd x → Sd x' → Prop}

theorem moves (h : Outside x x' D D' ρ) {E : ED x} (hd : Disjoint (rg E) (rg D)) : Moves ρ E where
  one := h.one
  flip a a' h1 h2 := h.flip a a' h1 (disjoint_left.1 hd h2)
  next := h.next
  link := h.link

/-- What corresponds to D is D'. -/
theorem core_lift (h : Outside x x' D D' ρ) {E : ED x} {E' : ED x'} (hl : DiskLift D D' ρ E E')
    (hE : P659.Located E') (i : Function.Injective E'.dart) (hc : core E = core D) : core E' = core D' := by
  have hf : E.filling = D.filling := congrArg (fun q : Core x => q.1.1) hc
  have hb : E.blue = D.blue := congrArg (fun q : Core x => q.2) hc
  refine (core_of_rel (disk_unique (R := Eq) ⟨?_, ?_, ?_, ?_⟩ h.located' hE h.inj' i ?_ ?_) ?_).symm
  · rintro a b _ _ rfl rfl; rfl
  · rintro a _ rfl _; rfl
  · rintro a _ rfl; rfl
  · rintro a _ rfl; rfl
  · rw [hl.per, hf, h.per]
  · intro k u u' hu hu'
    rcases D with ⟨F,d,t,b⟩
    rcases E with ⟨G,g,s,b2⟩
    obtain ⟨q, hq⟩ := P490.bd_exists F.2 h.pos k
    unfold core at hc
    dsimp only at hc
    cases hc
    exact (h.one _ _ _ _ (h.slots k q u hq hu) (hl.slots k q u' hq hu')).1 rfl
  · rw [h.blue, hl.blue, hb]

theorem volume_lift (h : Outside x x' D D' ρ) {E : ED x} {E' : ED x'} (hE : P659.Located E)
    (hE' : P659.Located E') (i : Function.Injective E.dart) (i' : Function.Injective E'.dart)
    (hm : ∀ a a', ρ a a' → (a ∈ rg E ↔ a' ∈ rg E')) (hs : rg D ⊆ rg E) (hs' : rg D' ⊆ rg E') :
    diskVolume E'.filling.2 + diskVolume D.filling.2 = diskVolume E.filling.2 + diskVolume D'.filling.2 := by
  have one : ∀ {y y' : PalmSample} {F : ED y} {F' : ED y'} {σ : Sd y → Sd y' → Prop} {G : ED y} {G' : ED y'},
      Outside y y' F F' σ → (∀ a a', σ a a' → (a ∈ rg G ↔ a' ∈ rg G')) →
      Nat.card {t : ST1.Flag (ST4.size y.1) // Sum.inl t ∈ rg G ∧ Sum.inl t ∉ rg F} ≤
        Nat.card {t : ST1.Flag (ST4.size y'.1) // Sum.inl t ∈ rg G' ∧ Sum.inl t ∉ rg F'} := by
    intro y y' F F' σ G G' h hm
    have key : ∀ t : {t : ST1.Flag (ST4.size y.1) // Sum.inl t ∈ rg G ∧ Sum.inl t ∉ rg F},
        ∃ t' : {t : ST1.Flag (ST4.size y'.1) // Sum.inl t ∈ rg G' ∧ Sum.inl t ∉ rg F'},
          σ (.inl t.1) (.inl t'.1) := by
      rintro ⟨t, hg, ht⟩
      obtain ⟨a', ha⟩ := (h.left (.inl t)).2 fun ⟨b, hb, _⟩ => ht ⟨b, hb⟩
      obtain ⟨t', rfl⟩ := (h.link _ _ ha).1 ⟨t, rfl⟩
      exact ⟨⟨t', (hm _ _ ha).1 hg, fun hm => ht ((h.mem ha).2 hm)⟩, ha⟩
    choose f hf using key
    refine Nat.card_le_card_of_injective f fun a b hab => ?_
    have h1 := hf a
    rw [hab] at h1
    exact Subtype.ext (Sum.inl_injective ((h.one _ _ _ _ h1 (hf b)).2 rfl))
  have total : ∀ {y : PalmSample} {F G : ED y}, P659.Located F → P659.Located G → Function.Injective F.dart →
      Function.Injective G.dart → rg F ⊆ rg G →
      Nat.card {t : ST1.Flag (ST4.size y.1) // Sum.inl t ∈ rg G ∧ Sum.inl t ∉ rg F} + 2 * diskVolume F.filling.2 =
        2 * diskVolume G.filling.2 := by
    intro y F G hF hG iF iG hs
    rw [← crosses_card (D := F) hF.cross iF, ← crosses_card (D := G) hG.cross iG, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_subtype,
      Fintype.card_subtype, ← Finset.card_union_of_disjoint]
    · congr 1
      ext t
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      have := @hs (.inl t)
      tauto
    · refine Finset.disjoint_left.2 fun t h1 h2 => ?_
      exact (Finset.mem_filter.1 h1).2.2 (Finset.mem_filter.1 h2).2
  have h1 := le_antisymm (one h hm) (one h.symm fun a a' h1 => (hm a' a h1).symm)
  have h2 := total h.located hE h.inj i hs
  have h3 := total h.located' hE' h.inj' i' hs'
  omega

end CriticalFK.P1616
