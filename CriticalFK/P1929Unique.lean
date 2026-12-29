import CriticalFK.P1487

/-! P1929: a drawn step is determined by the polygon, also as a drawing. Two drawings of one filling with the same darts
differ in the anchor only, and the anchor is read at perimeter zero only. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1929
open I01 S03 ST1 P490 P506 P579 P1487

/-- All darts of a disk are reached from the active one. -/
theorem disk_ind {p : ℕ} {D : Disk p} {S : DiskDart D → Prop} {r : DiskDart D} (h0 : boundaryDart D 0 = some r) (hr : S r)
    (hn : ∀ a, S a → S (diskNext D a)) (hf : ∀ a, S a → S (diskFlip D a)) (a : DiskDart D) : S a := by
  cases D with
  | inl u => exact a.elim0
  | inr T =>
    have h1 : root T.1 = r := Option.some.inj h0
    have h2 : S (root T.1) := by rw [h1]; exact hr
    exact (P182.rawD_isDisk T).conn S h2 hn hf a

/-- Two rooted identifications with a disk are equal. -/
theorem iso_unique {p : ℕ} {D : Disk p} {α : Type} {f g : α → α} {r : α} {e e' : α ≃ DiskDart D}
    (hf : ∀ a, e (f a) = diskFlip D (e a)) (hg : ∀ a, e (g a) = diskNext D (e a))
    (hf' : ∀ a, e' (f a) = diskFlip D (e' a)) (hg' : ∀ a, e' (g a) = diskNext D (e' a))
    (h0 : boundaryDart D 0 = some (e r)) (h1 : e r = e' r) : e = e' := by
  have key : ∀ a, e'.symm a = e.symm a := by
    refine disk_ind h0 (by rw [e.symm_apply_apply, h1, e'.symm_apply_apply]) (fun a ha => ?_) (fun a ha => ?_)
    · have h2 : diskNext D a = e (g (e.symm a)) := by rw [hg, e.apply_symm_apply]
      have h3 : diskNext D a = e' (g (e'.symm a)) := by rw [hg', e'.apply_symm_apply]
      rw [(Equiv.symm_apply_eq e).2 h2, (Equiv.symm_apply_eq e').2 h3, ha]
    · have h2 : diskFlip D a = e (f (e.symm a)) := by rw [hf, e.apply_symm_apply]
      have h3 : diskFlip D a = e' (f (e'.symm a)) := by rw [hf', e'.apply_symm_apply]
      rw [(Equiv.symm_apply_eq e).2 h2, (Equiv.symm_apply_eq e').2 h3, ha]
  exact Equiv.symm_bijective.injective (Equiv.ext fun a => (key a).symm)

theorem join_unique {T : S08.Filling} {α : Type} {f g : α → α} {P P' : α → Prop} {r : α} {e e' : α ≃ DiskDart T.2}
    (h : S48.IsJoin T f g P r e) (h' : S48.IsJoin T f g P' r e') : e = e' := by
  have h0 := h.2.2.2 0 (pos_of_dart (e r))
  have h0' := h'.2.2.2 0 (pos_of_dart (e r))
  exact iso_unique h.1 h.2.1 h'.1 h'.2.1 h0 (Option.some.inj (h0.symm.trans h0'))

variable {n : ℕ+} {M : ST1.Decorated n}

/-- The same drawn polygon, up to the choice of the anchor. -/
def Sim (T T' : EmbeddedDisk M) : Prop :=
  ∃ x, T' = ⟨T.filling, T.dart, x, T.blue⟩ ∧ (T.filling.1 = 0 → T'.point = T.point)

theorem Sim.refl (T : EmbeddedDisk M) : Sim T T := ⟨T.anchor, rfl, fun _ => rfl⟩

theorem Sim.flags {T T' : EmbeddedDisk M} (h : Sim T T') : T'.flags = T.flags := by
  obtain ⟨x, rfl, -⟩ := h; rfl

theorem Sim.tip {T T' : EmbeddedDisk M} (h : Sim T T') : T'.tip = T.tip := by
  obtain ⟨x, rfl, h⟩ := h
  rcases Nat.eq_zero_or_pos T.filling.1 with h0 | h0
  · have hb : boundaryDart T.filling.2 0 = none := by
      cases hb : boundaryDart T.filling.2 0 with
      | none => rfl
      | some a => exact absurd (pos_of_dart a) (by omega)
    simpa [EmbeddedDisk.tip, hb] using h h0
  · obtain ⟨a, ha⟩ := bd_exists T.filling.2 h0 0
    simp [EmbeddedDisk.tip, ha]

theorem Sim.slot {T T' : EmbeddedDisk M} (h : Sim T T') (i : ℕ) : T'.slotTrace i = T.slotTrace i := by
  have ht := h.tip
  obtain ⟨x, rfl, h⟩ := h
  simp only [EmbeddedDisk.slotTrace, ht]

theorem Sim.expo {T T' C C' E E' : EmbeddedDisk M} (h : Sim T T') (hC : C'.flags = C.flags) (hE : Sim E E') :
    expo T' C' E' = expo T C E := by
  unfold P1487.expo
  rw [h.flags, hC, hE.flags, h.slot, hE.slot]

/-- How a similarity is proved. -/
theorem Sim.mk' {T T' : EmbeddedDisk M} (h : T.filling = T'.filling)
    (hd : ∀ a b, HEq a b → T'.dart b = T.dart a) (hb : T'.blue = T.blue)
    (hp : T.filling.1 = 0 → T'.point = T.point) : Sim T T' := by
  rcases T with ⟨F, d, x, b⟩
  rcases T' with ⟨F', d', x', b'⟩
  dsimp only at h hd hb
  subst h; subst hb
  obtain rfl : d' = d := funext fun a => hd a a HEq.rfl
  exact ⟨x', rfl, hp⟩

theorem bridge_sim {T T' D D' E E' : EmbeddedDisk M} (hT : DiskGeometry T) (hT' : DiskGeometry T') (hs : Sim T T')
    (h : EmbeddedBridge T.rootState D E) (h' : EmbeddedBridge T'.rootState D' E') : Sim D D' ∧ Sim E E' := by
  obtain ⟨a1, a2⟩ := bridge_assembly hT h rfl rfl
  obtain ⟨b1, b2⟩ := bridge_assembly hT' h' rfl rfl
  obtain ⟨x, rfl, -⟩ := hs
  obtain ⟨e1, e2⟩ := P1498.bridge_unique a2 b2 ((P1498.sigma_cast a1 T.filling.2).symm.trans (P1498.sigma_cast b1 T.filling.2))
  clear a1 a2 b1 b2
  rcases D with ⟨F, d, y, b⟩
  rcases D' with ⟨F', d', y', b'⟩
  rcases E with ⟨G, g, z, c⟩
  rcases E' with ⟨G', g', z', c'⟩
  change F = F' at e1
  change G = G' at e2
  subst e1; subst e2
  obtain ⟨e, j, k1, k2, k3, k4, k5, k6⟩ := h
  obtain ⟨e', j', k1', k2', k3', k4', k5', k6'⟩ := h'
  have he : e = e' := join_unique (T := T.filling) (P1284.active_join hT.injective j) (P1284.active_join hT'.injective j')
  subst he
  refine ⟨Sim.mk' rfl ?_ (k3'.trans k3.symm) fun h0 => (k5' h0).trans (k5 h0).symm,
    Sim.mk' rfl ?_ (k4'.trans k4.symm) fun h0 => (k6' h0).trans (k6 h0).symm⟩
  · rintro a _ ⟨⟩; exact (k1' a).trans (k1 a).symm
  · rintro a _ ⟨⟩; exact (k2' a).trans (k2 a).symm

theorem face_sim {T T' D D' E E' : EmbeddedDisk M} {s : F14.Side} {runs : List ℕ} (hT : DiskGeometry T)
    (hT' : DiskGeometry T') (hs : Sim T T') (h : EmbeddedFaceModel T D E s runs) (h' : EmbeddedFaceModel T' D' E' s runs) :
    D'.flags = D.flags ∧ Sim E E' := by
  obtain ⟨x, rfl, -⟩ := hs
  rcases D with ⟨F, d, y, b⟩
  rcases D' with ⟨F', d', y', b'⟩
  rcases E with ⟨G, g, z, c⟩
  rcases E' with ⟨G', g', z', c'⟩
  obtain ⟨m1, m2, m3, e, j, k1, k2, k3, k4, k5, -⟩ := h
  obtain ⟨m1', m2', m3', e', j', k1', k2', k3', k4', k5', -⟩ := h'
  have q := P1284.active_join hT.injective j
  have q' := P1284.active_join hT'.injective j'
  obtain ⟨-, e1, e2⟩ := P1498.face_unique (pos_of_dart (e (.inl (.inr false)))) ⟨m1, m2, m3, join_isom q⟩
    ⟨m1', m2', m3', join_isom (T := T.filling) q'⟩
  change F = F' at e1
  change G = G' at e2
  subst e1; subst e2
  have he : e = e' := join_unique (T := T.filling) q q'
  subst he
  refine ⟨?_, Sim.mk' rfl ?_ (k4'.trans k4.symm) fun h0 => (k5' h0).trans (k5 h0).symm⟩
  · obtain rfl : d' = d := funext fun a => (k1' a).trans (k1 a).symm
    rfl
  · rintro a _ ⟨⟩; exact (k2' a).trans (k2 a).symm

theorem reroot_sim {D D' E E' : EmbeddedDisk M} {i : ℕ} (hs : Sim D D') (h : EmbeddedReroot D E i)
    (h' : EmbeddedReroot D' E' i) : Sim E E' := by
  have hs0 := hs
  obtain ⟨x, rfl, hp⟩ := hs
  obtain ⟨A, hA, hr⟩ := reroot_is h
  obtain ⟨A', hA', hr'⟩ := reroot_is h'
  have hf : E.filling = E'.filling := by
    rcases E with ⟨⟨q, E⟩, d, y, b⟩
    rcases E' with ⟨⟨q', E'⟩, d', y', b'⟩
    have h3 := hA.symm.trans hA'
    dsimp only at h3 hr hr' ⊢
    cases h3
    exact congrArg _ (P503.isReroot_unique hr hr')
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨h1', h2', h3', h4'⟩ := h'
  by_cases h0 : D.filling.1 = 0
  · rw [ite_eq_left h0] at h4
    rw [ite_eq_left (show (⟨D.filling, D.dart, x, D.blue⟩ : EmbeddedDisk M).filling.1 = 0 from h0)] at h4'
    subst h4; subst h4'
    exact hs0
  · rw [ite_eq_right h0] at h4
    rw [ite_eq_right (show ¬ (⟨D.filling, D.dart, x, D.blue⟩ : EmbeddedDisk M).filling.1 = 0 from h0)] at h4'
    rcases E with ⟨F, d, y, b⟩
    rcases E' with ⟨F', d', y', b'⟩
    change F = F' at hf
    subst hf
    obtain ⟨r, e, k1, k2, k3, k4, k5, k6⟩ := h4
    obtain ⟨r', e', k1', k2', k3', k4', k5', k6'⟩ := h4'
    obtain rfl : r = r' := Option.some.inj (k1.symm.trans k1')
    obtain ⟨u, hu, hur⟩ := Option.map_eq_some_iff.1 k2
    obtain ⟨u', hu', hur'⟩ := Option.map_eq_some_iff.1 k2'
    obtain rfl : u = u' := Option.some.inj (hu.symm.trans hu')
    have he : e.symm = e'.symm := by
      refine iso_unique (D := F.2) (f := diskFlip D.filling.2) (g := diskNext D.filling.2) (r := r) ?_ ?_ ?_ ?_ ?_ ?_
      · intro a; rw [e.symm_apply_eq, k3, e.apply_symm_apply]
      · intro a; rw [e.symm_apply_eq, k4, e.apply_symm_apply]
      · intro a; rw [e'.symm_apply_eq, k3', e'.apply_symm_apply]
      · intro a; rw [e'.symm_apply_eq, k4', e'.apply_symm_apply]
      · rw [← hur, e.symm_apply_apply]; exact hu
      · rw [← hur, e.symm_apply_apply, hur, ← hur', e'.symm_apply_apply]
    obtain rfl : e = e' := Equiv.symm_bijective.injective he
    refine Sim.mk' rfl ?_ (h3'.trans h3.symm) fun hz => absurd (h1.symm.trans hz) h0
    rintro a _ ⟨⟩; exact (k6' a).trans (k6 a).symm

/-- One drawn step is determined. -/
theorem step_sim {T T' C C' E E' : EmbeddedDisk M} {g : F14.Step} (hT : DiskGeometry T) (hT' : DiskGeometry T')
    (hs : Sim T T') (h : EmbeddedStep T g C E) (h' : EmbeddedStep T' g C' E') : C'.flags = C.flags ∧ Sim E E' := by
  rcases g with ⟨_ | _, j⟩ | ⟨s, runs⟩
  · obtain ⟨h1, h2⟩ := bridge_sim hT hT' hs h.2 h'.2
    exact ⟨h1.flags, h2⟩
  · obtain ⟨-, D, h1, h2⟩ := h
    obtain ⟨-, D', h1', h2'⟩ := h'
    obtain ⟨h3, h4⟩ := bridge_sim hT hT' hs h2 h2'
    have hp : D'.filling.1 = D.filling.1 := by obtain ⟨x, rfl, -⟩ := h3; rfl
    rw [h1'.1, hp] at h1'
    rw [h1.1] at h1
    exact ⟨h4.flags, reroot_sim h3 h1 h1'⟩
  · obtain ⟨D, h1, h2⟩ := h
    obtain ⟨D', h1', h2'⟩ := h'
    obtain ⟨h3, h4⟩ := face_sim hT hT' hs h2 h2'
    have hp : D'.filling.1 = D.filling.1 := by obtain ⟨x, rfl, -⟩ := h4; rfl
    rw [h1'.1, hp] at h1'
    rw [h1.1] at h1
    exact ⟨h3, reroot_sim h4 h1 h1'⟩

end CriticalFK.P1929
