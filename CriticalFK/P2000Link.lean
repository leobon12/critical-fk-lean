import CriticalFK.P2000Trace
import CriticalFK.P1948Defs

/-! P2000: two maps. `Link`: a map φ of the points of one disk, which carries the related darts and flags. It carries the cells of related
disks, the points of detached points, and what related steps expose. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2000
open I01 S03 S08 S48 P490 P656 P659

section link
variable {m n : ℕ+} {M : ST1.Decorated m} {N : ST1.Decorated n}

/-- φ carries the points of D along the relation R of the darts. -/
structure Link (R : TutteSide M → TutteSide N → Prop) (D : EmbeddedDisk M) (φ : ST1.FlagSphere M.1.val → ST1.FlagSphere N.1.val) : Prop where
  inj : InjOn φ D.cell
  uniq : ∀ {s t t'}, R s t → R s t' → t = t'
  uniq' : ∀ {s s' t}, R s t → R s' t → s = s'
  cross : ∀ {s t}, R s t → ((∃ u, s = .inl u) ↔ ∃ u, t = .inl u)
  side : ∀ {s t}, R s t → φ '' tutteSideTrace M s = tutteSideTrace N t
  org : ∀ {s t}, R s t → φ (sideOrigin M s) = sideOrigin N t
  flag : ∀ {t t'}, R (.inl t) (.inl t') → φ '' range (ST1.flagInclusion M.1.val t) = range (ST1.flagInclusion N.1.val t')

variable {R : TutteSide M → TutteSide N → Prop} {D : EmbeddedDisk M} {φ : ST1.FlagSphere M.1.val → ST1.FlagSphere N.1.val}
  {C : EmbeddedDisk M} {C' : EmbeddedDisk N}

theorem rel_range (h : DiskRel R C C') : (∀ s ∈ range C.dart, ∃ t ∈ range C'.dart, R s t) ∧ ∀ t ∈ range C'.dart, ∃ s ∈ range C.dart, R s t := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨a, rfl⟩; exact ⟨_, ⟨_, rfl⟩, h.choose_spec a⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨_, ⟨_, rfl⟩, h.symm.choose_spec a⟩

theorem Link.mem_iff (L : Link R D φ) (h : DiskRel R C C') {s t} (hst : R s t) : s ∈ range C.dart ↔ t ∈ range C'.dart := by
  constructor
  · intro hs; obtain ⟨t', h1, h2⟩ := (rel_range h).1 s hs; rwa [L.uniq hst h2]
  · intro ht; obtain ⟨s', h1, h2⟩ := (rel_range h).2 t ht; rwa [L.uniq' hst h2]

/-- Flags along the darts. -/
theorem Link.flag_iff (L : Link R D φ) (h : DiskRel R C C') :
    (∀ t, .inl t ∈ range C.dart → ∃ t', .inl t' ∈ range C'.dart ∧ R (.inl t) (.inl t')) ∧
    ∀ t', .inl t' ∈ range C'.dart → ∃ t, .inl t ∈ range C.dart ∧ R (.inl t) (.inl t') := by
  constructor
  · intro t ht
    obtain ⟨s, h1, h2⟩ := (rel_range h).1 _ ht
    obtain ⟨u, rfl⟩ := (L.cross h2).1 ⟨t, rfl⟩
    exact ⟨u, h1, h2⟩
  · intro t ht
    obtain ⟨s, h1, h2⟩ := (rel_range h).2 _ ht
    obtain ⟨u, rfl⟩ := (L.cross h2).2 ⟨t, rfl⟩
    exact ⟨u, h1, h2⟩

theorem skeleton_image (L : Link R D φ) (h : DiskRel R C C') : φ '' C.edgeSkeleton = C'.edgeSkeleton := by
  ext q
  simp only [EmbeddedDisk.edgeSkeleton, image_iUnion, mem_iUnion]
  constructor
  · rintro ⟨a, ha⟩
    rw [L.side (h.choose_spec a)] at ha
    exact ⟨_, ha⟩
  · rintro ⟨a, ha⟩
    have := L.side (h.symm.choose_spec a)
    exact ⟨_, this.symm ▸ ha⟩

/-- **Cells of related disks.** -/
theorem Link.cell (L : Link R D φ) (h : DiskRel R C C') (hC : Located C) (hC' : Located C')
    (hp : C.filling.1 = 0 → φ C.point = C'.point) : φ '' C.cell = C'.cell := by
  have h0 : C'.filling.1 = C.filling.1 := (congrArg Sigma.fst h.choose).symm
  have hf : φ '' (⋃ t ∈ C.flags, range (ST1.flagInclusion M.1.val t)) = ⋃ t ∈ C'.flags, range (ST1.flagInclusion N.1.val t) := by
    rw [image_iUnion₂]
    apply Subset.antisymm
    · refine iUnion₂_subset fun t ht => ?_
      obtain ⟨t', h1, h2⟩ := (L.flag_iff h).1 t (((P1972.good_of hC).flags_iff t).1 ht)
      rw [L.flag h2]
      exact subset_biUnion_of_mem (u := fun t => range (ST1.flagInclusion N.1.val t)) (((P1972.good_of hC').flags_iff t').2 h1)
    · refine iUnion₂_subset fun t' ht => ?_
      obtain ⟨t, h1, h2⟩ := (L.flag_iff h).2 t' (((P1972.good_of hC').flags_iff t').1 ht)
      rw [← L.flag h2]
      exact subset_biUnion_of_mem (u := fun t => φ '' range (ST1.flagInclusion M.1.val t)) (((P1972.good_of hC).flags_iff t).2 h1)
  have hq : φ '' {q | C.filling.1 = 0 ∧ q = C.point} = {q | C'.filling.1 = 0 ∧ q = C'.point} := by
    ext q
    rw [h0]
    constructor
    · rintro ⟨_, ⟨h1, rfl⟩, rfl⟩; exact ⟨h1, hp h1⟩
    · rintro ⟨h1, rfl⟩; exact ⟨_, ⟨h1, rfl⟩, hp h1⟩
  change φ '' ((⋃ t ∈ C.flags, _) ∪ C.edgeSkeleton ∪ {q | C.filling.1 = 0 ∧ q = C.point}) =
    (⋃ t ∈ C'.flags, _) ∪ C'.edgeSkeleton ∪ {q | C'.filling.1 = 0 ∧ q = C'.point}
  rw [image_union, image_union, hf, skeleton_image L h, hq]
end link

section step
variable {k l : ℕ} {x : FiniteSample k} {y : FiniteSample l} {S : Across x y} {tw : Bool}
  {z : PeelState (ST1.representative x.1.1)} {z' : PeelState (ST1.representative y.1.1)}
  {a : PeelEvent (ST1.representative x.1.1)} {a' : PeelEvent (ST1.representative y.1.1)}

/-- Two models of the same step: the same dart of the model stands for related darts. -/
theorem models_match (h : StateRel S z z') (hz : z.Valid) (hz' : z'.Valid) {α : Type} {flip next : α → α} {crossed : α → Prop} {root : α}
    {e : α ≃ DiskDart z.disk.filling.2} {e' : α ≃ DiskDart z'.disk.filling.2} (he : ActiveModel z flip next crossed root e)
    (he' : ActiveModel z' flip next crossed root e') (u : α) : S.rel (z.disk.dart (e u)) (z'.disk.dart (e' u)) := by
  obtain ⟨T, r, hT⟩ := valid_rooted hz
  obtain ⟨r', hT', hr⟩ := paired_root S h hT
  have := P489.join_unique (hT.join hz.1 he) (hT'.join hz'.1 he')
  have h1 : r.symm (e u) = r'.symm (e' u) := Equiv.congr_fun this u
  have h2 := hr (r.symm (e u))
  rwa [r.apply_symm_apply, h1, r'.apply_symm_apply] at h2

/-- **Point children** of related steps. -/
theorem points_match {D φ} (L : Link S.rel D φ) (h : StateRel S z z') (hz : Located z.disk) (hz' : Located z'.disk) (ha : IsPeelEvent x z a)
    (ha' : IsPeelEvent y z' a') (he : EventRel S tw a a') (h0 : a.child.filling.1 = 0) : φ a.child.point = a'.child.point := by
  have hc := he.2.1.choose
  have hr := he.2.2.1.1.choose
  have h0' : a'.child.filling.1 = 0 := (congrArg Sigma.fst hc).symm.trans h0
  have hs := he.1
  suffices ∃ s t, S.rel s t ∧ a.child.point = sideOrigin _ s ∧ a'.child.point = sideOrigin _ t by
    obtain ⟨s, t, h1, h2, h3⟩ := this
    rw [h2, h3, L.org h1]
  have hv := ha.1
  have hv' := ha'.1
  rcases event_cases ha with ⟨j, h1, e, b1, -, -, -, -, b2, -⟩ | ⟨j, h1, e, b1, -, -, -, -, -, b2⟩ | ⟨s, runs, h1, -, -, -, e, b1, b2, b3, -⟩
  · rcases event_cases ha' with ⟨j', h2, e', c1, -, -, -, -, c2, -⟩ | ⟨j', h2, -⟩ | ⟨s', runs', h2, -⟩
    · refine ⟨_, _, ?_, b2 h0, c2 h0'⟩
      clear ha ha' he hs h1 h2 b2 c2
      rcases a with ⟨st, ins, ⟨F, f, t, b⟩, ⟨⟨G, g, t₂, b₂⟩, fr⟩⟩
      rcases a' with ⟨st', ins', ⟨F', f', t', b'⟩, ⟨⟨G', g', t₂', b₂'⟩, fr'⟩⟩
      dsimp only at hc hr e e' b1 c1 h0 h0' ⊢
      subst hc hr
      exact models_match h hv hv' b1 c1 _
    · rw [hs, h2] at h1; cases h1
    · rw [hs, h2] at h1; cases h1
  · rcases event_cases ha' with ⟨j', h2, -⟩ | ⟨j', h2, e', c1, -, -, -, -, -, c2⟩ | ⟨s', runs', h2, -⟩
    · rw [hs, h2] at h1; cases h1
    · refine ⟨_, _, ?_, b2 h0, c2 h0'⟩
      clear ha ha' he hs h1 h2 b2 c2
      rcases a with ⟨st, ins, ⟨F, f, t, b⟩, ⟨⟨G, g, t₂, b₂⟩, fr⟩⟩
      rcases a' with ⟨st', ins', ⟨F', f', t', b'⟩, ⟨⟨G', g', t₂', b₂'⟩, fr'⟩⟩
      dsimp only at hc hr e e' b1 c1 h0 h0' ⊢
      subst hc hr
      exact models_match h hv hv' b1 c1 _
    · rw [hs, h2] at h1; cases h1
  · rcases event_cases ha' with ⟨j', h2, -⟩ | ⟨j', h2, -⟩ | ⟨s', runs', h2, -, -, -, e', c1, c2, c3, -⟩
    · rw [hs, h2] at h1; cases h1
    · rw [hs, h2] at h1; cases h1
    · obtain ⟨rfl, rfl⟩ : s' = s ∧ runs' = runs := by rw [hs, h2] at h1; cases h1; exact ⟨rfl, rfl⟩
      refine ⟨_, _, ?_, face_point hz ha h1 h0 ⟨b1, b2, b3⟩, face_point hz' ha' h2 h0' ⟨c1, c2, c3⟩⟩
      have hw := (face_word ha h1).pos
      have goal : ∀ i, S.rel (z.disk.dart (e (.inr i))) (z'.disk.dart (e' (.inr i))) := by
        clear ha ha' he hs h1 h2 b2 c2 b3 c3
        rcases a with ⟨st, ins, ⟨F, f, t, b⟩, ⟨⟨G, g, t₂, b₂⟩, fr⟩⟩
        rcases a' with ⟨st', ins', ⟨F', f', t', b'⟩, ⟨⟨G', g', t₂', b₂'⟩, fr'⟩⟩
        dsimp only at hc hr e e' b1 c1 h0 h0' ⊢
        subst hc hr
        exact fun i => models_match h hv hv' b1 c1 _
      exact goal _

/-- **What related steps expose.** -/
theorem exposed_match {D φ} (L : Link S.rel D φ) (h : StateRel S z z') (hz : Located z.disk) (hz' : Located z'.disk) (ha : IsPeelEvent x z a)
    (ha' : IsPeelEvent y z' a') (he : EventRel S tw a a') : φ '' exposedOperation x z a = exposedOperation y z' a' := by
  rw [exposed_eq hz ha, exposed_eq hz' ha', image_union, image_iUnion₂]
  have hm {s t} (hst : S.rel s t) : s ∈ range z.disk.dart \ (range a.child.dart ∪ range a.after.disk.dart) ↔
      t ∈ range z'.disk.dart \ (range a'.child.dart ∪ range a'.after.disk.dart) :=
    and_congr (L.mem_iff h.1 hst) (not_congr (or_congr (L.mem_iff he.2.1 hst) (L.mem_iff he.2.2.1.1 hst)))
  congr 1
  · apply Subset.antisymm
    · refine iUnion₂_subset fun t ht => ?_
      obtain ⟨t', -, h2⟩ := (L.flag_iff h.1).1 t ht.1
      rw [L.flag h2]
      exact subset_biUnion_of_mem (u := fun t => range (ST1.flagInclusion (ST1.representative y.1.1).1.val t)) ((hm h2).1 ht)
    · refine iUnion₂_subset fun t' ht => ?_
      obtain ⟨t, -, h2⟩ := (L.flag_iff h.1).2 t' ht.1
      rw [← L.flag h2]
      exact subset_biUnion_of_mem (u := fun t => φ '' range (ST1.flagInclusion (ST1.representative x.1.1).1.val t)) ((hm h2).2 ht)
  · have hf : z'.frame.active = S.names z.frame.active := by rw [h.2]; rfl
    ext q
    simp only [activeEdgeTrace, image_iUnion, mem_iUnion]
    constructor
    · rintro ⟨b, hb, hq⟩
      have hr := h.1.choose_spec b
      rw [L.side hr] at hq
      exact ⟨_, by rw [S.number _ _ hr, hb, hf], hq⟩
    · rintro ⟨b, hb, hq⟩
      have hr := h.1.symm.choose_spec b
      refine ⟨_, ?_, by rw [L.side hr]; exact hq⟩
      apply S.names.injective
      rw [← S.number _ _ hr, hb, hf]
end step

end CriticalFK.P2000
