import CriticalFK.P1492Match

/-! P1492: the quiet set under a `Match`: it is closed, `phi` carries it into the second disk, and with the two
sets `NSet`, `FSet` its image covers the second disk; the map `sigma` of quiet darts. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1492
open I01 S03 ST1 P490 P506 P579 P1487

variable {n n' : ℕ+} {M : ST1.Decorated n} {M' : ST1.Decorated n'}

theorem side_closed (M : ST1.Decorated n) (t : Flag n) (i : Fin 3) :
    IsClosed (flagInclusion M.1.val t '' {p | barycentric p i = 0}) := by
  have : T2Space (FlagSphere M.1.val) := P70.flagSphere_t2 _
  have h1 : Continuous fun p : Triangle => barycentric p i := by
    fin_cases i <;> simp only [barycentric] <;> fun_prop
  exact ((isClosed_singleton.preimage h1).isCompact.image (P1287.flagInclusion_continuous _ t)).isClosed

theorem trace_closed (s : TutteSide M) : IsClosed (tutteSideTrace M s) := by
  rcases s with t | q
  · exact side_closed M t 1
  · exact (side_closed M _ _).union (side_closed M _ _)

theorem range_closed (t : Flag n) : IsClosed (range (flagInclusion M.1.val t)) := by
  have : T2Space (FlagSphere M.1.val) := P70.flagSphere_t2 _
  exact (isCompact_range (P1287.flagInclusion_continuous _ t)).isClosed

theorem dart_finite (D : EmbeddedDisk M) : Finite (DiskDart D.filling.2) := by
  rcases D.filling with ⟨p, D | D⟩
  · exact inferInstanceAs (Finite (Fin 0))
  · exact inferInstanceAs (Finite (Dart D.1))

theorem part_closed (red : Bool) (d : Dart n) : IsClosed (P579.part M red d) := by
  cases red
  · exact (side_closed M _ 2).union (side_closed M _ 2)
  · exact side_closed M _ 2

theorem cell_closed (D : EmbeddedDisk M) : IsClosed D.cell := by
  have : T2Space (FlagSphere M.1.val) := P70.flagSphere_t2 _
  have := dart_finite D
  refine ((isClosed_iUnion_of_finite fun t => isClosed_iUnion_of_finite fun _ => range_closed t).union
    (isClosed_iUnion_of_finite fun a => trace_closed _)).union ?_
  by_cases h : D.filling.1 = 0
  · simp only [h, true_and]; exact isClosed_singleton
  · simp [h]

section Quiet
variable {red : Bool} {D : EmbeddedDisk M} {A : Set (FlagSphere M.1.val)}

theorem quiet_closed : IsClosed (quiet red D A) := by
  have := dart_finite D
  refine ((isClosed_iUnion_of_finite fun t => isClosed_iUnion_of_finite fun _ => range_closed t).union
    (isClosed_iUnion_of_finite fun d => isClosed_iUnion_of_finite fun _ => part_closed red d)).union ?_
  cases red
  · exact isClosed_empty
  · exact isClosed_iUnion_of_finite fun a => isClosed_iUnion_of_finite fun _ => trace_closed _

theorem quiet_cell : quiet red D A ⊆ D.cell := by
  refine union_subset (union_subset (iUnion₂_subset fun t ht => flag_cell ht.1) (iUnion₂_subset fun d hd => hd.1)) ?_
  cases red
  · exact empty_subset _
  · exact iUnion₂_subset fun a _ => trace_cell D a

theorem quiet_disjoint : Disjoint (quiet red D A) A := by
  refine disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨disjoint_iUnion₂_left.2 fun t ht => ht.2,
    disjoint_iUnion₂_left.2 fun d hd => hd.2⟩, ?_⟩
  cases red
  · exact empty_disjoint _
  · exact disjoint_iUnion₂_left.2 fun a ha => ha

/-- The base of an occupied triangle is the whole primal edge. -/
theorem occ_trace {q : TutteTriangle M} (h : P84.Occ M (triangleFlag M q)) :
    ∃ d, tutteSideTrace M (.inr q) = edgeSet M d := by
  have h' : (triangleFlag M q).1.1 ∈ M.2 := h
  refine ⟨(triangleFlag M q).1, ?_⟩
  rw [P872.base_trace (P70.triangleOf_triangleFlag M q)]
  have h1 : seam M (triangleFlag M q) = (edgeFlip n (triangleFlag M q).1, !(triangleFlag M q).2) := by
    simp [seam, h', across]
  have key : ∀ d b, P872.side M 2 (d, b) = edgeHalf M d := fun d b => by
    cases b
    · rfl
    · have h2 := P872.side_across (M := M) 2 (d, false)
      have e : across M.1.val 2 (d, false) = (d, true) := by simp [across]
      rw [e] at h2
      exact h2
  rw [ite_eq_left h', h1, ← Prod.mk.eta (p := triangleFlag M q), key, key]
  rfl

/-- A point of the disk which is not one star from `A` is quiet. -/
theorem quiet_of_star (hD : DiskGeometry D) (hb : D.blue = !red) (h0 : 0 < D.filling.1) {x} (hx : x ∈ D.cell)
    (hs : x ∉ starHull D A) : x ∈ quiet red D A := by
  have hf : ∀ {t}, t ∈ D.flags → x ∈ range (flagInclusion M.1.val t) → x ∈ quiet red D A := fun {t} ht hxt => by
    refine .inl (.inl (mem_iUnion₂.2 ⟨t, ⟨ht, ?_⟩, hxt⟩))
    by_contra h
    exact hs (star_flag ht (not_disjoint_iff_nonempty_inter.1 h) hxt)
  rcases hx with (hx | hx) | ⟨h, -⟩
  · obtain ⟨t, ht, hx⟩ := mem_iUnion₂.1 hx
    exact hf ht hx
  · obtain ⟨a, hx⟩ := mem_iUnion.1 hx
    have hd : Disjoint (tutteSideTrace M (D.dart a)) A := by
      by_contra h
      exact hs (star_side (not_disjoint_iff_nonempty_inter.1 h) hx)
    cases red
    · by_cases ha : Slot D.filling.2 a
      · obtain ⟨i, hi⟩ := ha
        obtain ⟨q, hq, hc⟩ := hD.colour i a hi
        rw [hb] at hc
        obtain ⟨d, hd'⟩ := occ_trace (M := M) (q := q) (by
          by_contra ho
          have h1 := P84.base_color M (triangleFlag M q)
          rw [P70.triangleOf_triangleFlag] at h1
          change (!(triangleFlag M q).2) = _ at h1
          rw [hc] at h1
          simp [ho] at h1)
        rw [← hq] at hd'
        rw [hd'] at hx hd
        exact .inl (.inr (mem_iUnion₂.2 ⟨d, ⟨hd'.symm.subset.trans (trace_cell D a), hd⟩, hx⟩))
      · cases hda : D.dart a with
        | inl u =>
          rw [hda] at hx
          obtain ⟨p, -, rfl⟩ := hx
          exact hf (((good hD).flags_iff u).2 ⟨a, hda⟩) ⟨p, rfl⟩
        | inr q =>
          rw [hda] at hx
          obtain ⟨u, hu, hx⟩ := P872.trace_flags hx
          exact hf (((good hD).flags_iff u).2 (tri_has hD ((P70.triangleOf_triangleFlag M q).trans hu.symm)
            (inner_base hD hda ha))) hx
    · exact .inr (mem_iUnion₂.2 ⟨a, hd, hx⟩)
  · exact absurd h h0.ne'

end Quiet

section Carry
variable {red : Bool} {D : EmbeddedDisk M} {D' : EmbeddedDisk M'} {near far : Set (FlagSphere M.1.val)}
  {rel : Flag n → Flag n' → Prop} {gap out : Flag n' → Prop}

theorem quiet_off {x} (hx : x ∈ quiet red D (near ∪ far)) : x ∈ D.cell ∧ x ∉ near ∧ x ∉ far :=
  have h := disjoint_left.1 quiet_disjoint hx
  ⟨quiet_cell hx, fun h1 => h (.inl h1), fun h1 => h (.inr h1)⟩

theorem star_union {A B : Set (FlagSphere M.1.val)} {x} (h : x ∈ starHull D (A ∪ B)) : x ∈ starHull D A ∨ x ∈ starHull D B := by
  rcases h with (h | h) | h
  · exact h.imp (fun h => subset_starHull D _ h) fun h => subset_starHull D _ h
  · obtain ⟨t, ⟨ht, z, hz, h1⟩, hx⟩ := mem_iUnion₂.1 h
    exact h1.imp (fun h => star_flag ht ⟨z, hz, h⟩ hx) fun h => star_flag ht ⟨z, hz, h⟩ hx
  · obtain ⟨a, ⟨z, hz, h1⟩, hx⟩ := mem_iUnion₂.1 h
    exact h1.imp (fun h => star_side ⟨z, hz, h⟩ hx) fun h => star_side ⟨z, hz, h⟩ hx

/-- A point with a copy: quiet and mapped by `phi`, or one star from `near`, or one star from `far`. -/
theorem Match.pair_cases (h : Match D D' near far rel gap out) (hD : DiskGeometry D) (hb : D.blue = !red)
    (h0 : 0 < D.filling.1) {x x'} (hx : x ∈ D.cell) (hp : Pair (M := M) (M' := M') rel x x') :
    (x ∈ quiet red D (near ∪ far) ∧ x' = phi M' rel x) ∨ (x ∈ starHull D near ∧ x' ∈ NSet D D' near rel gap) ∨
      (x ∈ starHull D far ∧ x' ∈ FSet D D' far rel out) := by
  have hx' : x' ∈ D'.cell := by
    obtain ⟨u, u', p, hu, rfl, rfl⟩ := hp
    exact (h.cell hu p).1 hx
  have key : ∀ (A : Set (FlagSphere M.1.val)) (g : Flag n' → Prop), x ∈ starHull D A → x' ∈ SideSet D D' A rel g := by
    intro A g hA
    refine ⟨hx', ?_⟩
    obtain ⟨u, u', p, hu, rfl, rfl⟩ := hp
    exact ⟨u', p, rfl, .inr ⟨u, hu, hA⟩⟩
  by_cases h1 : x ∈ starHull D near
  · exact .inr (.inl ⟨h1, key _ _ h1⟩)
  by_cases h2 : x ∈ starHull D far
  · exact .inr (.inr ⟨h2, key _ _ h2⟩)
  have h3 := quiet_of_star hD hb h0 hx (A := near ∪ far) fun h => (star_union h).elim h1 h2
  obtain ⟨a, b, c⟩ := quiet_off h3
  exact .inl ⟨h3, (h.phi_eq a b c hp).symm⟩

theorem Match.phi_pair (h : Match D D' near far rel gap out) {x} (hx : x ∈ quiet red D (near ∪ far)) :
    Pair (M := M) (M' := M') rel x (phi M' rel x) := by
  obtain ⟨a, b, c⟩ := quiet_off hx
  obtain ⟨⟨u, p⟩, he⟩ := Quotient.exists_rep x
  obtain ⟨u', hu⟩ := h.pair_first a b c he.symm
  have h1 : Pair (M := M) (M' := M') rel x (flagInclusion M'.1.val u' p) := ⟨u, u', p, hu, he.symm, rfl⟩
  rwa [h.phi_eq a b c h1]

theorem Match.phi_cell (h : Match D D' near far rel gap out) : MapsTo (phi M' rel) (quiet red D (near ∪ far)) D'.cell := by
  intro x hx
  obtain ⟨u, u', p, hu, h1, h2⟩ := h.phi_pair hx
  rw [h2]
  exact (h.cell hu p).1 (h1 ▸ (quiet_off hx).1)

theorem Match.phi_injOn (h : Match D D' near far rel gap out) : InjOn (phi M' rel) (quiet red D (near ∪ far)) :=
  fun _ hx _ hy he => h.pair_inj (quiet_off hx).1 (quiet_off hx).2.1 (quiet_off hx).2.2 (h.phi_pair hx) (he ▸ h.phi_pair hy)

theorem Match.phi_cont (h : Match D D' near far rel gap out) : ContinuousOn (phi M' rel) (quiet red D (near ∪ far)) :=
  h.phi_continuous quiet_closed quiet_cell (disjoint_left.2 fun _ hx => (quiet_off hx).2.1)
    (disjoint_left.2 fun _ hx => (quiet_off hx).2.2)

theorem Match.cover (h : Match D D' near far rel gap out) (hD : DiskGeometry D) (hb : D.blue = !red) (h0 : 0 < D.filling.1) :
    NSet D D' near rel gap ∪ phi M' rel '' quiet red D (near ∪ far) ∪ FSet D D' far rel out = D'.cell := by
  refine Subset.antisymm (union_subset (union_subset (fun _ h => h.1) h.phi_cell.image_subset) fun _ h => h.1) ?_
  intro x' hx'
  obtain ⟨⟨u', p⟩, he⟩ := Quotient.exists_rep x'
  have he' : x' = flagInclusion M'.1.val u' p := he.symm
  rcases h.cases u' with h1 | h1 | ⟨u, hu⟩
  · exact .inl (.inl ⟨hx', u', p, he', .inl h1⟩)
  · exact .inr ⟨hx', u', p, he', .inl h1⟩
  · have hx := (h.cell hu p).2 (he' ▸ hx')
    rcases h.pair_cases hD hb h0 hx ⟨u, u', p, hu, rfl, he'⟩ with h2 | h2 | h2
    · exact .inl (.inr ⟨_, h2.1, h2.2.symm⟩)
    · exact .inl (.inl h2.2)
    · exact .inr h2.2

theorem Match.phi_near (h : Match D D' near far rel gap out) (hd : Disjoint ((starHull D)^[3] near) far)
    {x} (hx : x ∈ quiet red D (near ∪ far)) (h1 : phi M' rel x ∈ NSet D D' near rel gap) : x ∈ (starHull D)^[2] near :=
  star_two (h.pair_side (fun _ hx h => star_apart hd hx (subset_starHull D _ h)) (h.phi_pair hx) h1)

theorem Match.phi_far (h : Match D D' near far rel gap out) (hd : Disjoint ((starHull D)^[3] near) far)
    {x} (hx : x ∈ quiet red D (near ∪ far)) (h1 : phi M' rel x ∈ FSet D D' far rel out) : x ∈ (starHull D)^[2] far :=
  star_two (h.symm.pair_side (fun _ hx h => star_apart hd (subset_starHull D _ h) hx) (h.phi_pair hx) h1)

theorem Match.quiet_flag (h : Match D D' near far rel gap out) {t : Flag n} (ht : t ∈ quietFlags D (near ∪ far)) :
    ∃ t' ∈ D'.flags, ∀ p, phi M' rel (flagInclusion M.1.val t p) = flagInclusion M'.1.val t' p := by
  have hq : ∀ p, flagInclusion M.1.val t p ∈ quiet true D (near ∪ far) := fun p =>
    .inl (.inl (mem_iUnion₂.2 ⟨t, ht, p, rfl⟩))
  obtain ⟨a, b, c⟩ := quiet_off (hq (triangleCorner 0))
  obtain ⟨t', h1⟩ := h.pair_first a b c rfl
  refine ⟨t', h.flags h1 ht.1, fun p => ?_⟩
  obtain ⟨a, b, c⟩ := quiet_off (hq p)
  exact h.phi_eq a b c ⟨t, t', p, h1, rfl, rfl⟩

/-- The copy of a dart. -/
def sigma (rel : Flag n → Flag n' → Prop) (d : Dart n) : Dart n' :=
  if h : ∃ u', rel (d, false) u' then h.choose.1 else root n'

theorem Match.sigma_rel (h : Match D D' near far rel gap out) {d : Dart n} {u'} (hd : rel (d, false) u') :
    u' = (sigma rel d, false) := by
  have he : ∃ u', rel (d, false) u' := ⟨u', hd⟩
  have h1 : u' = he.choose := h.right hd he.choose_spec
  rw [sigma, dite_eq_left he, ← h1]
  exact Prod.ext rfl (h.bit hd).symm

theorem half_part (red : Bool) (d : Dart n) : edgeHalf M d ⊆ P579.part M red d := by
  cases red
  · exact subset_union_left
  · exact subset_rfl

theorem Match.quiet_dart (h : Match D D' near far rel gap out) {d : Dart n} (hd : d ∈ quietDarts red D (near ∪ far))
    {p : Triangle} (hp : barycentric p 2 = 0) : flagInclusion M.1.val (d, false) p ∈ D.cell ∧
      flagInclusion M.1.val (d, false) p ∉ near ∧ flagInclusion M.1.val (d, false) p ∉ far ∧ rel (d, false) (sigma rel d, false) := by
  have hx : flagInclusion M.1.val (d, false) p ∈ quiet red D (near ∪ far) :=
    .inl (.inr (mem_iUnion₂.2 ⟨d, hd, half_part red d ⟨p, hp, rfl⟩⟩))
  obtain ⟨a, b, c⟩ := quiet_off hx
  obtain ⟨u', hu⟩ := h.pair_first a b c rfl
  exact ⟨a, b, c, h.sigma_rel hu ▸ hu⟩

theorem Match.sigma_edge (h : Match D D' near far rel gap out) {d : Dart n} (hd : d ∈ quietDarts red D (near ∪ far))
    (p : Triangle) (hp : barycentric p 2 = 0) :
    phi M' rel (flagInclusion M.1.val (d, false) p) = flagInclusion M'.1.val (sigma rel d, false) p := by
  obtain ⟨a, b, c, hr⟩ := h.quiet_dart hd hp
  exact h.phi_eq a b c ⟨_, _, p, hr, rfl, rfl⟩

theorem Match.sigma_flip (h : Match D D' near far rel gap out) {d : Dart n} (hd : d ∈ quietDarts red D (near ∪ far)) :
    sigma rel (edgeFlip n d) = edgeFlip n' (sigma rel d) := by
  have hm : ∀ i : Fin 3, i ≠ 1 → barycentric (triangleCorner 1) i = 0 := fun i hi => by
    rw [bary_corner, ite_eq_right (Ne.symm hi)]
  obtain ⟨a, b, c, hr⟩ := h.quiet_dart hd (hm 2 (by decide))
  have go : ∀ {u : Flag n} {u' : Flag n'} (i : Fin 3), i ≠ 1 → rel u u' →
      flagInclusion M.1.val u (triangleCorner 1) = flagInclusion M.1.val (d, false) (triangleCorner 1) →
      rel (across M.1.val i u) (across M'.1.val i u') ∧
      flagInclusion M.1.val (across M.1.val i u) (triangleCorner 1) = flagInclusion M.1.val (d, false) (triangleCorner 1) := by
    intro u u' i hi hu he
    refine ⟨?_, (glue_eq M u i (hm i hi)).trans he⟩
    rcases h.step hu (hm i hi) ((h.cell hu _).1 (he ▸ a)) with h1 | h1 | h1
    · exact h1
    · exact (b (he ▸ h1.1)).elim
    · exact (c (he ▸ h1.1)).elim
  obtain ⟨h1, e1⟩ := go 0 (by decide) hr rfl
  obtain ⟨h2, -⟩ := go 2 (by decide) h1 e1
  have h3 : rel (edgeFlip n d, false) (edgeFlip n' (sigma rel d), false) := by simpa [across] using h2
  exact (congrArg Prod.fst (h.sigma_rel h3)).symm

theorem Match.sigma_inj (h : Match D D' near far rel gap out) : InjOn (sigma rel) (quietDarts red D (near ∪ far)) := by
  intro d hd d' hd' he
  have h0 : barycentric (triangleCorner 0) 2 = 0 := by rw [bary_corner]; simp
  obtain ⟨-, -, -, h1⟩ := h.quiet_dart hd h0
  obtain ⟨-, -, -, h2⟩ := h.quiet_dart hd' h0
  rw [he] at h1
  exact congrArg Prod.fst (h.left h1 h2)

end Carry

end CriticalFK.P1492
