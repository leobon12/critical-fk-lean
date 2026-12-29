import CriticalFK.H19Stars
import CriticalFK.P1487
import CriticalFK.P1287Gluing

/-! P1492: flags of two maps which correspond to each other (`Match`), and what follows from it on the flag
spheres: the map `phi`, the two closed sets `NSet`, `FSet`. Everything is read flag by flag: a gluing step
at a point of the disk leads from related flags to related flags, or the point is near, or it is far. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1492
open I01 S03 ST1 P490 P579

variable {n n' : ℕ+} {M : ST1.Decorated n} {M' : ST1.Decorated n'}

/-- `rel u u'`: the flag `u` is retained and `u'` is its copy. The other flags of the second map are omitted
near flags (`gap`) or omitted far flags (`out`, with the exterior). `near`, `far` are sets of the first map. -/
structure Match (D : EmbeddedDisk M) (D' : EmbeddedDisk M') (near far : Set (FlagSphere M.1.val))
    (rel : Flag n → Flag n' → Prop) (gap out : Flag n' → Prop) : Prop where
  right : ∀ {u u' w'}, rel u u' → rel u w' → u' = w'
  left : ∀ {u w u'}, rel u u' → rel w u' → u = w
  bit : ∀ {u u'}, rel u u' → u.2 = u'.2
  cases : ∀ u', gap u' ∨ out u' ∨ ∃ u, rel u u'
  relGap : ∀ {u u'}, rel u u' → ¬ gap u'
  relOut : ∀ {u u'}, rel u u' → ¬ out u'
  gapOut : ∀ {u'}, gap u' → ¬ out u'
  first : ∀ u, range (flagInclusion M.1.val u) ∩ D.cell ⊆ near ∨
    range (flagInclusion M.1.val u) ∩ D.cell ⊆ far ∨ ∃ u', rel u u'
  cell : ∀ {u u'}, rel u u' → ∀ p, flagInclusion M.1.val u p ∈ D.cell ↔ flagInclusion M'.1.val u' p ∈ D'.cell
  flags : ∀ {u u'}, rel u u' → u ∈ D.flags → u' ∈ D'.flags
  stepGap : ∀ {u' p i}, gap u' → barycentric p i = 0 → flagInclusion M'.1.val u' p ∈ D'.cell →
    ¬ out (across M'.1.val i u') ∧ ∀ w, rel w (across M'.1.val i u') → flagInclusion M.1.val w p ∈ near
  stepOut : ∀ {u' p i}, out u' → barycentric p i = 0 → flagInclusion M'.1.val u' p ∈ D'.cell →
    ¬ gap (across M'.1.val i u') ∧ ∀ w, rel w (across M'.1.val i u') → flagInclusion M.1.val w p ∈ far
  step : ∀ {u u' p i}, rel u u' → barycentric p i = 0 → flagInclusion M'.1.val u' p ∈ D'.cell →
    rel (across M.1.val i u) (across M'.1.val i u') ∨
    (flagInclusion M.1.val u p ∈ near ∧ ¬ out (across M'.1.val i u') ∧
      ∀ w, rel w (across M'.1.val i u') → flagInclusion M.1.val w p ∈ near) ∨
    (flagInclusion M.1.val u p ∈ far ∧ ¬ gap (across M'.1.val i u') ∧
      ∀ w, rel w (across M'.1.val i u') → flagInclusion M.1.val w p ∈ far)

/-! ### Stars -/

section Stars
variable {D : EmbeddedDisk M} {A B : Set (FlagSphere M.1.val)}

theorem star_flag {t : Flag n} (ht : t ∈ D.flags) (h : (range (flagInclusion M.1.val t) ∩ A).Nonempty) :
    range (flagInclusion M.1.val t) ⊆ starHull D A :=
  fun _ hx => .inl (.inr (mem_iUnion₂.2 ⟨t, ⟨ht, h⟩, hx⟩))

theorem star_side {a} (h : (tutteSideTrace M (D.dart a) ∩ A).Nonempty) :
    tutteSideTrace M (D.dart a) ⊆ starHull D A :=
  fun _ hx => .inr (mem_iUnion₂.2 ⟨a, h, hx⟩)

/-- A point one star from `B` and in `S` gives a point of `B` one star from `S`. -/
theorem star_swap {S : Set (FlagSphere M.1.val)} {x} (hS : x ∈ S) (hx : x ∈ starHull D B) :
    ∃ z ∈ B, z ∈ starHull D S := by
  rcases hx with (hx | hx) | hx
  · exact ⟨x, hx, subset_starHull D S hS⟩
  · obtain ⟨t, ⟨ht, z, hz, hzB⟩, hxt⟩ := mem_iUnion₂.1 hx
    exact ⟨z, hzB, star_flag ht ⟨x, hxt, hS⟩ hz⟩
  · obtain ⟨a, ⟨z, hz, hzB⟩, hxt⟩ := mem_iUnion₂.1 hx
    exact ⟨z, hzB, star_side ⟨x, hxt, hS⟩ hz⟩

theorem star_apart (h : Disjoint ((starHull D)^[3] A) B) {x} (h1 : x ∈ starHull D A) : x ∉ starHull D B := by
  intro h2
  obtain ⟨z, hz, hz'⟩ := star_swap h1 h2
  exact disjoint_left.1 h (starHull_iterate_mono D A (k := 2) (m := 3) (by norm_num) hz') hz

theorem star_two : starHull D A ⊆ (starHull D)^[2] A := starHull_iterate_mono D A (k := 1) (m := 2) (by norm_num)

theorem star_closed (hA : IsClosed A) : IsClosed (starHull D A) := by
  have : T2Space (FlagSphere M.1.val) := P70.flagSphere_t2 _
  have : Finite (DiskDart D.filling.2) := by
    rcases D.filling with ⟨p, D | D⟩
    · exact inferInstanceAs (Finite (Fin 0))
    · exact inferInstanceAs (Finite (Dart D.1))
  have hc := P1287.flagInclusion_continuous M.1.val
  refine (hA.union (isClosed_iUnion_of_finite fun t => isClosed_iUnion_of_finite fun _ =>
    (isCompact_range (hc t)).isClosed)).union (isClosed_iUnion_of_finite fun a => isClosed_iUnion_of_finite fun _ => ?_)
  have hs : ∀ (t : Flag n) (i : Fin 3), IsClosed (flagInclusion M.1.val t '' {p | barycentric p i = 0}) := fun t i => by
    have h1 : Continuous fun p : Triangle => barycentric p i := by
      fin_cases i <;> simp only [barycentric] <;> fun_prop
    exact ((isClosed_singleton.preimage h1).isCompact.image (hc t)).isClosed
  rcases D.dart a with t | q
  · exact hs t 1
  · exact (hs _ _).union (hs _ _)

end Stars

section Consequences
variable {D : EmbeddedDisk M} {D' : EmbeddedDisk M'} {near far : Set (FlagSphere M.1.val)}
  {rel : Flag n → Flag n' → Prop} {gap out : Flag n' → Prop}

/-- Points of retained flags which correspond to each other. -/
def Pair (rel : Flag n → Flag n' → Prop) (x : FlagSphere M.1.val) (x' : FlagSphere M'.1.val) : Prop :=
  ∃ u u' p, rel u u' ∧ x = flagInclusion M.1.val u p ∧ x' = flagInclusion M'.1.val u' p

/-- All readings of a point near `near` come from omitted near flags or from points one star from `near`. -/
def Side (D : EmbeddedDisk M) (A : Set (FlagSphere M.1.val)) (rel : Flag n → Flag n' → Prop) (g : Flag n' → Prop)
    (q : Flag n' × Triangle) : Prop := g q.1 ∨ ∃ u, rel u q.1 ∧ flagInclusion M.1.val u q.2 ∈ starHull D A

def SideSet (D : EmbeddedDisk M) (D' : EmbeddedDisk M') (A : Set (FlagSphere M.1.val))
    (rel : Flag n → Flag n' → Prop) (g : Flag n' → Prop) : Set (FlagSphere M'.1.val) :=
  {x | x ∈ D'.cell ∧ ∃ u' p, x = flagInclusion M'.1.val u' p ∧ Side D A rel g (u',p)}

/-- The omitted near data and the retained flags which meet `near`. -/
abbrev NSet (D : EmbeddedDisk M) (D' : EmbeddedDisk M') (near : Set (FlagSphere M.1.val))
    (rel : Flag n → Flag n' → Prop) (gap : Flag n' → Prop) := SideSet D D' near rel gap
abbrev FSet (D : EmbeddedDisk M) (D' : EmbeddedDisk M') (far : Set (FlagSphere M.1.val))
    (rel : Flag n → Flag n' → Prop) (out : Flag n' → Prop) := SideSet D D' far rel out

/-- The same matching with the two sides exchanged. -/
theorem Match.symm (h : Match D D' near far rel gap out) : Match D D' far near rel out gap where
  right := h.right
  left := h.left
  bit := h.bit
  cases u' := by rcases h.cases u' with h | h | h; exacts [.inr (.inl h), .inl h, .inr (.inr h)]
  relGap := h.relOut
  relOut := h.relGap
  gapOut h1 h2 := h.gapOut h2 h1
  first u := by rcases h.first u with h | h | h; exacts [.inr (.inl h), .inl h, .inr (.inr h)]
  cell := h.cell
  flags := h.flags
  stepGap := h.stepOut
  stepOut := h.stepGap
  step h1 h2 h3 := by rcases h.step h1 h2 h3 with h | h | h; exacts [.inl h, .inr (.inr h), .inr (.inl h)]

theorem Match.side_step (h : Match D D' near far rel gap out) (hd : ∀ x ∈ starHull D near, x ∉ far)
    {u' : Flag n'} {p : Triangle} {i : Fin 3} (hi : barycentric p i = 0) (hc : flagInclusion M'.1.val u' p ∈ D'.cell)
    (hs : Side D near rel gap (u',p)) : Side D near rel gap (across M'.1.val i u', p) := by
  have fin : ¬ out (across M'.1.val i u') ∧ (∀ w, rel w (across M'.1.val i u') → flagInclusion M.1.val w p ∈ near) →
      Side D near rel gap (across M'.1.val i u', p) := fun ⟨h1, h2⟩ => by
    rcases h.cases (across M'.1.val i u') with h3 | h3 | ⟨w, h3⟩
    · exact .inl h3
    · exact (h1 h3).elim
    · exact .inr ⟨w, h3, subset_starHull D _ (h2 w h3)⟩
  rcases hs with hs | ⟨u, hu, hx⟩
  · exact fin (h.stepGap hs hi hc)
  · rcases h.step hu hi hc with h1 | h1 | h1
    · refine .inr ⟨_, h1, ?_⟩
      have hg : flagInclusion M.1.val (across M.1.val i u) p = flagInclusion M.1.val u p := glue_eq M u i hi
      exact mem_of_eq_of_mem hg hx
    · exact fin h1.2
    · exact (hd _ hx h1.1).elim

/-- `Side` belongs to the point, not to the flag from which it is read. -/
theorem Match.side_all (h : Match D D' near far rel gap out) (hd : ∀ x ∈ starHull D near, x ∉ far)
    {u' w' : Flag n'} {p q : Triangle} (he : flagInclusion M'.1.val u' p = flagInclusion M'.1.val w' q)
    (hc : flagInclusion M'.1.val u' p ∈ D'.cell) (hs : Side D near rel gap (u',p)) : Side D near rel gap (w',q) := by
  have key := P84.glue_lift M' (Q := fun q => flagInclusion M'.1.val q.1 q.2 ∈ D'.cell → Side D near rel gap q)
    (fun u p i hi hq hc => by
      have hg : flagInclusion M'.1.val (across M'.1.val i u) p = flagInclusion M'.1.val u p := glue_eq M' u i hi
      rw [hg] at hc
      exact h.side_step hd hi hc (hq hc)) (Quotient.exact he)
  exact key.mp (fun _ => hs) (he ▸ hc)

theorem Match.sets_disjoint (h : Match D D' near far rel gap out) (hd : Disjoint ((starHull D)^[3] near) far) :
    Disjoint (NSet D D' near rel gap) (FSet D D' far rel out) := by
  rw [disjoint_left]
  rintro x ⟨hc, u', p, rfl, h1⟩ ⟨-, w', q, he, h2⟩
  have h3 := h.side_all (fun x hx => fun h => star_apart hd hx (subset_starHull D _ h)) he hc h1
  rcases h2 with h2 | ⟨u, hu, hx⟩ <;> rcases h3 with h3 | ⟨w, hw, hy⟩
  · exact h.gapOut h3 h2
  · exact h.relOut hw h2
  · exact h.relGap hu h3
  · cases h.left hu hw
    exact star_apart hd hy hx

theorem sideSet_closed (D : EmbeddedDisk M) (hD' : IsClosed D'.cell) (hn : IsClosed near) : IsClosed (SideSet D D' near rel gap) := by
  have : T2Space (FlagSphere M'.1.val) := P70.flagSphere_t2 _
  have he : SideSet D D' near rel gap = D'.cell ∩ ⋃ u' : Flag n', flagInclusion M'.1.val u' '' {p | Side D near rel gap (u',p)} := by
    ext x
    simp only [SideSet, mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_image]
    exact and_congr_right fun _ => ⟨fun ⟨u, p, h1, h2⟩ => ⟨u, p, h2, h1.symm⟩, fun ⟨u, p, h1, h2⟩ => ⟨u, p, h2.symm, h1⟩⟩
  rw [he]
  refine hD'.inter (isClosed_iUnion_of_finite fun u' => (IsCompact.image ?_ (P1287.flagInclusion_continuous _ _)).isClosed)
  refine IsClosed.isCompact ?_
  by_cases hg : gap u'
  · simp [Side, hg]
  · have : {p | Side D near rel gap (u',p)} = ⋃ u : Flag n, {p | rel u u' ∧ flagInclusion M.1.val u p ∈ starHull D near} := by
      ext p; simp [Side, hg]
    rw [this]
    refine isClosed_iUnion_of_finite fun u => ?_
    by_cases hr : rel u u'
    · simp only [hr, true_and]
      exact (star_closed hn).preimage (P1287.flagInclusion_continuous M.1.val u)
    · simp [hr]

/-! ### The map -/

theorem Match.pair_first (h : Match D D' near far rel gap out) {x} (hx : x ∈ D.cell) (hn : x ∉ near) (hf : x ∉ far)
    {u p} (he : x = flagInclusion M.1.val u p) : ∃ u', rel u u' := by
  subst he
  rcases h.first u with h1 | h1 | h1
  · exact (hn (h1 ⟨⟨p, rfl⟩, hx⟩)).elim
  · exact (hf (h1 ⟨⟨p, rfl⟩, hx⟩)).elim
  · exact h1

theorem Match.pair_unique (h : Match D D' near far rel gap out) {x x' y'} (hx : x ∈ D.cell) (hn : x ∉ near) (hf : x ∉ far)
    (h1 : Pair (M := M) (M' := M') rel x x') (h2 : Pair (M := M) (M' := M') rel x y') : x' = y' := by
  obtain ⟨u, u', p, hu, rfl, rfl⟩ := h1
  obtain ⟨w, w', q, hw, he, rfl⟩ := h2
  have key := P84.glue_lift M (Q := fun q => flagInclusion M.1.val q.1 q.2 = flagInclusion M.1.val u p ∧
      ∃ v', rel q.1 v' ∧ flagInclusion M'.1.val v' q.2 = flagInclusion M'.1.val u' p)
    (fun v r i hi => by
      rintro ⟨h1, v', h2, h3⟩
      have hg : flagInclusion M.1.val (across M.1.val i v) r = flagInclusion M.1.val v r := glue_eq M v i hi
      have hg' : flagInclusion M'.1.val (across M'.1.val i v') r = flagInclusion M'.1.val v' r := glue_eq M' v' i hi
      refine ⟨hg.trans h1, across M'.1.val i v', ?_, hg'.trans h3⟩
      rcases h.step h2 hi ((h.cell h2 r).1 (h1 ▸ hx)) with h4 | h4 | h4
      · exact h4
      · exact (hn (h1 ▸ h4.1)).elim
      · exact (hf (h1 ▸ h4.1)).elim) (Quotient.exact he)
  obtain ⟨-, v', h1, h2⟩ := key.mp ⟨rfl, u', hu, rfl⟩
  rw [← h2, h.right h1 hw]

theorem Match.pair_inj (h : Match D D' near far rel gap out) {x y x'} (hx : x ∈ D.cell) (hn : x ∉ near) (hf : x ∉ far)
    (h1 : Pair (M := M) (M' := M') rel x x') (h2 : Pair (M := M) (M' := M') rel y x') : x = y := by
  obtain ⟨u, u', p, hu, rfl, rfl⟩ := h1
  obtain ⟨w, w', q, hw, rfl, he⟩ := h2
  have key := P84.glue_lift M' (Q := fun q => ∃ v, rel v q.1 ∧ flagInclusion M.1.val v q.2 = flagInclusion M.1.val u p)
    (fun v' r i hi => by
      rintro ⟨v, h2, h3⟩
      have hg : flagInclusion M.1.val (across M.1.val i v) r = flagInclusion M.1.val v r := glue_eq M v i hi
      refine ⟨across M.1.val i v, ?_, hg.trans h3⟩
      rcases h.step h2 hi ((h.cell h2 r).1 (h3 ▸ hx)) with h4 | h4 | h4
      · exact h4
      · exact (hn (h3 ▸ h4.1)).elim
      · exact (hf (h3 ▸ h4.1)).elim) (Quotient.exact he)
  obtain ⟨v, h1, h2⟩ := key.mp ⟨u, hu, rfl⟩
  rw [← h2, h.left h1 hw]

/-- A point with a retained reading is on the near side only if it is one star from `near`. -/
theorem Match.pair_side (h : Match D D' near far rel gap out) (hd : ∀ x ∈ starHull D near, x ∉ far) {x x'}
    (h1 : Pair (M := M) (M' := M') rel x x') (h2 : x' ∈ NSet D D' near rel gap) : x ∈ starHull D near := by
  obtain ⟨u, u', p, hu, rfl, rfl⟩ := h1
  obtain ⟨hc, w', q, he, h2⟩ := h2
  rcases h.side_all hd he.symm (he ▸ hc) h2 with h3 | ⟨w, hw, hy⟩
  · exact (h.relGap hu h3).elim
  · rwa [h.left hu hw]

/-- The partial isomorphism, extended by a constant. -/
def phi (M' : ST1.Decorated n') (rel : Flag n → Flag n' → Prop) (x : FlagSphere M.1.val) : FlagSphere M'.1.val :=
  if h : ∃ x', Pair (M := M) (M' := M') rel x x' then h.choose else flagInclusion M'.1.val (root n', false) (triangleCorner 0)

theorem Match.phi_eq (h : Match D D' near far rel gap out) {x x'} (hx : x ∈ D.cell) (hn : x ∉ near) (hf : x ∉ far)
    (h1 : Pair (M := M) (M' := M') rel x x') : phi M' rel x = x' := by
  have he : ∃ x', Pair (M := M) (M' := M') rel x x' := ⟨x', h1⟩
  rw [phi, dite_eq_left he]
  exact h.pair_unique hx hn hf he.choose_spec h1

theorem Match.phi_continuous (h : Match D D' near far rel gap out) {Q : Set (FlagSphere M.1.val)} (hQ : IsClosed Q)
    (hc : Q ⊆ D.cell) (hn : Disjoint Q near) (hf : Disjoint Q far) : ContinuousOn (phi M' rel) Q := by
  have : T2Space (FlagSphere M.1.val) := P70.flagSphere_t2 _
  rw [continuousOn_iff_isClosed]
  intro C hC
  refine ⟨⋃ u : Flag n, ⋃ u' : Flag n', ⋃ _ : rel u u', flagInclusion M.1.val u ''
    {p | flagInclusion M.1.val u p ∈ Q ∧ flagInclusion M'.1.val u' p ∈ C},
    isClosed_iUnion_of_finite fun u => isClosed_iUnion_of_finite fun u' => isClosed_iUnion_of_finite fun _ => ?_, ?_⟩
  · exact (((hQ.preimage (P1287.flagInclusion_continuous _ u)).inter
      (hC.preimage (P1287.flagInclusion_continuous _ u'))).isCompact.image (P1287.flagInclusion_continuous _ u)).isClosed
  · ext x
    simp only [mem_inter_iff, mem_preimage, mem_iUnion, mem_image, mem_ofPred_eq]
    refine and_congr_left fun hx => ⟨fun h1 => ?_, ?_⟩
    · obtain ⟨⟨u, p⟩, he⟩ := Quotient.exists_rep x
      obtain ⟨u', hu⟩ := h.pair_first (hc hx) (disjoint_left.1 hn hx) (disjoint_left.1 hf hx) he.symm
      have h2 := h.phi_eq (hc hx) (disjoint_left.1 hn hx) (disjoint_left.1 hf hx) ⟨u, u', p, hu, he.symm, rfl⟩
      have he' : flagInclusion M.1.val u p = x := he
      exact ⟨u, u', hu, p, ⟨mem_of_eq_of_mem he' hx, h2 ▸ h1⟩, he'⟩
    · rintro ⟨u, u', hu, p, ⟨-, h1⟩, rfl⟩
      rwa [h.phi_eq (hc hx) (disjoint_left.1 hn hx) (disjoint_left.1 hf hx) ⟨u, u', p, hu, rfl, rfl⟩]

end Consequences

end CriticalFK.P1492
