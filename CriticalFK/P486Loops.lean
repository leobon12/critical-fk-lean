import CriticalFK.P486Reg

/-! P486: the interfaces inside of the disk are the same in all maps which contain the disk, with the same numbers of flags. -/
noncomputable section
open Set Topology
open scoped Classical
namespace CriticalFK.P486
open ST1 S03 P84 P84.RingData

variable {n n' : ℕ+} {k : ℕ}

/-- The two steps along an interface, in the labels of the disk. -/
def stepSeam (D : Disk k) (a : KD D) : KD D := (a.1, !a.2)
def stepLink (D : Disk k) (a : KD D) : KD D := Sum.elim id (fun _ => a) (stD D 1 (.inl a))
inductive Nxt (D : Disk k) : KD D → KD D → Prop
  | seam (a) : Nxt D a (stepSeam D a)
  | link (a) : Nxt D a (stepLink D a)

namespace CutOn
variable {s s' : Bool} {M : Decorated n} {M' : Decorated n'} {D : Disk k} {R I R' I' : Type} {G : RingData R I} {G' : RingData R' I'}
  (C : CutOn s M D G) (C' : CutOn s' M' D G')

theorem fl_seam (a : KD D) : seam M (C.fl (.inl a)) = C.fl (.inl (stepSeam D a)) :=
  C.fl_eq (q := .inl (stepSeam D a)) (C.isFl_seam (C.fl_spec (.inl a)))
theorem fl_link (a : KD D) : across M.1.val 1 (C.fl (.inl a)) = C.fl (.inl (stepLink D a)) := by
  have h := C.fl_step 1 (.inl a) (fun _ => rfl)
  rw [acr_one] at h
  rw [h]; congr 1
  unfold stepLink
  rcases h1 : stD D 1 (.inl a) with b | y
  · rfl
  · exact absurd ((core D).base 1 a y h1) (by decide)

/-- The flags of an interface which meets the inside of the disk. -/
theorem comp_iff (a : KD D) (t : Flag n) : comp M t = comp M (C.fl (.inl a)) ↔ ∃ b, Relation.EqvGen (Nxt D) a b ∧ t = C.fl (.inl b) := by
  constructor
  · intro h
    let Q : Flag n → Prop := fun t => ∃ b, Relation.EqvGen (Nxt D) a b ∧ t = C.fl (.inl b)
    have q1 : ∀ t, Q t → Q (across M.1.val 1 t) := by
      rintro _ ⟨b, hb, rfl⟩
      exact ⟨_, hb.trans _ _ _ (.rel _ _ (.link b)), C.fl_link b⟩
    have q2 : ∀ t, Q t → Q (seam M t) := by
      rintro _ ⟨b, hb, rfl⟩
      exact ⟨_, hb.trans _ _ _ (.rel _ _ (.seam b)), C.fl_seam b⟩
    have h1 := P70.reachable_invariant (interfaceGraph M.1.val M.2) Q (fun a b hab => ?_) (SimpleGraph.ConnectedComponent.exact h)
    · change Q t; rw [h1]; exact ⟨a, .refl a, rfl⟩
    · have h2 : ∀ a, Q (across M.1.val 1 a) = Q a := fun a => propext
        ⟨fun h => by have := q1 _ h; rwa [P70.across_involutive] at this, q1 a⟩
      have h3 : ∀ a, Q (seam M a) = Q a := fun a => propext
        ⟨fun h => by have := q2 _ h; rwa [P70.seam_involutive] at this, q2 a⟩
      rcases hab.2 with (h | h) | (h | h)
      · rw [← h, h2]
      · rw [← h]; exact (h3 a).symm
      · rw [← h, h2]
      · rw [← h]; exact h3 b
  · rintro ⟨b, hb, rfl⟩
    induction hb with
    | rel a b h =>
      cases h with
      | seam => rw [← C.fl_seam]; exact P70.seam_component M _
      | link => rw [← C.fl_link]; exact comp_one M _
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h1 h2 => exact h2.trans h1

theorem comp_same (a b : KD D) : comp M (C.fl (.inl a)) = comp M (C.fl (.inl b)) ↔
    comp M' (C'.fl (.inl a)) = comp M' (C'.fl (.inl b)) := by
  have key : ∀ {n : ℕ+} {s : Bool} {M : Decorated n} {R I : Type} {G : RingData R I} (C : CutOn s M D G),
      comp M (C.fl (.inl a)) = comp M (C.fl (.inl b)) ↔ Relation.EqvGen (Nxt D) b a := fun C => by
    rw [C.comp_iff]
    exact ⟨fun ⟨c, h, h1⟩ => by rwa [Sum.inl.inj (C.fl_inj h1)], fun h => ⟨a, h, rfl⟩⟩
  rw [key C, key C']

theorem inn_ocb (a : KD D) : ocb s M (C.fl (.inl a)) = cD D a.1.1 := by
  have h := C.isFl_oc (C.fl_spec (.inl a))
  unfold Oc at h
  exact Bool.eq_iff_iff.2 h

/-- The numbers of flags of an interface inside, by the occupation in the coordinates of the colour. -/
theorem comp_card (a : KD D) (o : Bool) :
    (Finset.univ.filter fun t : Flag n => comp M t = comp M (C.fl (.inl a)) ∧ ocb s M t = o).card =
    (Finset.univ.filter fun t : Flag n' => comp M' t = comp M' (C'.fl (.inl a)) ∧ ocb s' M' t = o).card := by
  have key : ∀ {n : ℕ+} {s : Bool} {M : Decorated n} {R I : Type} {G : RingData R I} (C : CutOn s M D G),
      (Finset.univ.filter fun t : Flag n => comp M t = comp M (C.fl (.inl a)) ∧ ocb s M t = o).card =
      (Finset.univ.filter fun b : KD D => Relation.EqvGen (Nxt D) a b ∧ cD D b.1.1 = o).card := fun {n s M R I G} C => by
    symm
    refine Finset.card_bij (fun b _ => C.fl (.inl b)) ?_ ?_ ?_
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      exact ⟨(C.comp_iff a _).2 ⟨b, hb.1, rfl⟩, by rw [C.inn_ocb]; exact hb.2⟩
    · intro b _ b' _ h; exact Sum.inl.inj (C.fl_inj h)
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      obtain ⟨b, hb, rfl⟩ := (C.comp_iff a _).1 ht.1
      refine ⟨b, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hb, by rw [← C.inn_ocb]; exact ht.2⟩
  rw [key C, key C']

theorem perimeters (C' : CutOn false M' D G') (a : KD D) :
    (bluePerimeter M (comp M (C.fl (.inl a))), redPerimeter M (comp M (C.fl (.inl a)))) =
      if s then (redPerimeter M' (comp M' (C'.fl (.inl a))), bluePerimeter M' (comp M' (C'.fl (.inl a))))
      else (bluePerimeter M' (comp M' (C'.fl (.inl a))), redPerimeter M' (comp M' (C'.fl (.inl a)))) := by
  have h1 := C.comp_card C' a true
  have h2 := C.comp_card C' a false
  have f : ∀ {n : ℕ+} (M : Decorated n) (i : Interface M.1.val M.2),
      (Finset.univ.filter fun t : Flag n => comp M t = i ∧ ocb false M t = true) = Finset.univ.filter (fun t => comp M t = i ∧ t.1.1 ∈ M.2) ∧
      (Finset.univ.filter fun t : Flag n => comp M t = i ∧ ocb false M t = false) = Finset.univ.filter (fun t => comp M t = i ∧ t.1.1 ∉ M.2) := fun M i => by
    constructor <;> (apply Finset.filter_congr; intro t _; simp [ocb, Occ])
  have f' : ∀ {n : ℕ+} (M : Decorated n) (i : Interface M.1.val M.2),
      (Finset.univ.filter fun t : Flag n => comp M t = i ∧ ocb true M t = true) = Finset.univ.filter (fun t => comp M t = i ∧ t.1.1 ∉ M.2) ∧
      (Finset.univ.filter fun t : Flag n => comp M t = i ∧ ocb true M t = false) = Finset.univ.filter (fun t => comp M t = i ∧ t.1.1 ∈ M.2) := fun M i => by
    constructor <;> (apply Finset.filter_congr; intro t _; simp [ocb, Occ])
  rw [(f M' _).1] at h1
  rw [(f M' _).2] at h2
  cases s
  · rw [(f M _).1] at h1
    rw [(f M _).2] at h2
    unfold bluePerimeter redPerimeter
    exact Prod.ext (congrArg (· / 2) h1) (congrArg (· / 2) h2)
  · rw [(f' M _).1] at h1
    rw [(f' M _).2] at h2
    unfold bluePerimeter redPerimeter
    exact Prod.ext (congrArg (· / 2) h2) (congrArg (· / 2) h1)

theorem seg_iff {m : ℕ+} (N : Decorated m) (t : Flag m) (q : Triangle) : (∃ r, q = segmentPoint N.2 t r) ↔ P191.OnSegment N t q := by
  constructor
  · rintro ⟨r, rfl⟩; exact P191.onSegment_point N t r
  · intro h2
    refine on_segment N t _ ?_ ?_ <;> unfold P191.OnSegment at h2
    · unfold BlueP; split_ifs at h2 ⊢ <;> exact (h2 ▸ lt_irrefl _)
    · unfold RedP; split_ifs at h2 ⊢ <;> exact (h2 ▸ lt_irrefl _)

/-- The traces inside go to the traces inside. -/
theorem trace_image {H : FlagSphere M.1.val → ST1.Sphere} {pl : FlagSphere M'.1.val → ST1.Sphere}
    (h : ∀ a p, H ((sheet s M).inc (C.fl (.inl a)) p) = pl ((sheet s' M').inc (C'.fl (.inl a)) p)) (a : KD D) :
    H '' interfaceTrace M.1.val M.2 (comp M (C.fl (.inl a))) = pl '' interfaceTrace M'.1.val M'.2 (comp M' (C'.fl (.inl a))) := by
  have key : ∀ {n : ℕ+} {s : Bool} {M : Decorated n} {R I : Type} {G : RingData R I} (C : CutOn s M D G) (H : FlagSphere M.1.val → ST1.Sphere),
      H '' interfaceTrace M.1.val M.2 (comp M (C.fl (.inl a))) =
        {z | ∃ b p, Relation.EqvGen (Nxt D) a b ∧ ht (cD D b.1.1) p = 1/3 ∧ H ((sheet s M).inc (C.fl (.inl b)) p) = z} := fun {n s M R I G} C H => by
    ext z; constructor
    · rintro ⟨_, ⟨t, ht', r, rfl⟩, rfl⟩
      obtain ⟨b, hb, rfl⟩ := (C.comp_iff a _).1 ht'
      refine ⟨b, coi s M (C.fl (.inl b)) (segmentPoint M.2 (C.fl (.inl b)) r), hb, ?_, ?_⟩
      · rw [← C.inn_ocb, ← onSeg_co, co_coi]; exact P191.onSegment_point M _ r
      · exact congrArg (fun q => H (flagInclusion M.1.val (C.fl (.inl b)) q)) (co_coi s M _ _)
    · rintro ⟨b, p, hb, hp, rfl⟩
      rw [← C.inn_ocb, ← onSeg_co, ← seg_iff] at hp
      obtain ⟨r, hr⟩ := hp
      exact ⟨_, ⟨C.fl (.inl b), (C.comp_iff a _).2 ⟨b, hb, rfl⟩, r, congrArg (flagInclusion M.1.val _) hr⟩, rfl⟩
  rw [key C H, key C' pl]
  ext z
  simp only [mem_ofPred_eq, h]

end CutOn
end CriticalFK.P486
