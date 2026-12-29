import CriticalFK.P490Child
import CriticalFK.P490Escape
import CriticalFK.P70FlagHausdorff
import CriticalFK.ST1MarkWitness

/-! P490: the map from the inside of a piece in its own capped sphere to the capped sphere of the disk. -/
noncomputable section
open Set Topology
open scoped Classical
namespace CriticalFK.P490
open ST1 S03 I01 S48 P84

variable {D : S08.Filling} {J : JoinedDisk D.1 D.2} {P : Piece D} {J' : JoinedDisk P.filling.1 P.filling.2}

/-- The points on no ring flag. -/
def inner (J : JoinedDisk D.1 D.2) : Set (Cap J) := {v | ∀ t p, spot J t p = v → ¬ Ring J t}

/-- `y` is the point `v` of the piece, seen in the disk. -/
def Rel (J : JoinedDisk D.1 D.2) (P : Piece D) (J' : JoinedDisk P.filling.1 P.filling.2) (v : Cap J') (y : Cap J) : Prop :=
  ∃ t t' p, SameFlag J P J' t t' ∧ spot J' t p = v ∧ spot J t' (samePoint t t' p) = y

theorem spot_closed (t : Flag (ST4.size J.index)) : IsClosed (range (spot J t)) := by
  have := P70.flagSphere_t2 (mp J).1.val
  exact (isCompact_range (inclusion_continuous (mp J).1.val t)).isClosed

theorem inner_open : IsOpen (inner J) := by
  have e : inner J = (⋃ t ∈ {t | Ring J t}, range (spot J t))ᶜ := by
    ext v
    simp only [inner, mem_ofPred_eq, mem_compl_iff, mem_iUnion, mem_range, not_exists]
    exact ⟨fun h t ht p hp => h t p hp ht, fun h t p hp ht => h t ht p hp⟩
  rw [e, isOpen_compl_iff]
  exact (toFinite _).isClosed_biUnion fun t _ => spot_closed t

theorem glue_seam {n : ℕ+} (M : Decorated n) (t : Flag n) {q : Triangle} (h1 : Occ M t → barycentric q 0 = 0)
    (h2 : ¬ Occ M t → barycentric q 2 = 0) : pt M (seam M t) q = pt M t q := by
  unfold seam
  by_cases h : t.1.1 ∈ M.2
  · rw [ite_eq_left h]; exact glue_eq M t 0 (h1 h)
  · rw [ite_eq_right h]; exact glue_eq M t 2 (h2 h)

theorem glue_other {n : ℕ+} (M : Decorated n) (t : Flag n) {q : Triangle} (h1 : Occ M t → barycentric q 2 = 0)
    (h2 : ¬ Occ M t → barycentric q 0 = 0) : pt M (P70.otherSeam M t) q = pt M t q := by
  unfold P70.otherSeam
  by_cases h : t.1.1 ∈ M.2
  · rw [ite_eq_left h]; exact glue_eq M t 2 (h1 h)
  · rw [ite_eq_right h]; exact glue_eq M t 0 (h2 h)

theorem same_not {m n : ℕ+} {t u : Flag m} {t' u' : Flag n} (h : u.2 = !t.2) (h' : u'.2 = !t'.2) (p : Triangle) :
    samePoint u u' p = samePoint t t' p := by
  unfold samePoint; rw [h, h']
  cases t.2 <;> cases t'.2 <;> rfl

theorem same_bary {m n : ℕ+} (M : Decorated m) (N : Decorated n) {t : Flag m} {t' : Flag n}
    (h : P70.firstFlag M t ↔ P70.firstFlag N t') (p : Triangle) :
    (barycentric (samePoint t t' p) 1 = 0 ↔ barycentric p 1 = 0) ∧
    ((Occ M t ↔ Occ N t') ∧
      (barycentric (samePoint t t' p) 0 = 0 ↔ barycentric p 0 = 0) ∧
      (barycentric (samePoint t t' p) 2 = 0 ↔ barycentric p 2 = 0) ∨
      (Occ M t ↔ ¬ Occ N t') ∧
      (barycentric (samePoint t t' p) 0 = 0 ↔ barycentric p 2 = 0) ∧
      (barycentric (samePoint t t' p) 2 = 0 ↔ barycentric p 0 = 0)) := by
  rw [first_iff, first_iff] at h
  unfold samePoint
  by_cases hb : t.2 = t'.2
  · rw [ite_eq_left hb]
    refine ⟨Iff.rfl, .inl ⟨?_, Iff.rfl, Iff.rfl⟩⟩
    rw [hb] at h
    unfold Occ
    cases h1 : t'.2 <;> simp only [h1, true_iff, Bool.true_eq_false, false_iff] at h <;> tauto
  · rw [ite_eq_right hb]
    have he := swapCorners_edges p
    refine ⟨he.1, .inr ⟨?_, he.2.2, he.2.1⟩⟩
    unfold Occ
    cases h1 : t.2 <;> cases h2 : t'.2 <;> (simp_all; try tauto)

variable (hJ : J.Exact) (hJ' : J'.Exact) (hP : Sub D P)
include hJ hJ' hP

/-- One gluing of the piece is a gluing of the disk. -/
theorem rel_step {t : Flag (ST4.size J'.index)} {t' : Flag (ST4.size J.index)} (h : SameFlag J P J' t t') {i : Fin 3}
    {p : Triangle} (hp : barycentric p i = 0) (hn : ¬ Ring J' (across (mp J').1.val i t)) :
    ∃ u', SameFlag J P J' (across (mp J').1.val i t) u' ∧
      spot J u' (samePoint (across (mp J').1.val i t) u' p) = spot J t' (samePoint t t' p) := by
  obtain ⟨h1, h2⟩ := same_seam hJ hJ' hP h
  obtain ⟨b1, b2⟩ := same_bary (mp J') (mp J) h1 p
  have hseam : (Occ (mp J') t → barycentric p 0 = 0) → (¬ Occ (mp J') t → barycentric p 2 = 0) →
      ∃ u', SameFlag J P J' (seam (mp J') t) u' ∧ spot J u' (samePoint (seam (mp J') t) u' p) = spot J t' (samePoint t t' p) := by
    intro h3 h4
    refine ⟨_, h2, ?_⟩
    rw [same_not (P70.seam_bit _ _) (P70.seam_bit _ _)]
    refine glue_seam (mp J) t' (fun h5 => ?_) fun h5 => ?_ <;> rcases b2 with ⟨b2, b3, b4⟩ | ⟨b2, b3, b4⟩
    · rw [b3]; exact h3 (b2.2 h5)
    · rw [b3]; exact h4 fun h6 => b2.1 h6 h5
    · rw [b4]; exact h4 fun h6 => h5 (b2.1 h6)
    · rw [b4]; exact h3 (b2.2 h5)
  have hother : across (mp J').1.val i t = P70.otherSeam (mp J') t → (Occ (mp J') t → barycentric p 2 = 0) →
      (¬ Occ (mp J') t → barycentric p 0 = 0) → ∃ u', SameFlag J P J' (P70.otherSeam (mp J') t) u' ∧
        spot J u' (samePoint (P70.otherSeam (mp J') t) u' p) = spot J t' (samePoint t t' p) := by
    intro h0 h3 h4
    rw [h0] at hn
    refine ⟨_, same_other hJ hJ' hP h hn, ?_⟩
    rw [same_not (P70.otherSeam_bit _ _) (P70.otherSeam_bit _ _)]
    refine glue_other (mp J) t' (fun h5 => ?_) fun h5 => ?_ <;> rcases b2 with ⟨b2, b3, b4⟩ | ⟨b2, b3, b4⟩
    · rw [b4]; exact h3 (b2.2 h5)
    · rw [b4]; exact h4 fun h6 => b2.1 h6 h5
    · rw [b3]; exact h4 fun h6 => h5 (b2.1 h6)
    · rw [b3]; exact h3 (b2.2 h5)
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  · by_cases ho : Occ (mp J') t
    · have e : across (mp J').1.val 0 t = seam (mp J') t := by unfold seam; rw [ite_eq_left ho]
      rw [e]; exact hseam (fun _ => hp) fun h => (h ho).elim
    · have e : across (mp J').1.val 0 t = P70.otherSeam (mp J') t := by unfold P70.otherSeam; rw [ite_eq_right ho]
      have := hother e (fun h => (ho h).elim) fun _ => hp
      rwa [← e] at this
  · refine ⟨_, same_one hJ hJ' hP h, ?_⟩
    rw [same_not (P70.across_bit _ _ _) (P70.across_bit _ _ _)]
    exact glue_eq (mp J) t' 1 (b1.mpr hp)
  · by_cases ho : Occ (mp J') t
    · have e : across (mp J').1.val 2 t = P70.otherSeam (mp J') t := by unfold P70.otherSeam; rw [ite_eq_left ho]
      have := hother e (fun _ => hp) fun h => (h ho).elim
      rwa [← e] at this
    · have e : across (mp J').1.val 2 t = seam (mp J') t := by unfold seam; rw [ite_eq_right ho]
      rw [e]; exact hseam (fun h => (ho h).elim) fun _ => hp

theorem rel_unique {v : Cap J'} (hv : v ∈ inner J') {y y' : Cap J} (h : Rel J P J' v y) (h' : Rel J P J' v y') : y = y' := by
  obtain ⟨t, t', p, h1, h2, h3⟩ := h
  obtain ⟨u, u', q, h4, h5, h6⟩ := h'
  have key := glue_lift (mp J') (Q := fun x => spot J' x.1 x.2 = v ∧ ∃ t', SameFlag J P J' x.1 t' ∧
    spot J t' (samePoint x.1 t' x.2) = y) (fun t p i hp ⟨h7, t', h8, h9⟩ => by
      have h10 : spot J' (across (mp J').1.val i t) p = v := (glue_eq (mp J') t i hp).trans h7
      obtain ⟨u', h11, h12⟩ := rel_step hJ hJ' hP h8 hp (hv _ _ h10)
      exact ⟨h10, u', h11, h12.trans h9⟩) (Quotient.exact (h2.trans h5.symm) : Relation.EqvGen _ (t, p) (u, q))
  obtain ⟨-, w, h7, h8⟩ := key.mp ⟨h2, t', h1, h3⟩
  obtain rfl := same_unique h4 h7
  exact h8.symm.trans h6

omit hJ hJ' hP

def iota (J : JoinedDisk D.1 D.2) (P : Piece D) (J' : JoinedDisk P.filling.1 P.filling.2) (v : Cap J') : Cap J :=
  if h : ∃ y, Rel J P J' v y then h.choose else redPoint J

include hJ hJ' hP

theorem iota_eq {v : Cap J'} (hv : v ∈ inner J') {y : Cap J} (h : Rel J P J' v y) : iota J P J' v = y := by
  have h1 : ∃ y, Rel J P J' v y := ⟨y, h⟩
  unfold iota; rw [dite_eq_left h1]
  exact rel_unique hJ hJ' hP hv h1.choose_spec h

omit hJ hP in
theorem inner_side : inner J' ⊆ capSide J' := by
  intro v
  induction v using Quotient.inductionOn with | _ x =>
  exact fun hv => (mem_capSide hJ' x.1 x.2).2 fun h => (hv _ _ rfl h).elim

theorem rel_exists {v : Cap J'} (hv : v ∈ inner J') : ∃ y, Rel J P J' v y := by
  induction v using Quotient.inductionOn with | _ x =>
  obtain ⟨t', ht⟩ := exists_same hJ hJ' hP (hv x.1 x.2 rfl)
  exact ⟨_, x.1, t', x.2, ht, rfl, rfl⟩

omit hJ hJ' hP in
theorem swap_continuous : Continuous swapCorners := swapCorners_continuous

theorem iota_continuous : ContinuousOn (iota J P J') (inner J') := by
  have hq := isQuotientMap_quotient_mk' (s := Relation.EqvGen.setoid (FlagGluing (mp J').1.val))
  refine (hq.continuousOn_isOpen_iff inner_open).2 (continuousOn_prod_of_discrete_left.2 fun t => ?_)
  by_cases ht : Ring J' t
  · intro p hp; exact (hp t p rfl ht).elim
  obtain ⟨t', h⟩ := exists_same hJ hJ' hP ht
  have hc : Continuous fun p => spot J t' (samePoint t t' p) := by
    refine (inclusion_continuous (mp J).1.val t').comp ?_
    unfold samePoint; split_ifs
    · exact continuous_id
    · exact swap_continuous
  exact hc.continuousOn.congr fun p hp => iota_eq hJ hJ' hP hp ⟨t, t', p, h, rfl, rfl⟩

omit hJ' hP in
theorem rel_side {v : Cap J'} {y : Cap J} (h : Rel J P J' v y) : y ∈ capSide J := by
  obtain ⟨t, t', p, ⟨a, -, h1⟩, -, h2⟩ := h
  rw [← h2]; exact spot_side hJ h1 _

/-- **A path inside of the piece is a path in the disk.** -/
theorem rel_joined {K : Set (Cap J')} (hK : K ⊆ inner J') {v v' : Cap J'} (h : JoinedIn K v v') {y y' : Cap J}
    (hy : Rel J P J' v y) (hy' : Rel J P J' v' y') : JoinedIn {y | ∃ v ∈ K, Rel J P J' v y} y y' := by
  have h1 := h.map ((iota_continuous hJ hJ' hP).mono hK)
  rw [iota_eq hJ hJ' hP (hK h.source_mem) hy, iota_eq hJ hJ' hP (hK h.target_mem) hy'] at h1
  refine h1.mono ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨z, hz⟩ := rel_exists hJ hJ' hP (hK hx)
  exact ⟨x, hx, by rw [iota_eq hJ hJ' hP (hK hx) hz]; exact hz⟩

end CriticalFK.P490
