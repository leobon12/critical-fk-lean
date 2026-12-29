import CriticalFK.P1742Compare
import CriticalFK.P1487Rim

/-! P1490, first part: one disk embedded in two spheres. Two flags are twins (`Near`) if they lie in the
same place at the same uncrossed dart of the disk; twins carry the same points of the two cells. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1490
open ST1 S03 I01 P490

section Pair
variable {m n : ℕ+} {M : Decorated m} {N : Decorated n} {F : S08.Filling}

/-- One disk in two spheres, with the same corners. -/
structure Pair (F : S08.Filling) (u : DiskDart F.2 → TutteSide M) (v : DiskDart F.2 → TutteSide N)
    (s : Flag m) (s' : Flag n) (b : Bool) : Prop where
  left : P506.DiskGeometry (⟨F, u, s, b⟩ : EmbeddedDisk M)
  right : P506.DiskGeometry (⟨F, v, s', b⟩ : EmbeddedDisk N)
  corner : ∀ a c, sideOrigin M (u a) = sideOrigin M (u c) ↔ sideOrigin N (v a) = sideOrigin N (v c)
  pos : 0 < F.1

variable {u : DiskDart F.2 → TutteSide M} {v : DiskDart F.2 → TutteSide N} {s : Flag m} {s' : Flag n} {b : Bool}

theorem Pair.symm (h : Pair F u v s s' b) : Pair F v u s' s b :=
  ⟨h.right, h.left, fun a c => (h.corner a c).symm, h.pos⟩

theorem Pair.color (h : Pair F u v s s' b) (a : DiskDart F.2) :
    P70.sideColor M (u a) = P70.sideColor N (v a) := by
  have P := P1284.geometry_placed h.left
  have Q := P1284.geometry_placed h.right
  have fl : ∀ a, P70.sideColor M (u a) = P70.sideColor N (v a) →
      P70.sideColor M (u (diskFlip F.2 a)) = P70.sideColor N (v (diskFlip F.2 a)) := by
    intro a ha
    have e1 : u (diskFlip F.2 a) = tutteFlip M (u a) := P.flip a
    have e2 : v (diskFlip F.2 a) = tutteFlip N (v a) := Q.flip a
    have c1 := P70.sideColor_flip M (u a)
    have c2 := P70.sideColor_flip N (v a)
    have c3 : (∃ t, u a = .inl t) ↔ ∃ t, v a = .inl t := (P.cross a).symm.trans (Q.cross a)
    rw [e1, e2]
    rw [c3, ← c2, ha] at c1
    revert c1
    generalize P70.sideColor M (tutteFlip M (u a)) = x
    generalize P70.sideColor N (tutteFlip N (v a)) = y
    generalize P70.sideColor N (v a) = z
    cases x <;> cases y <;> cases z <;> simp
  refine P487.connected F.2 (S := fun a => P70.sideColor M (u a) = P70.sideColor N (v a))
    (fun a ha => ?_) (fun a ha => ?_) (fun a ha => fl a ha) a
  · exact (P.rim a ⟨0, ha⟩).trans (Q.rim a ⟨0, ha⟩).symm
  · have c1 : P70.sideColor M (u (diskNext F.2 (diskFlip F.2 (diskFlip F.2 a)))) =
        P70.sideColor M (u (diskFlip F.2 a)) := P.color (diskFlip F.2 a)
    have c2 : P70.sideColor N (v (diskNext F.2 (diskFlip F.2 (diskFlip F.2 a)))) =
        P70.sideColor N (v (diskFlip F.2 a)) := Q.color (diskFlip F.2 a)
    rw [P490.flip_flip] at c1 c2
    exact c1.trans ((fl a ha).trans c2.symm)

/-- Twins: the same flag at the same uncrossed dart. -/
def Near (u : DiskDart F.2 → TutteSide M) (v : DiskDart F.2 → TutteSide N) (t : Flag m) (t' : Flag n) : Prop :=
  ∃ c q q', u c = .inr q ∧ v c = .inr q' ∧ ((t = triangleFlag M q ∧ t' = triangleFlag N q') ∨
    (t = seam M (triangleFlag M q) ∧ t' = seam N (triangleFlag N q')))

theorem Near.symm {t : Flag m} {t' : Flag n} (h : Near u v t t') : Near v u t' t := by
  obtain ⟨c, q, q', h1, h2, h3⟩ := h
  exact ⟨c, q', q, h2, h1, h3.imp And.symm And.symm⟩

theorem Near.seam {t : Flag m} {t' : Flag n} (h : Near u v t t') : Near u v (seam M t) (seam N t') := by
  obtain ⟨c, q, q', h1, h2, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact ⟨c, q, q', h1, h2, .inr ⟨rfl, rfl⟩⟩
  · exact ⟨c, q, q', h1, h2, .inl ⟨P70.seam_involutive M _, P70.seam_involutive N _⟩⟩

theorem other_flag (M : Decorated m) (q : TutteTriangle M) :
    P70.otherSeam M (seam M (triangleFlag M q)) = triangleFlag M (triangleOf M (P70.otherSeam M (triangleFlag M q))) ∧
      P70.otherSeam M (triangleFlag M q) =
        seam M (triangleFlag M (triangleOf M (P70.otherSeam M (triangleFlag M q)))) := by
  constructor
  · rw [P70.triangleFlag_otherSeam, P70.otherSeam_seam]
  · rw [P70.triangleFlag_otherSeam, ← P70.seam_otherSeam, P70.seam_involutive M]

theorem Pair.other (h : Pair F u v s s' b) {t : Flag m} {t' : Flag n} (ht : Near u v t t') :
    Near u v (P70.otherSeam M t) (P70.otherSeam N t') := by
  obtain ⟨c, q, q', h1, h2, h3⟩ := ht
  have e1 : u (diskFlip F.2 c) = tutteFlip M (u c) := h.left.flip c
  have e2 : v (diskFlip F.2 c) = tutteFlip N (v c) := h.right.flip c
  rw [h1] at e1; rw [h2] at e2
  refine ⟨diskFlip F.2 c, _, _, e1, e2, ?_⟩
  rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inr ⟨(other_flag M q).2, (other_flag N q').2⟩
  · exact .inl ⟨(other_flag M q).1, (other_flag N q').1⟩

/-- Twins have the same colour and the same kind of edge. -/
theorem Pair.kind (h : Pair F u v s s' b) {t : Flag m} {t' : Flag n} (ht : Near u v t t') :
    t.2 = t'.2 ∧ (t.1.1 ∈ M.2 ↔ t'.1.1 ∈ N.2) := by
  obtain ⟨c, q, q', h1, h2, h3⟩ := ht
  have hc := h.color c
  rw [h1, h2] at hc
  have hb : (triangleFlag M q).2 = (triangleFlag N q').2 := by simpa [P70.sideColor] using hc
  have ho : (triangleFlag M q).1.1 ∈ M.2 ↔ (triangleFlag N q').1.1 ∈ N.2 := by
    have a1 := (first_iff M _).1 (P70.triangleFlag_first M q)
    have a2 := (first_iff N _).1 (P70.triangleFlag_first N q')
    rw [← a1, ← a2, hb]
  rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hb, ho⟩
  · rw [P70.seam_bit, P70.seam_bit, P70.seam_edge, P70.seam_edge, hb]; exact ⟨rfl, ho⟩

theorem across_kind (M : Decorated m) (t : Flag m) {i : Fin 3} (hi : i ≠ 1) :
    across M.1.val i t = if (t.1.1 ∈ M.2 ↔ i = 0) then seam M t else P70.otherSeam M t := by
  unfold seam P70.otherSeam
  fin_cases i
  · by_cases h : t.1.1 ∈ M.2 <;> simp [h]
  · exact absurd rfl hi
  · by_cases h : t.1.1 ∈ M.2 <;> simp [h]

theorem Pair.across (h : Pair F u v s s' b) {t : Flag m} {t' : Flag n} (ht : Near u v t t') {i : Fin 3}
    (hi : i ≠ 1) : Near u v (across M.1.val i t) (across N.1.val i t') := by
  rw [across_kind M t hi, across_kind N t' hi]
  have := (h.kind ht).2
  by_cases h1 : t.1.1 ∈ M.2 ↔ i = 0
  · rw [ite_eq_left h1, ite_eq_left (this.symm.trans h1)]; exact ht.seam
  · rw [ite_eq_right h1, ite_eq_right (fun h2 => h1 (this.trans h2))]; exact h.other ht

theorem Pair.unique (h : Pair F u v s s' b) {t : Flag m} {t₁ t₂ : Flag n} (h1 : Near u v t t₁)
    (h2 : Near u v t t₂) : t₁ = t₂ := by
  obtain ⟨c, q, q', a1, a2, a3⟩ := h1
  obtain ⟨d, r, r', b1, b2, b3⟩ := h2
  have e1 : triangleOf M t = q := by
    rcases a3 with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact P70.triangleOf_triangleFlag M q
    · exact (P70.triangleOf_seam M _).trans (P70.triangleOf_triangleFlag M q)
  have e2 : triangleOf M t = r := by
    rcases b3 with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact P70.triangleOf_triangleFlag M r
    · exact (P70.triangleOf_seam M _).trans (P70.triangleOf_triangleFlag M r)
  obtain rfl : q = r := e1.symm.trans e2
  obtain rfl : c = d := h.left.injective (a1.trans b1.symm)
  obtain rfl : q' = r' := Sum.inr.inj (a2.symm.trans b2)
  rcases a3 with ⟨a3, rfl⟩ | ⟨a3, rfl⟩ <;> rcases b3 with ⟨b3, rfl⟩ | ⟨b3, rfl⟩
  · rfl
  · exact absurd (b3.symm.trans a3) (P70.seam_ne M _)
  · exact absurd (a3.symm.trans b3) (P70.seam_ne M _)
  · rfl

theorem Pair.twin (h : Pair F u v s s' b) {a : DiskDart F.2} {t : Flag m} (ha : u a = .inl t) :
    ∃ t', v a = .inl t' ∧ Near u v t t' := by
  have hx := (h.left.crossed a).2 ⟨t, ha⟩
  obtain ⟨t', ha'⟩ := (h.right.crossed a).1 hx
  have ha' : v a = .inl t' := ha'
  have hs : ¬ Slot F.2 a := fun hs => hs.uncrossed hx
  have hs1 : ¬ Slot F.2 (diskNext F.2 a) := fun h => hs (slot_of_next h)
  have n1 : ∀ c, ¬ Slot F.2 c → u (diskNext F.2 c) = tutteNext M (u c) := fun c hc =>
    h.left.next c ((P1284.not_slot_iff c).1 hc)
  have n2 : ∀ c, ¬ Slot F.2 c → v (diskNext F.2 c) = tutteNext N (v c) := fun c hc =>
    h.right.next c ((P1284.not_slot_iff c).1 hc)
  have hc : (∃ w, u (diskNext F.2 a) = .inl w) ↔ ∃ w, v (diskNext F.2 a) = .inl w :=
    (h.left.crossed _).symm.trans (h.right.crossed _)
  have e1 := n1 a hs
  have e2 := n2 a hs
  rw [ha] at e1; rw [ha'] at e2
  refine ⟨t', ha', ?_⟩
  by_cases f : P70.firstFlag M t
  · have f' : P70.firstFlag N t' := by
      by_contra f'
      rw [P70.tutteNext_second N t' f'] at e2
      rw [P70.tutteNext_first M t f] at e1
      obtain ⟨w, hw⟩ := hc.1 ⟨_, e1⟩
      rw [e2] at hw; cases hw
    rw [P70.tutteNext_first M t f] at e1
    rw [P70.tutteNext_first N t' f'] at e2
    have e3 := n1 _ hs1
    have e4 := n2 _ hs1
    rw [e1, P70.tutteNext_second M _ (by simpa only [P70.firstFlag_seam, not_not] using f), P70.triangleOf_seam] at e3
    rw [e2, P70.tutteNext_second N _ (by simpa only [P70.firstFlag_seam, not_not] using f'), P70.triangleOf_seam] at e4
    exact ⟨_, _, _, e3, e4, .inl ⟨(P70.triangleFlag_of_first M t f).symm, (P70.triangleFlag_of_first N t' f').symm⟩⟩
  · have f' : ¬ P70.firstFlag N t' := by
      intro f'
      rw [P70.tutteNext_first N t' f'] at e2
      rw [P70.tutteNext_second M t f] at e1
      obtain ⟨w, hw⟩ := hc.2 ⟨_, e2⟩
      rw [e1] at hw; cases hw
    rw [P70.tutteNext_second M t f] at e1
    rw [P70.tutteNext_second N t' f'] at e2
    refine ⟨_, _, _, e1, e2, .inr ⟨?_, ?_⟩⟩
    · rw [P70.triangleFlag_of_second M t f, P70.seam_involutive M]
    · rw [P70.triangleFlag_of_second N t' f', P70.seam_involutive N]

theorem Pair.dart (h : Pair F u v s s' b) {a : DiskDart F.2} {t : Flag m} {t' : Flag n} (ha : u a = .inl t)
    (ht : Near u v t t') : v a = .inl t' := by
  obtain ⟨w, h1, h2⟩ := h.twin ha
  rw [h1, h.unique h2 ht]

/-- Corner of the base index: the side opposite to it is the base. -/
def baseAt (M : Decorated m) (t : Flag m) : Fin 3 := if t.1.1 ∈ M.2 then 2 else 0

/-- The flag is inside, or the point lies on the base. -/
def Adm (u : DiskDart F.2 → TutteSide M) (t : Flag m) (p : Triangle) : Prop :=
  (∃ a, u a = .inl t) ∨ barycentric p (baseAt M t) = 0

theorem Pair.base (h : Pair F u v s s' b) {t : Flag m} {t' : Flag n} (ht : Near u v t t') :
    baseAt M t = baseAt N t' := by
  unfold baseAt; simp only [(h.kind ht).2]

theorem Pair.adm (h : Pair F u v s s' b) {t : Flag m} {t' : Flag n} (ht : Near u v t t') (p : Triangle) :
    Adm u t p ↔ Adm v t' p := by
  unfold Adm
  rw [h.base ht]
  exact or_congr ⟨fun ⟨a, ha⟩ => ⟨a, h.dart ha ht⟩, fun ⟨a, ha⟩ => ⟨a, h.symm.dart ha ht.symm⟩⟩ Iff.rfl

theorem base_seam (M : Decorated m) (t : Flag m) : baseAt M (seam M t) = baseAt M t := by
  unfold baseAt; rw [P70.seam_edge]

/-- Admissible corners are corners of darts of the disk. -/
theorem Pair.corner_dart (h : Pair F u v s s' b) {t : Flag m} {t' : Flag n} (ht : Near u v t t') {i : Fin 3}
    (hi : i ≠ 1) (ha : Adm u t (triangleCorner i)) :
    ∃ a, sideOrigin M (u a) = pt M t (triangleCorner i) ∧ sideOrigin N (v a) = pt N t' (triangleCorner i) := by
  have hf : ∀ a, u (diskFlip F.2 a) = tutteFlip M (u a) := h.left.flip
  have hf' : ∀ a, v (diskFlip F.2 a) = tutteFlip N (v a) := h.right.flip
  have hk := h.kind ht
  have two : ∀ b : Bool, i = cr b ∨ i = cr (!b) := by
    intro b; fin_cases i <;> cases b <;> simp [cr] at hi ⊢
  rcases ha with ⟨a, ha⟩ | hz
  · have ha' := h.dart ha ht
    rcases two t.2 with rfl | rfl
    · exact ⟨a, by rw [ha]; rfl, by rw [ha', origin_inl, hk.1]⟩
    · refine ⟨diskFlip F.2 a, by rw [hf, ha, flip_origin], by rw [hf', ha', flip_origin, hk.1]⟩
  · rw [bary_corner] at hz
    have hne : i ≠ baseAt M t := by rintro rfl; simp at hz
    obtain ⟨c, q, q', h1, h2, h3⟩ := ht
    have hc := h.color c
    rw [h1, h2] at hc
    have hb : (triangleFlag M q).2 = (triangleFlag N q').2 := by simpa [P70.sideColor] using hc
    have hiq : i = cr (triangleFlag M q).2 := by
      have hbt : baseAt M t = baseAt M (triangleFlag M q) := by
        rcases h3 with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · rfl
        · exact base_seam M _
      rw [hbt] at hne
      have a1 := (first_iff M _).1 (P70.triangleFlag_first M q)
      unfold baseAt at hne
      revert hne a1
      generalize (triangleFlag M q).2 = b
      by_cases ho : (triangleFlag M q).1.1 ∈ M.2 <;> fin_cases i <;> cases b <;> simp [cr, ho] at hi ⊢
    rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨diskFlip F.2 c, ?_, ?_⟩
      · rw [hf, h1, ← origin_end, hiq]; rfl
      · rw [hf', h2, ← origin_end, hiq, hb]; rfl
    · refine ⟨c, ?_, ?_⟩
      · rw [h1, hiq]; rfl
      · rw [h2, hiq, hb]; rfl

theorem corner_or (p : Triangle) (h : barycentric p 1 = 0) :
    p = triangleCorner 0 ∨ p = triangleCorner 2 ∨ (barycentric p 0 ≠ 0 ∧ barycentric p 2 ≠ 0) := by
  have h1 : p.val.1 = 0 := h
  by_cases h0 : barycentric p 0 = 0
  · right; left
    have h0 : 1 - p.val.1 - p.val.2 = 0 := h0
    apply Subtype.ext; apply Prod.ext
    · simp [triangleCorner, h1]
    · simp only [triangleCorner]; norm_num; linarith
  · by_cases h2 : barycentric p 2 = 0
    · left
      have h2 : p.val.2 = 0 := h2
      apply Subtype.ext; apply Prod.ext
      · simp [triangleCorner, h1]
      · simp [triangleCorner, h2]
    · exact .inr (.inr ⟨h0, h2⟩)

/-- Along the edge: twins are kept as long as the line from vertex to face centre is not crossed. -/
theorem Pair.walk (h : Pair F u v s s' b) {t w : Flag m} {t' : Flag n} {p q : Triangle} (ht : Near u v t t')
    (hp : barycentric p 1 ≠ 0) (he : pt M t p = pt M w q) :
    ∃ w', Near u v w w' ∧ pt N w' p = pt N t' p := by
  have key := P84.glue_lift M (Q := fun x => x.2 = p → ∃ w', Near u v x.1 w' ∧ pt N w' p = pt N t' p)
    (fun w r i hi hQ hr => by
      obtain ⟨w', h1, h2⟩ := hQ hr
      have hr : r = p := hr
      subst hr
      have h3 : i ≠ 1 := by rintro rfl; exact hp hi
      exact ⟨_, h.across h1 h3, (glue_eq N w' i hi).trans h2⟩) (Quotient.exact he)
  exact key.mp (fun _ => ⟨t', ht, rfl⟩) (P1742.share_bary M he).symm

/-- **Twins carry the same points.** -/
theorem Pair.move (h : Pair F u v s s' b) {t w : Flag m} {t' w' : Flag n} {p q : Triangle} (ht : Near u v t t')
    (hw : Near u v w w') (ha : Adm u t p) (hb : Adm u w q) (he : pt M t p = pt M w q) :
    pt N t' p = pt N w' q := by
  obtain rfl := P1742.share_bary M he
  have hcor : ∀ i : Fin 3, i ≠ 1 → p = triangleCorner i → pt N t' p = pt N w' p := by
    rintro i hi rfl
    obtain ⟨a, a1, a2⟩ := h.corner_dart ht hi ha
    obtain ⟨c, c1, c2⟩ := h.corner_dart hw hi hb
    rw [← a2, ← c2]
    exact (h.corner a c).1 (a1.trans (he.trans c1.symm))
  by_cases hp : barycentric p 1 = 0
  · rcases corner_or p hp with h1 | h1 | ⟨h0, h2⟩
    · exact hcor 0 (by decide) h1
    · exact hcor 2 (by decide) h1
    · have hin : ∃ a, u a = .inl t := by
        refine ha.resolve_right ?_
        unfold baseAt; split_ifs
        · exact h2
        · exact h0
      obtain ⟨a, hin⟩ := hin
      have key := P84.glue_lift M
        (Q := fun x => x.2 = p → ∃ c x', u c = .inl x.1 ∧ v c = .inl x' ∧ pt N x' p = pt N t' p)
        (fun x r i hi hQ hr => by
          obtain ⟨c, x', h1, h2', h3⟩ := hQ hr
          have hr : r = p := hr
          subst hr
          obtain rfl : i = 1 := by
            fin_cases i
            · exact absurd hi h0
            · rfl
            · exact absurd hi h2
          exact ⟨diskFlip F.2 c, _, (h.left.flip c).trans (by change tutteFlip M (u c) = _; rw [h1]; rfl),
            (h.right.flip c).trans (by change tutteFlip N (v c) = _; rw [h2']; rfl),
            (glue_eq N x' 1 hi).trans h3⟩) (Quotient.exact he)
      obtain ⟨c, x', c1, c2, c3⟩ := key.mp (fun _ => ⟨a, t', hin, h.dart hin ht, rfl⟩) rfl
      have := h.dart c1 hw
      rw [c2] at this
      cases this
      exact c3.symm
  · obtain ⟨x', h1, h2⟩ := h.walk ht hp he
    rw [← h.unique h1 hw]; exact h2.symm

end Pair
end CriticalFK.P1490
