import CriticalFK.P1490Map

/-! P1490, third part: primal edges against the cell of a disk, in both spheres. -/
noncomputable section
open Set Topology
open scoped Classical
namespace CriticalFK.P1490
open ST1 S03 I01 P490 P579

section One
variable {n : ℕ+} {N : Decorated n} {E : EmbeddedDisk N}

/-- A base whose edge has not the colour of the rim is inside. -/
theorem inside_of (h : P506.DiskGeometry E) {c} {q : TutteTriangle N} (hc : E.dart c = .inr q)
    (hk : (triangleFlag N q).1.1 ∈ N.2 ↔ E.blue = false) : P874.Has E (triangleFlag N q) := by
  refine P1487.inner_base h hc fun hs => ?_
  have h1 := P1284.geometry_rim h hs
  rw [hc] at h1
  have h2 := (first_iff N _).1 (P70.triangleFlag_first N q)
  have h1 : (!(triangleFlag N q).2) = E.blue := h1
  rw [← h2, ← h1] at hk
  revert hk
  cases (triangleFlag N q).2 <;> simp

theorem has_flip (h : P506.DiskGeometry E) {t : Flag n} (ht : P874.Has E t) : P874.Has E (across N.1.val 1 t) := by
  obtain ⟨a, ha⟩ := ht
  exact ⟨_, (h.flip a).trans (by rw [ha]; rfl)⟩

theorem has_seam (h : P506.DiskGeometry E) {t : Flag n} (ht : P874.Has E t) : P874.Has E (seam N t) :=
  P1487.tri_has h (P70.triangleOf_seam N t).symm ht

/-- The base of a flag and the two ends of a slot. -/
theorem slot_ends (h : P506.DiskGeometry E) {c} (hc : Slot E.filling.2 c) :
    (∃ a, Slot E.filling.2 a ∧ sideOrigin N (E.dart a) = sideOrigin N (E.dart c)) ∧
      ∃ a, Slot E.filling.2 a ∧ sideOrigin N (E.dart a) = sideOrigin N (E.dart (diskFlip E.filling.2 c)) := by
  refine ⟨⟨c, hc, rfl⟩, _, hc.next, ?_⟩
  have := h.turn (diskFlip E.filling.2 c)
  rwa [P490.flip_flip] at this

theorem blue_end (h : P506.DiskGeometry E) {c} {q : TutteTriangle N} (hc : E.dart c = .inr q) {t : Flag n}
    (ht : triangleOf N t = q) (ho : t.1.1 ∈ N.2) :
    pt N t (triangleCorner 0) = sideOrigin N (E.dart c) ∨
      pt N t (triangleCorner 0) = sideOrigin N (E.dart (diskFlip E.filling.2 c)) := by
  have h2 := (first_iff N _).1 (P70.triangleFlag_first N q)
  rw [h.flip, hc, ← origin_end]
  change _ = pt N (seam N (triangleFlag N q)) (triangleCorner (cr (triangleFlag N q).2)) ∨
    _ = pt N (triangleFlag N q) (triangleCorner (cr (triangleFlag N q).2))
  rcases P874.triangle_flags ((P70.triangleOf_triangleFlag N q).trans ht.symm) with rfl | rfl
  · rw [h2.2 ho]; exact .inr rfl
  · rw [P70.seam_edge] at ho; rw [h2.2 ho]; exact .inl rfl

/-- A primal vertex in the cell: red rim: all flags at it are inside; blue rim: or it is on the rim. -/
theorem vertex_in (h : P506.DiskGeometry E) {t w : Flag n} {c} (hc : E.dart c = .inr (triangleOf N t))
    (ha : P874.Has E t ∨ t.1.1 ∈ N.2) (he : pt N t (triangleCorner 0) = pt N w (triangleCorner 0)) :
    P874.Has E w ∨ (E.blue = true ∧ ∃ a, Slot E.filling.2 a ∧ sideOrigin N (E.dart a) = pt N w (triangleCorner 0)) := by
  have rim : ∀ {c} {t : Flag n}, E.dart c = .inr (triangleOf N t) → t.1.1 ∈ N.2 → P874.Has E t ∨
      (E.blue = true ∧ ∃ a, Slot E.filling.2 a ∧ sideOrigin N (E.dart a) = pt N t (triangleCorner 0)) := by
    intro c t hc ho
    have e1 : ((triangleFlag N (triangleOf N t)).1.1 ∈ N.2) := by
      rcases P874.triangle_flags (P70.triangleOf_triangleFlag N (triangleOf N t)) with e | e
      · rwa [← e]
      · rw [e, P70.seam_edge] at ho; exact ho
    cases hb : E.blue
    · exact .inl (P1487.tri_has h (P70.triangleOf_triangleFlag N _) (inside_of h hc (iff_of_true e1 hb)))
    · by_cases hs : Slot E.filling.2 c
      · refine .inr ⟨rfl, ?_⟩
        rcases blue_end h hc rfl ho with e | e <;> rw [e]
        · exact (slot_ends h hs).1
        · exact (slot_ends h hs).2
      · exact .inl (P1487.tri_has h (P70.triangleOf_triangleFlag N _) (P1487.inner_base h hc hs))
  have key := P84.glue_lift N (Q := fun x => x.2 = triangleCorner 0 → P874.Has E x.1 ∨
      (E.blue = true ∧ ∃ a, Slot E.filling.2 a ∧ sideOrigin N (E.dart a) = pt N x.1 (triangleCorner 0)))
    (fun x r i hi hQ hr => by
      have hr' : r = triangleCorner 0 := hr
      subst hr'
      rcases hQ hr with hQ | ⟨hb, a, h1, h2⟩
      · fin_cases i
        · simp [barycentric, triangleCorner] at hi
        · exact .inl (has_flip h hQ)
        · by_cases ho : x.1.1 ∈ N.2
          · obtain ⟨c, hc, -⟩ := P1487.base h hQ
            have h1 := h.flip c
            rw [hc, P70.tutteFlip_triangleOf] at h1
            have h2 : across N.1.val 2 x = P70.otherSeam N x := by unfold P70.otherSeam; rw [ite_eq_left ho]
            change P874.Has E (across N.1.val 2 x) ∨ _ ∧ ∃ a, _ ∧ _ = pt N (across N.1.val 2 x) _
            rw [h2]
            exact rim h1 (by rw [P70.otherSeam_edge]; exact ho)
          · have h2 : across N.1.val 2 x = seam N x := by unfold seam; rw [ite_eq_right ho]
            left
            change P874.Has E (across N.1.val 2 x)
            rw [h2]; exact has_seam h hQ
      · exact .inr ⟨hb, a, h1, h2.trans (glue_eq N x i hi).symm⟩) (Quotient.exact he)
  refine key.mp (fun _ => ?_) rfl
  exact ha.elim .inl (rim hc)

end One

section Pair
variable {m n : ℕ+} {M : Decorated m} {N : Decorated n} {F : S08.Filling}
variable {u : DiskDart F.2 → TutteSide M} {v : DiskDart F.2 → TutteSide N} {s : Flag m} {s' : Flag n} {b : Bool}

theorem near_base {t : Flag m} {t' : Flag n} (ht : Near u v t t') :
    ∃ c, u c = .inr (triangleOf M t) ∧ v c = .inr (triangleOf N t') := by
  obtain ⟨c, q, q', h1, h2, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := ht
  · exact ⟨c, by rw [P70.triangleOf_triangleFlag, h1], by rw [P70.triangleOf_triangleFlag, h2]⟩
  · exact ⟨c, by rw [P70.triangleOf_seam, P70.triangleOf_triangleFlag, h1],
      by rw [P70.triangleOf_seam, P70.triangleOf_triangleFlag, h2]⟩

theorem Pair.adm_across (h : Pair F u v s s' b) {t : Flag m} {p : Triangle} {i : Fin 3} (h1 : i ≠ 1)
    (hi : barycentric p i = 0) (ha : Adm u t p) : Adm u (ST1.across M.1.val i t) p := by
  have he : (ST1.across M.1.val i t).1.1 = t.1.1 := by
    rw [across_kind M t h1]; split_ifs
    · exact P70.seam_edge M t
    · exact P70.otherSeam_edge M t
  have hb : baseAt M (ST1.across M.1.val i t) = baseAt M t := by unfold baseAt; rw [he]
  rcases ha with ha | ha
  · by_cases hs : t.1.1 ∈ M.2 ↔ i = 0
    · rw [across_kind M t h1, ite_eq_left hs]
      exact .inl (has_seam h.left ha)
    · right
      rw [hb]
      have : baseAt M t = i := by
        unfold baseAt
        fin_cases i
        · by_cases ho : t.1.1 ∈ M.2 <;> simp [ho] at hs ⊢
        · exact absurd rfl h1
        · by_cases ho : t.1.1 ∈ M.2 <;> simp [ho] at hs ⊢
      rw [this]; exact hi
  · right; rw [hb]; exact ha

/-- On a primal edge near the disk: in the cell exactly at the admissible points. -/
theorem Pair.edge_cell (h : Pair F u v s s' b) {t : Flag m} {t' : Flag n} (ht : Near u v t t') {p : Triangle}
    (hp : barycentric p 2 = 0) : pt M t p ∈ cellL F u s b ↔ Adm u t p := by
  constructor
  · intro hc
    obtain ⟨w, w', q, h1, h2, he⟩ := (h.cell_iff _).1 hc
    obtain rfl := P1742.share_bary M he
    by_cases h3 : barycentric p 1 = 0
    · obtain rfl : p = triangleCorner 0 := by
        rcases corner_or p h3 with h4 | h4 | h4
        · exact h4
        · rw [h4] at hp; simp [barycentric, triangleCorner] at hp
        · exact absurd hp h4.2
      obtain ⟨c, hc, -⟩ := near_base h1
      have h4 : P874.Has (⟨F, u, s, b⟩ : EmbeddedDisk M) w ∨ w.1.1 ∈ M.2 := by
        refine h2.imp id fun h5 => ?_
        by_contra ho
        rw [bary_corner] at h5
        simp [baseAt, ho] at h5
      rcases vertex_in h.left hc h4 he.symm with h5 | ⟨hb, -⟩
      · exact .inl h5
      · by_cases ho : t.1.1 ∈ M.2
        · right; rw [bary_corner]; simp [baseAt, ho]
        · obtain ⟨c, hc, -⟩ := near_base ht
          have e1 : ¬ ((triangleFlag M (triangleOf M t)).1.1 ∈ M.2) := by
            rcases P874.triangle_flags (P70.triangleOf_triangleFlag M (triangleOf M t)) with e | e
            · rwa [← e]
            · intro h6; apply ho; rw [e, P70.seam_edge]; exact h6
          exact .inl (P1487.tri_has h.left (P70.triangleOf_triangleFlag M _)
            (inside_of h.left hc (iff_of_false e1 (by rw [hb]; simp))))
    · have key := P84.glue_lift M (Q := fun x => x.2 = p → Adm u x.1 p) (fun x r i hi hQ hr => by
          have hr' : r = p := hr
          subst hr'
          exact h.adm_across (by rintro rfl; exact h3 hi) hi (hQ hr)) (Quotient.exact he)
      exact key.mpr (fun _ => h2) rfl
  · exact fun ha => (h.cell_iff _).2 ⟨t, t', p, ht, ha, rfl⟩

theorem near_flip (h : Pair F u v s s' b) {d : Dart m} {d' : Dart n} (ht : Near u v (d, false) (d', false)) :
    Near u v (edgeFlip m d, false) (edgeFlip n d', false) := by
  have := h.across (h.across ht (i := 0) (by decide)) (i := 2) (by decide)
  simpa [across] using this

theorem near_false (h : Pair F u v s s' b) {t : Flag m} {d' : Dart n} (ht : Near u v t (d', false)) :
    ∃ d, Near u v (d, false) (d', false) := by
  have := (h.kind ht).1
  exact ⟨t.1, by have e : (t.1, false) = t := Prod.ext rfl this.symm
                 rw [e]; exact ht⟩

theorem Pair.half_image (h : Pair F u v s s' b) {d : Dart m} {d' : Dart n} (ht : Near u v (d, false) (d', false)) :
    phi F u v s' '' (edgeHalf M d ∩ cellL F u s b) = edgeHalf N d' ∩ cellL F v s' b := by
  ext y; constructor
  · rintro ⟨_, ⟨⟨p, hp, rfl⟩, hc⟩, rfl⟩
    have ha := (h.edge_cell ht hp).1 hc
    refine ⟨?_, (h.back hc).1⟩
    rw [show flagInclusion M.1.val (d, false) p = pt M (d, false) p from rfl, h.phi_eq ht ha]
    exact ⟨p, hp, rfl⟩
  · rintro ⟨⟨p, hp, rfl⟩, hc⟩
    have ha := (h.symm.edge_cell ht.symm hp).1 hc
    have ha' := (h.adm ht p).2 ha
    exact ⟨pt M (d, false) p, ⟨⟨p, hp, rfl⟩, (h.edge_cell ht hp).2 ha'⟩, h.phi_eq ht ha'⟩

theorem Pair.edge_image (h : Pair F u v s s' b) {d : Dart m} {d' : Dart n} (ht : Near u v (d, false) (d', false)) :
    phi F u v s' '' (edgeSet M d ∩ cellL F u s b) = edgeSet N d' ∩ cellL F v s' b := by
  unfold edgeSet
  rw [union_inter_distrib_right, union_inter_distrib_right, image_union, h.half_image ht,
    h.half_image (near_flip h ht)]

theorem Pair.phi_origin (h : Pair F u v s s' b) (a : DiskDart F.2) :
    sideOrigin M (u a) ∈ cellL F u s b ∧ phi F u v s' (sideOrigin M (u a)) = sideOrigin N (v a) := by
  have key : ∀ {t : Flag m} {t' : Flag n} {i : Fin 3}, Near u v t t' → Adm u t (triangleCorner i) →
      sideOrigin M (u a) = pt M t (triangleCorner i) → sideOrigin N (v a) = pt N t' (triangleCorner i) →
      sideOrigin M (u a) ∈ cellL F u s b ∧ phi F u v s' (sideOrigin M (u a)) = sideOrigin N (v a) := by
    intro t t' i h1 h2 h3 h4
    rw [h3, h4]
    exact ⟨(h.cell_iff _).2 ⟨t, t', _, h1, h2, rfl⟩, h.phi_eq h1 h2⟩
  have hc := h.color a
  cases hu : u a with
  | inl t =>
    obtain ⟨t', h1, h2⟩ := h.twin hu
    rw [hu] at key; rw [h1] at key ⊢
    refine key h2 (.inl ⟨a, hu⟩) rfl ?_
    rw [origin_inl, (h.kind h2).1]
  | inr q =>
    have hv : ∃ q', v a = .inr q' := by
      cases hv : v a with
      | inr q' => exact ⟨q', rfl⟩
      | inl t' =>
        obtain ⟨w, hw, -⟩ := h.symm.twin hv
        rw [hu] at hw; cases hw
    obtain ⟨q', hv⟩ := hv
    rw [hu, hv] at hc
    have hb : (triangleFlag M q).2 = (triangleFlag N q').2 := by simpa [P70.sideColor] using hc
    have e1 : Near u v (triangleFlag M q) (triangleFlag N q') := ⟨a, q, q', hu, hv, .inl ⟨rfl, rfl⟩⟩
    rw [hu] at key; rw [hv] at key ⊢
    refine key e1.seam (.inr ?_) rfl (by rw [origin_inr, hb])
    rw [base_seam, bary_corner]
    have a1 := (first_iff M _).1 (P70.triangleFlag_first M q)
    unfold baseAt
    revert a1
    generalize (triangleFlag M q).2 = b
    by_cases ho : (triangleFlag M q).1.1 ∈ M.2 <;> cases b <;> simp [ho]

/-- The `edge` clause of `P579.ChartFor`, before the uniformization. -/
theorem Pair.edges (h : Pair F u v s s' b) {red : Bool} (hr : b = !red) (d' : Dart n) :
    (∃ d, part M red d ⊆ cellL F u s b ∧
      phi F u v s' '' (edgeSet M d ∩ cellL F u s b) = edgeSet N d' ∩ cellL F v s' b) ∨
    edgeSet N d' ∩ cellL F v s' b ⊆ phi F u v s' '' rimVertices red (⟨F, u, s, b⟩ : EmbeddedDisk M) := by
  by_cases hn : ∃ t, Near u v t (d', false)
  · obtain ⟨t, ht⟩ := hn
    obtain ⟨d, ht⟩ := near_false h ht
    have ht2 := near_flip h ht
    -- the whole half edge is admissible
    have full : ∀ {d d'}, Near u v (d, false) (d', false) → ((∃ a, u a = .inl (d, false)) ∨ d.1 ∈ M.2) →
        edgeHalf M d ⊆ cellL F u s b := by
      rintro d d' ht ha _ ⟨p, hp, rfl⟩
      refine (h.edge_cell ht hp).2 (ha.imp id fun ho => ?_)
      unfold baseAt; rw [ite_eq_left ho]; exact hp
    have ff : edgeFlip m (edgeFlip m d) = d := P368.flip_flip d
    have es : edgeSet M (edgeFlip m d) = edgeSet M d := by unfold edgeSet; rw [ff, union_comm]
    by_cases ho : d.1 ∈ M.2
    · left
      refine ⟨d, ?_, h.edge_image ht⟩
      have h1 := full ht (.inr ho)
      have h2 := full ht2 (.inr (by simpa [P70.edgeFlip_apply] using ho))
      cases red
      · exact union_subset h1 h2
      · exact h1
    · have ins : ∀ {d d'}, Near u v (d, false) (d', false) → d.1 ∉ M.2 → b = true → ∃ a, u a = .inl (d, false) := by
        intro d d' ht ho hb
        obtain ⟨c, hc, -⟩ := near_base ht
        have e1 : ¬ ((triangleFlag M (triangleOf M (d, false))).1.1 ∈ M.2) := by
          rcases P874.triangle_flags (P70.triangleOf_triangleFlag M (triangleOf M (d, false))) with e | e
          · rw [← e]; exact ho
          · intro h6; apply ho
            have : (d, false).1.1 ∈ M.2 := by rw [e, P70.seam_edge]; exact h6
            exact this
        exact P1487.tri_has h.left (P70.triangleOf_triangleFlag M _)
          (inside_of h.left (E := ⟨F, u, s, b⟩) hc (iff_of_false e1 (by simp [hb])))
      have ho2 : (edgeFlip m d).1 ∉ M.2 := by simpa [P70.edgeFlip_apply] using ho
      cases red
      · exact .inl ⟨d, union_subset (full ht (.inl (ins ht ho hr))) (full ht2 (.inl (ins ht2 ho2 hr))), h.edge_image ht⟩
      · by_cases i1 : ∃ a, u a = .inl (d, false)
        · exact .inl ⟨d, full ht (.inl i1), h.edge_image ht⟩
        · by_cases i2 : ∃ a, u a = .inl (edgeFlip m d, false)
          · exact .inl ⟨_, full ht2 (.inl i2), by rw [es]; exact h.edge_image ht⟩
          · right
            rw [← h.edge_image ht]
            refine image_mono ?_
            have mid : ∀ {d d'}, Near u v (d, false) (d', false) → d.1 ∉ M.2 → (¬ ∃ a, u a = .inl (d, false)) →
                edgeHalf M d ∩ cellL F u s b ⊆ rimVertices true (⟨F, u, s, b⟩ : EmbeddedDisk M) := by
              rintro d d' ht ho hi _ ⟨⟨p, hp, rfl⟩, hc⟩
              have h0 := ((h.edge_cell ht hp).1 hc).resolve_left hi
              unfold baseAt at h0; rw [ite_eq_right ho] at h0
              obtain rfl : p = triangleCorner 1 := by
                have h0 : 1 - p.val.1 - p.val.2 = 0 := h0
                have h2 : p.val.2 = 0 := hp
                apply Subtype.ext; apply Prod.ext
                · simp only [triangleCorner]; norm_num; linarith
                · simp [triangleCorner, h2]
              obtain ⟨c, h1, -⟩ := near_base ht
              have hs : Slot F.2 c := by
                by_contra hs
                exact hi (P1487.tri_has h.left (P70.triangleOf_triangleFlag M _)
                  (P1487.inner_base (E := ⟨F, u, s, b⟩) h.left h1 hs))
              obtain ⟨i, hi, hbd⟩ := hs.lt
              refine ⟨hc, i, hi, c, hbd, ?_⟩
              change _ = sideMiddle M (u c)
              rw [h1]
              change _ = pt M (triangleFlag M _) (triangleCorner 1)
              rcases P874.triangle_flags (P70.triangleOf_triangleFlag M (triangleOf M (d, false))) with e | e
              · rw [← e]
              · rw [show flagInclusion M.1.val (d, false) (triangleCorner 1) =
                  pt M (seam M (triangleFlag M (triangleOf M (d, false)))) (triangleCorner 1) from
                    congrArg (fun t => pt M t (triangleCorner 1)) e]
                unfold seam; split_ifs <;> exact corner_eq M _ (by decide)
            rintro x ⟨hx | hx, hc⟩
            · exact mid ht ho i1 ⟨hx, hc⟩
            · exact mid ht2 ho2 i2 ⟨hx, hc⟩
  · right
    have far : ∀ {d'}, (¬ ∃ t, Near u v t (d', false)) →
        edgeHalf N d' ∩ cellL F v s' b ⊆ phi F u v s' '' rimVertices red (⟨F, u, s, b⟩ : EmbeddedDisk M) := by
      rintro d' hn _ ⟨⟨p, hp, rfl⟩, hc⟩
      obtain ⟨w', w, q, h1, h2, he⟩ := (h.symm.cell_iff _).1 hc
      obtain rfl := P1742.share_bary N he
      by_cases h3 : barycentric p 1 = 0
      · obtain rfl : p = triangleCorner 0 := by
          rcases corner_or p h3 with h4 | h4 | h4
          · exact h4
          · rw [h4] at hp; simp [barycentric, triangleCorner] at hp
          · exact absurd hp h4.2
        obtain ⟨c, hc', -⟩ := near_base h1
        have h4 : P874.Has (⟨F, v, s', b⟩ : EmbeddedDisk N) w' ∨ w'.1.1 ∈ N.2 := by
          refine h2.imp id fun h5 => ?_
          by_contra ho
          rw [bary_corner] at h5
          simp [baseAt, ho] at h5
        rcases vertex_in h.right hc' h4 he.symm with ⟨a, h5⟩ | ⟨hb, a, hs, h5⟩
        · obtain ⟨t, -, h6⟩ := h.symm.twin h5
          exact absurd ⟨t, h6.symm⟩ hn
        · obtain ⟨h7, h8⟩ := h.phi_origin a
          refine ⟨_, ⟨h7, ?_⟩, h8.trans h5⟩
          obtain ⟨i, hi, hbd⟩ := hs.lt
          refine ⟨i, hi, a, hbd, ?_⟩
          have hb : b = true := hb
          have : red = false := by rw [hb] at hr; simpa using hr
          rw [this]; rfl
      · obtain ⟨t, h4, -⟩ := h.symm.walk h1 h3 he.symm
        exact absurd ⟨t, h4.symm⟩ hn
    have hn2 : ¬ ∃ t, Near u v t (edgeFlip n d', false) := by
      rintro ⟨t, ht⟩
      obtain ⟨d, ht⟩ := near_false h ht
      have := near_flip h ht
      rw [show edgeFlip n (edgeFlip n d') = d' from P368.flip_flip d'] at this
      exact hn ⟨_, this⟩
    rintro x ⟨hx | hx, hc⟩
    · exact far hn ⟨hx, hc⟩
    · exact far hn2 ⟨hx, hc⟩

end Pair
end CriticalFK.P1490
