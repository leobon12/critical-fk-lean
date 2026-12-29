import CriticalFK.P1742Corner
import CriticalFK.P1740

/-! P1742: two flags with a common point of the closed disk. Blue rim: their primal vertices are close,
because a red corner of the disk has the same degree as in the original sphere. Red rim: their red
corners are joined by at most two edges of the disk. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1742
open ST1 S03 I01 P490 P1257

section Whole
variable {n : ℕ+} (M : Decorated n)

/-- `P388.joined_face` with the degree of this one face only. -/
theorem joined_face (σ : Rotation n) (K : ℕ) {a b : Dart n}
    (hK : S19.incidenceDegree (faceRotation σ) a ≤ K)
    (h : (vertexGraph (faceRotation σ)).connectedComponentMk a =
      (vertexGraph (faceRotation σ)).connectedComponentMk b) :
    P388.Joined σ K ((vertexGraph σ).connectedComponentMk a) ((vertexGraph σ).connectedComponentMk b) := by
  obtain ⟨p, hp⟩ := (SimpleGraph.ConnectedComponent.exact h).exists_isPath
  have h1 : p.support.toFinset ⊆ Finset.univ.filter fun c =>
      (vertexGraph (faceRotation σ)).connectedComponentMk c =
        (vertexGraph (faceRotation σ)).connectedComponentMk a := by
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact SimpleGraph.ConnectedComponent.sound (p.takeUntil c (List.mem_toFinset.1 hc)).reachable.symm
  have h2 := Finset.card_le_card h1
  rw [List.toFinset_card_of_nodup hp.support_nodup, SimpleGraph.Walk.length_support] at h2
  have h3 : p.length ≤ K := by
    unfold S19.incidenceDegree at hK
    refine le_trans (Nat.le_succ _) (h2.trans (le_trans (le_of_eq ?_) hK))
    congr
  obtain ⟨w, hw⟩ := P388.joined_walk σ p
  exact ⟨w, hw.trans h3⟩

theorem dartDist_self (d : Dart n) : dartDist M d d = 0 := by
  unfold dartDist graphDistance; simp

theorem dartDist_comm (d e : Dart n) : dartDist M d e = dartDist M e d := by
  unfold dartDist graphDistance; rw [SimpleGraph.dist_comm]

theorem dartDist_nonneg (d e : Dart n) : 0 ≤ dartDist M d e := Nat.cast_nonneg _

theorem dartDist_tri (a b c : Dart n) : dartDist M a c ≤ dartDist M a b + dartDist M b c :=
  dartDist_triangle M (P266.primal_connected M.1) a b c

theorem dartDist_edge {d e : Dart n} (h : d.1 = e.1) : dartDist M d e ≤ 1 := by
  unfold dartDist; exact_mod_cast P507.same_edge_distance _ h

/-- The primal vertices of two flags with a common point. -/
theorem flag_near {K : ℕ} {t u : Flag n} {q q' : Triangle} (h : pt M t q = pt M u q')
    (hK : barycentric q 2 ≠ 0 → S19.incidenceDegree (faceRotation M.1.val) (P368.faceDart t) ≤ K) :
    dartDist M t.1 u.1 ≤ K + 2 := by
  have hK0 : (0:ℝ) ≤ K := Nat.cast_nonneg _
  obtain ⟨i, hi⟩ := bary_exists q
  have hl := share M h hi
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hi' with rfl | rfl | rfl
  · have h1 : (vertexGraph M.1.val).connectedComponentMk t.1 =
        (vertexGraph M.1.val).connectedComponentMk u.1 := by
      simpa [P266.label, -SimpleGraph.ConnectedComponent.eq] using hl
    unfold dartDist; rw [h1]
    have := dartDist_self M u.1
    unfold dartDist at this; linarith
  · have h1 : t.1.1 = u.1.1 := by simpa [P266.label] using hl
    have := dartDist_edge M h1; linarith
  · have h1 : (vertexGraph (faceRotation M.1.val)).connectedComponentMk (P368.faceDart t) =
        (vertexGraph (faceRotation M.1.val)).connectedComponentMk (P368.faceDart u) := by
      simpa [P266.label, P368.faceDart, -SimpleGraph.ConnectedComponent.eq] using hl
    have h2 := dart_joined (joined_face M.1.val K (hK hi) h1)
    have h3 : ∀ t : Flag n, dartDist M t.1 (P368.faceDart t) ≤ 1 := fun t =>
      dartDist_edge M (by unfold P368.faceDart; split_ifs <;> simp)
    have a1 := h3 t
    have a2 := h3 u
    rw [dartDist_comm] at a2
    have a3 := dartDist_tri M t.1 (P368.faceDart t) u.1
    have a4 := dartDist_tri M (P368.faceDart t) (P368.faceDart u) u.1
    linarith
end Whole

section Disk
variable {p : ℕ} {D : S03.Disk p} {red : Bool} {J : JoinedDisk p D} {n : ℕ+} {N : Decorated n}
  {v : DiskDart D → TutteSide N} {s : Flag n}

/-- The two embeddings give the darts the same colours. -/
theorem color_eq (h : Coloured.ExactAt red J)
    (g : P506.DiskGeometry (⟨⟨p, D⟩, v, s, !red⟩ : EmbeddedDisk N)) (a : DiskDart D) :
    P70.sideColor (mp J) (inn J a) = P70.sideColor N (v a) := by
  have P := P1284.geometry_placed (geo h)
  have Q := P1284.geometry_placed g
  have fl : ∀ a, P70.sideColor (mp J) (inn J a) = P70.sideColor N (v a) →
      P70.sideColor (mp J) (inn J (diskFlip D a)) = P70.sideColor N (v (diskFlip D a)) := by
    intro a ha
    have e1 : inn J (diskFlip D a) = tutteFlip (mp J) (inn J a) := P.flip a
    have e2 : v (diskFlip D a) = tutteFlip N (v a) := Q.flip a
    have c1 := P70.sideColor_flip (mp J) (inn J a)
    have c2 := P70.sideColor_flip N (v a)
    have c3 : (∃ t, inn J a = .inl t) ↔ ∃ t, v a = .inl t := (P.cross a).symm.trans (Q.cross a)
    rw [e1, e2]
    rw [c3, ← c2, ha] at c1
    revert c1
    generalize P70.sideColor (mp J) (tutteFlip (mp J) (inn J a)) = x
    generalize P70.sideColor N (tutteFlip N (v a)) = y
    generalize P70.sideColor N (v a) = z
    cases x <;> cases y <;> cases z <;> simp
  refine P487.connected D (S := fun a => P70.sideColor (mp J) (inn J a) = P70.sideColor N (v a))
    (fun a ha => ?_) (fun a ha => ?_) (fun a ha => fl a ha) a
  · exact (P.rim a ⟨0, ha⟩).trans (Q.rim a ⟨0, ha⟩).symm
  · have c1 : P70.sideColor (mp J) (inn J (diskNext D (diskFlip D (diskFlip D a)))) =
        P70.sideColor (mp J) (inn J (diskFlip D a)) := P.color (diskFlip D a)
    have c2 : P70.sideColor N (v (diskNext D (diskFlip D (diskFlip D a)))) =
        P70.sideColor N (v (diskFlip D a)) := Q.color (diskFlip D a)
    rw [P490.flip_flip] at c1 c2
    exact c1.trans ((fl a ha).trans c2.symm)

/-- The corners of the disk move to corners of the original sphere. -/
theorem corner_move (h : Coloured.ExactAt red J)
    (g : P506.DiskGeometry (⟨⟨p, D⟩, v, s, !red⟩ : EmbeddedDisk N)) {a b : DiskDart D}
    (hab : sideOrigin (mp J) (inn J a) = sideOrigin (mp J) (inn J b)) :
    sideOrigin N (v a) = sideOrigin N (v b) :=
  corner_eq_of h (fun a => sideOrigin N (v a)) (fun a => g.turn a) hab

/-- A red corner of a disk with blue rim has at most the degree which it has in the original sphere. -/
theorem degree_le (h : Coloured.ExactAt false J)
    (g : P506.DiskGeometry (⟨⟨p, D⟩, v, s, !false⟩ : EmbeddedDisk N)) {K : ℕ}
    (hK : ∀ a, S19.incidenceDegree (faceRotation N.1.val) a ≤ K) {t : Flag (ST4.size J.index)}
    (ht : ¬ RingFlag J t) : S19.incidenceDegree (faceRotation (mp J).1.val) (P368.faceDart t) ≤ K := by
  have main : ∀ b, (vertexGraph (faceRotation (mp J).1.val)).connectedComponentMk b =
      (vertexGraph (faceRotation (mp J).1.val)).connectedComponentMk (P368.faceDart t) →
      ∃ a u, inn J a = .inl (edgeFlip _ b, true) ∧ v a = .inl u ∧ u.2 = true := by
    intro b hb
    have hc : pt (mp J) (edgeFlip _ b, true) (triangleCorner 2) = pt (mp J) t (triangleCorner 2) := by
      refine (P266.corner_eq_iff _ ((edgeFlip _ b, true), 2) (t, 2)).2 ?_
      simpa [P266.label, P368.faceDart, P266.flip2, -SimpleGraph.ConnectedComponent.eq] using hb
    have hr : ¬ RingFlag J (edgeFlip _ b, true) := by
      rw [ring_iff h]; change ¬ pt (mp J) _ (triangleCorner 2) = _
      rw [hc]; exact fun e => ht ((ring_iff h t).2 e)
    obtain ⟨a, ha⟩ := (disk_or_ring h _).resolve_right hr
    obtain ⟨u, hu⟩ := (g.crossed a).1 (((geo h).crossed a).2 ⟨_, ha⟩)
    refine ⟨a, u, ha, hu, ?_⟩
    have := color_eq h g a
    have hu : v a = .inl u := hu
    rw [ha, hu] at this
    simpa [P70.sideColor] using this.symm
  obtain ⟨a₀, u₀, -⟩ := main _ rfl
  have : Nonempty (DiskDart D) := ⟨a₀⟩
  have : Nonempty (ST1.Flag n) := ⟨u₀⟩
  choose! A U h1 h2 h3 using main
  let b₀ := P368.faceDart t
  refine le_trans ?_ (hK (edgeFlip n (U b₀).1))
  unfold S19.incidenceDegree
  refine Finset.card_le_card_of_injOn (fun b => edgeFlip n (U b).1) ?_ ?_
  · intro b hb
    have hb := (Finset.mem_filter.1 (Finset.mem_coe.1 hb)).2
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
    have e1 : sideOrigin (mp J) (inn J (A b)) = sideOrigin (mp J) (inn J (A b₀)) := by
      rw [h1 b hb, h1 b₀ rfl, origin_iff]
      simpa [P70.sideVertex, P70.edgeFlip_apply, -SimpleGraph.ConnectedComponent.eq] using hb
    have e2 := (origin_iff N _ _).1 (corner_move h g e1)
    rw [h2 b hb, h2 b₀ rfl] at e2
    simpa [P70.sideVertex, h3 b hb, h3 b₀ rfl, -SimpleGraph.ConnectedComponent.eq] using e2
  · intro b hb c hc hbc
    have hb := (Finset.mem_filter.1 (Finset.mem_coe.1 hb)).2
    have hc := (Finset.mem_filter.1 (Finset.mem_coe.1 hc)).2
    have e0 : (U b).1 = (U c).1 := by
      have := congrArg (edgeFlip n) hbc
      simpa [P70.edgeFlip_apply] using this
    have e1 : U b = U c := Prod.ext e0 ((h3 b hb).trans (h3 c hc).symm)
    have e2 : A b = A c := g.injective ((h2 b hb).trans ((congrArg _ e1).trans (h2 c hc).symm))
    have e3 := (h1 b hb).symm.trans ((congrArg (inn J) e2).trans (h1 c hc))
    have e4 := congrArg (fun t : ST1.Flag _ => edgeFlip _ t.1) (Sum.inl.inj e3)
    simpa [P70.edgeFlip_apply] using e4

/-- **Blue rim.** -/
theorem blue_near (h : Coloured.ExactAt false J)
    (g : P506.DiskGeometry (⟨⟨p, D⟩, v, s, !false⟩ : EmbeddedDisk N)) {K : ℕ}
    (hK : ∀ a, S19.incidenceDegree (faceRotation N.1.val) a ≤ K) {t u : Flag (ST4.size J.index)}
    {q q' : Triangle} (hz : pt (mp J) t q = pt (mp J) u q')
    (hc : pt (mp J) t q ∈ (Coloured.interiorAt false J).cell) : dartDist (mp J) t.1 u.1 ≤ K + 2 :=
  flag_near (mp J) hz fun hq => degree_le h g hK (cell_ne_cap h hc hq)

/-! ### Red rim -/
section Red
variable (ell : ℝ)

/-- The distance of a red drawing, between corners. -/
def cdist (J : JoinedDisk p D) (x y : Coloured.Corner J) : ℝ := chainDist (stepCost J ell) x y

theorem cdist_self (x : Coloured.Corner J) : cdist ell J x x = 0 :=
  chainDist_self (stepCost_nonneg J ell) (stepCost_self J ell) x
theorem cdist_comm (x y : Coloured.Corner J) : cdist ell J x y = cdist ell J y x :=
  chainDist_comm (stepCost_nonneg J ell) (stepCost_comm J ell) x y
theorem cdist_tri (x y z : Coloured.Corner J) : cdist ell J x z ≤ cdist ell J x y + cdist ell J y z :=
  chainDist_triangle (stepCost_nonneg J ell) x y z

theorem cdist_disk {x y : Coloured.Corner J} (h : DiskStep J x y ∨ DiskStep J y x) :
    cdist ell J x y ≤ max 1 ell := by
  refine (chainDist_le (stepCost_nonneg J ell) _ _).trans ?_
  have h1 : (1:ℝ) ≤ max 1 ell := le_max_left _ _
  unfold stepCost
  split_ifs
  · linarith
  · exact h1
  · exact le_rfl

abbrev redOf (J : JoinedDisk p D) (t : Flag (ST4.size J.index)) : Coloured.Corner J :=
  pt (mp J) t (triangleCorner 2)

theorem red_vertex (h : Coloured.ExactAt true J) {t u : Flag (ST4.size J.index)} (ht : ¬ RingFlag J t)
    (e : bluePoint (mp J) t.1 = bluePoint (mp J) u.1) : cdist ell J (redOf J t) (redOf J u) ≤ 2 * max 1 ell := by
  have hn : bluePoint (mp J) t.1 ≠ Coloured.capPoint J := by
    intro he
    refine ht ((ring_iff h t).2 ?_)
    rw [cap_red h, ← he]; exact P368.V_eq _ t
  have h1 := cdist_disk ell (P1740.disk_link h t hn)
  have h2 := cdist_disk ell (P1740.disk_link h u (e ▸ hn))
  rw [← e] at h2
  rw [cdist_comm] at h2
  have := cdist_tri ell (redOf J t) (bluePoint (mp J) t.1) (redOf J u)
  linarith

/-- The two faces at an edge. -/
theorem red_across (h : Coloured.ExactAt true J) (t : Flag (ST4.size J.index)) :
    cdist ell J (redOf J t) (redOf J (t.1, !t.2)) ≤ 2 * max 1 ell := by
  have h1 : (1:ℝ) ≤ max 1 ell := le_max_left _ _
  by_cases ho : t.1.1 ∈ (mp J).2
  · exact red_vertex ell h (fun hr => P1740.ring_closed h hr ho) rfl
  · have hs : seam (mp J) t = (t.1, !t.2) := by simp [seam, ho, across]
    obtain ⟨a, ha⟩ := base_in h (triangleOf (mp J) t)
    have hb : (triangleFlag (mp J) (triangleOf (mp J) t)).2 = true := by
      have h3 := P70.triangleFlag_first (mp J) (triangleOf (mp J) t)
      unfold P70.firstFlag at h3
      rw [h3]
      have h4 : (triangleFlag (mp J) (triangleOf (mp J) t)).1.1 = t.1.1 := by
        by_cases hf : P70.firstFlag (mp J) t
        · rw [P70.triangleFlag_of_first _ _ hf]
        · rw [P70.triangleFlag_of_second _ _ hf, P70.seam_edge]
      rw [h4]; simpa using ho
    have hd : DiskStep J (pt (mp J) (seam (mp J) (triangleFlag (mp J) (triangleOf (mp J) t))) (triangleCorner 2))
        (pt (mp J) (triangleFlag (mp J) (triangleOf (mp J) t)) (triangleCorner 2)) := by
      refine ⟨a, ?_, ?_⟩
      · change _ = sideOrigin (mp J) (inn J a)
        rw [ha, P1285.base_start]; unfold P1285.bc; rw [hb]; rfl
      · change _ = sideOrigin (mp J) (tutteFlip (mp J) (inn J a))
        rw [ha, P1285.base_end]; unfold P1285.bc; rw [hb]; rfl
    have : cdist ell J (redOf J t) (redOf J (t.1, !t.2)) ≤ max 1 ell := by
      refine cdist_disk ell ?_
      rw [← hs]
      by_cases hf : P70.firstFlag (mp J) t
      · rw [P70.triangleFlag_of_first _ _ hf] at hd; exact .inr hd
      · rw [P70.triangleFlag_of_second _ _ hf, P70.seam_involutive] at hd; exact .inl hd
    linarith

/-- **Red rim.** -/
theorem red_near (h : Coloured.ExactAt true J) {t u : Flag (ST4.size J.index)}
    {q q' : Triangle} (hz : pt (mp J) t q = pt (mp J) u q')
    (hc : pt (mp J) t q ∈ (Coloured.interiorAt true J).cell) :
    cdist ell J (redOf J t) (redOf J u) ≤ 2 * max 1 ell := by
  have h1 : (1:ℝ) ≤ max 1 ell := le_max_left _ _
  obtain ⟨i, hi⟩ := bary_exists q
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hi' with rfl | rfl | rfl
  · refine red_vertex ell h (cell_ne_cap h hc hi) ?_
    have := share_corner (mp J) hz hi
    exact (P368.V_eq _ t).symm.trans (this.trans (P368.V_eq _ u))
  · have hl : t.1.1 = u.1.1 := by simpa [P266.label] using share (mp J) hz hi
    have same : ∀ {w : Flag (ST4.size J.index)}, redOf J w = redOf J u →
        cdist ell J (redOf J t) (redOf J w) ≤ 2 * max 1 ell →
        cdist ell J (redOf J t) (redOf J u) ≤ 2 * max 1 ell := fun e hh => e ▸ hh
    have h0 : cdist ell J (redOf J t) (redOf J t) ≤ 2 * max 1 ell := by rw [cdist_self]; linarith
    have opp : ∀ w : Flag (ST4.size J.index), redOf J (edgeFlip _ w.1, !w.2) = redOf J w := fun w =>
      P368.side (mp J).1.val 0 w (triangleCorner 2) (by simp [barycentric, triangleCorner])
    have hx := red_across ell h t
    obtain ⟨⟨e, b⟩, c⟩ := t
    obtain ⟨⟨e', b'⟩, c'⟩ := u
    change e = e' at hl
    subst hl
    by_cases hb : b' = b
    · subst hb
      by_cases hc : c' = c
      · subst hc; exact h0
      · obtain rfl : c' = !c := by cases c <;> cases c' <;> simp_all
        exact hx
    · obtain rfl : b' = !b := by cases b <;> cases b' <;> simp_all
      by_cases hc : c' = c
      · subst hc
        refine same (w := ((e, b), !c')) ?_ hx
        have := opp ((e, b), !c')
        rw [← this]; simp [P70.edgeFlip_apply]
      · obtain rfl : c' = !c := by cases c <;> cases c' <;> simp_all
        refine same (w := ((e, b), c)) ?_ h0
        have := opp ((e, b), c)
        rw [← this]; simp [P70.edgeFlip_apply]
  · have := share_corner (mp J) hz hi
    change redOf J t = redOf J u at this
    rw [this, cdist_self]; linarith
end Red
end Disk
end CriticalFK.P1742
#print axioms CriticalFK.P1742.blue_near
#print axioms CriticalFK.P1742.red_near
