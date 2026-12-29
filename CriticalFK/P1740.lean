import CriticalFK.P1740Cap
import CriticalFK.P507Plan
import CriticalFK.P507Edges

/-! P1740: `P507.TipLinks` with the constant 1, without hypotheses. The corner read at a point of a
half edge is within one edge of the disk of the vertex of the half edge; then along the path. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1740
open ST1 S19 I01 P1257

/-! ### The flag at a point of a half edge -/

theorem numberedFlag_surj (n : ℕ) (t : ST1.Flag (ST4.size n)) :
    ∃ j < 4 * (n+1), numberedFlag n j = t := by
  obtain ⟨⟨⟨a, ha⟩, d⟩, e⟩ := t
  have ha' : a < n + 1 := ha
  refine ⟨4*a + 2*(if d then 1 else 0) + (if e then 1 else 0), ?_, ?_⟩
  · split_ifs <;> omega
  · have h1 : (4*a + 2*(if d then 1 else 0) + (if e then 1 else 0)) / 4 = a := by
      split_ifs <;> omega
    have h2 : (4*a + 2*(if d then 1 else 0) + (if e then 1 else 0)) / 2 % 2 =
        if d then 1 else 0 := by split_ifs <;> omega
    have h3 : (4*a + 2*(if d then 1 else 0) + (if e then 1 else 0)) % 2 =
        if e then 1 else 0 := by split_ifs <;> omega
    simp only [numberedFlag, dartOf, h1, h2, h3, Nat.mod_eq_of_lt ha']
    cases d <;> cases e <;> simp

theorem siteDart_flag (n : ℕ) (d : ST1.Dart (ST4.size n)) :
    siteDart n (4 * d.1.val + 2 * (if d.2 then 1 else 0)) = d := by
  obtain ⟨⟨a, ha⟩, d⟩ := d
  have ha' : a < n + 1 := ha
  have h1 : (4*a + 2*(if d then 1 else 0)) / 4 = a := by split_ifs <;> omega
  have h2 : (4*a + 2*(if d then 1 else 0)) / 2 % 2 = if d then 1 else 0 := by split_ifs <;> omega
  simp only [siteDart, dartOf, h1, h2, Nat.mod_eq_of_lt ha']
  cases d <;> simp

section
variable {n : ℕ} (s : ST1.Sample (ST4.size n))

/-- The flag which the readers take at a point. -/
def tipFlag (z : Sphere) : ST1.Flag (ST4.size n) := numberedFlag n (leastFlag s z)

theorem leastFlag_spec {a : Dart (ST4.size n)} {z : Sphere} (hz : z ∈ range (halfEdgePoint s a)) :
    leastFlag s z < 4*(n+1) ∧ z ∈ range (fun q : Triangle =>
      ST4.uniformization (representative s.1).1 s.2
        (flagInclusion (representative s.1).1.val (tipFlag s z) q)) := by
  have h : ∃ j, j < 4*(n+1) ∧ z ∈ range (fun q : Triangle =>
      ST4.uniformization (representative s.1).1 s.2
        (flagInclusion (representative s.1).1.val (numberedFlag n j) q)) := by
    obtain ⟨u, rfl⟩ := hz
    obtain ⟨j, hj, he⟩ := numberedFlag_surj n (a, false)
    exact ⟨j, hj, P368.halfPoint u, by rw [he]; rfl⟩
  have := Nat.find_spec h
  unfold tipFlag leastFlag
  rw [dite_eq_left h]
  exact this

/-- The flag at a point of a half edge: at the same vertex, or on the same edge. -/
theorem tip_cases {a : Dart (ST4.size n)} {z : Sphere} (hz : z ∈ range (halfEdgePoint s a)) :
    S19.origin s a = S19.origin s (tipFlag s z).1 ∨ a.1 = (tipFlag s z).1.1 := by
  obtain ⟨-, q, hq⟩ := leastFlag_spec s hz
  obtain ⟨u, hu⟩ := hz
  have he := P266.uniformization_injective (representative s.1).1 s.2 (hu.trans hq.symm)
  change flagInclusion _ (a,false) (P368.halfPoint u) = _ at he
  by_cases hp : barycentric (P368.halfPoint u) 0 = 0
  · rcases P368.vertex_or_same_edge (representative s.1).1.val
      (show barycentric (P368.halfPoint u) 2 = 0 by rfl) he with hh | hh
    · have eqp := (P368.chain_of_eq _ hh).1
      rw [eqp] at hp
      simp [triangleCorner, barycentric] at hp
    · exact .inr hh
  · exact .inl (P507.origin_chain (representative s.1).1.val hp (P368.chain_of_eq _ he).2)

theorem blue_origin (z : Sphere) :
    siteOrigin s (blueRepresentative s z) = S19.origin s (tipFlag s z).1 :=
  congrArg (S19.origin s) (siteDart_flag n (tipFlag s z).1)

/-- Blue tip: at graph distance at most one from the vertex of the half edge. -/
theorem blue_tip {a : Dart (ST4.size n)} {z : Sphere} (hz : z ∈ range (halfEdgePoint s a))
    {w : ℕ} (hw : siteOrigin s w = S19.origin s a) :
    siteDistance s (blueRepresentative s z) w ≤ 1 := by
  unfold siteDistance
  rw [blue_origin, hw]
  rcases tip_cases s hz with h | h
  · rw [h]; exact_mod_cast (SimpleGraph.dist_self (G := primalGraph _)).le.trans zero_le_one
  · exact_mod_cast P507.same_edge_distance _ h.symm

/-- The red corner at a point of a half edge is the red corner of a flag at its vertex. -/
theorem red_flag {a : Dart (ST4.size n)} {z : Sphere} (hz : z ∈ range (halfEdgePoint s a)) :
    ∃ t : ST1.Flag (ST4.size n), S19.origin s t.1 = S19.origin s a ∧
      cornerOf s (redRepresentative s z) =
        flagInclusion (representative s.1).1.val t (triangleCorner 2) := by
  have hc : cornerOf s (redRepresentative s z) =
      flagInclusion (representative s.1).1.val (tipFlag s z) (triangleCorner 2) := by
    unfold cornerOf redRepresentative
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]; rfl
  rcases tip_cases s hz with h | h
  · exact ⟨_, h.symm, hc⟩
  · have hx : (tipFlag s z).1 = a ∨ edgeFlip _ (tipFlag s z).1 = a := by
      generalize (tipFlag s z).1 = d at h
      rcases d with ⟨i, b⟩; rcases a with ⟨j, c⟩
      dsimp at h; subst h
      cases b <;> cases c <;> simp [edgeFlip]
    rcases hx with hx | hx
    · exact ⟨_, by rw [hx], hc⟩
    · refine ⟨across (representative s.1).1.val 0 (tipFlag s z), ?_, hc.trans ?_⟩
      · simp only [across, ite_true]; rw [hx]
      · exact (P368.side _ 0 _ _ (by simp [barycentric, triangleCorner])).symm

end

/-! ### Along the path -/

theorem path_bound {V : Type*} {r : V → V → Prop} {d : V → V → ℝ} (h0 : ∀ u, d u u = 0)
    (hs : ∀ u v, d u v = d v u) (ht : ∀ u v w, d u w ≤ d u v + d v w) (l : List V)
    (hc : l.IsChain r) (h1 : ∀ u v, r u v → d u v ≤ 1) :
    ∀ u ∈ l, ∀ v ∈ l, d u v ≤ (l.length - 1 : ℕ) := by
  have head : ∀ (l : List V) (u : V), (u :: l).IsChain r → ∀ v ∈ u :: l, d u v ≤ l.length := by
    intro l
    induction l with
    | nil => intro u _ v hv; rw [List.mem_singleton.1 hv, h0]; simp
    | cons a l ih =>
      intro u hc v hv
      rw [List.isChain_cons_cons] at hc
      rcases List.mem_cons.1 hv with rfl | hv
      · rw [h0]; positivity
      · have a1 := h1 u a hc.1
        have a2 := ih a hc.2 v hv
        have a3 := ht u a v
        rw [List.length_cons]; push_cast; linarith
  induction l with
  | nil => intro u hu; cases hu
  | cons a l ih =>
    intro u hu v hv
    rw [List.length_cons, Nat.add_sub_cancel]
    rcases List.mem_cons.1 hu with rfl | hu'
    · exact head l _ hc v hv
    · rcases List.mem_cons.1 hv with rfl | hv'
      · rw [hs]; exact head l _ hc u hu
      · refine (ih hc.tail u hu' v hv').trans ?_
        exact_mod_cast Nat.sub_le _ _

section
variable {p : ℕ} {D : S03.Disk p} (J : JoinedDisk p D) (ell : ℝ)

theorem site_step {u v : ℕ} (h : siteAdjacent J.sample u v) : siteDistance J.sample u v ≤ 1 := by
  obtain ⟨-, -, h3⟩ := h
  have same : siteOrigin J.sample u = siteOrigin J.sample v → siteDistance J.sample u v ≤ 1 := by
    intro h; unfold siteDistance; rw [h]; simp [graphDistance]
  split_ifs at h3 with h1 h2
  · exact same h3.2
  · exact same (congrArg (S19.origin J.sample) h3)
  · unfold siteDistance
    rw [← h3]
    exact_mod_cast P507.same_edge_distance _ (P368.flip_fst (siteDart J.index u)).symm

variable {J}

/-- A step inside the closed disk costs at most one; ports are no exception. -/
theorem red_step {K : Set Sphere} (hcap : J.place (capPoint J) ∉ K) {u v : ℕ}
    (h : siteAdjacent J.sample u v) (hK : siteEdgeTrace J.sample u v ⊆ K) :
    redDistance J ell u v ≤ 1 := by
  obtain ⟨hu, hv, h3⟩ := h
  have cu : cornerOf J.sample u = bluePoint (representative J.sample.1) (siteDart J.index u) := by
    unfold cornerOf; rw [ite_eq_left hu]
  have cv : cornerOf J.sample v = bluePoint (representative J.sample.1) (siteDart J.index v) := by
    unfold cornerOf; rw [ite_eq_left hv]
  have same : cornerOf J.sample u = cornerOf J.sample v → redDistance J ell u v ≤ 1 := by
    intro h; unfold redDistance
    rw [h, chainDist_self (stepCost_nonneg J ell) (stepCost_self J ell)]; exact zero_le_one
  unfold siteEdgeTrace at hK
  split_ifs at h3 hK with h1 h2
  · exact same (by rw [cu, cv]; exact blue_eq _ h3.2)
  · exact same (by rw [cu, cv, h3])
  · have hc : ∀ {x}, range (halfEdgePoint J.sample x) ⊆ K →
        bluePoint (representative J.sample.1) x ≠ capPoint J := fun hx he =>
      hcap (he ▸ Red.half_start J _ ▸ hx ⟨0, rfl⟩)
    have cv' := cv.trans (blue_eq _ h3).symm
    exact redDistance_primal J ell ⟨_, cu, cv', cu ▸ hc (subset_union_left.trans hK),
      cv' ▸ hc (subset_union_right.trans hK)⟩

/-- Red tip: one edge of the disk from the vertex of the half edge. -/
theorem red_tip (h : Coloured.ExactAt true J) {a : Dart (ST4.size J.index)} {z : Sphere}
    (hz : z ∈ range (halfEdgePoint J.sample a)) {w : ℕ} (hb : w < 4*(J.index+1))
    (hw : siteOrigin J.sample w = S19.origin J.sample a)
    (hc : bluePoint (representative J.sample.1) a ≠ capPoint J) :
    redDistance J ell (redRepresentative J.sample z) w ≤ max 1 ell := by
  obtain ⟨t, ht, hr⟩ := red_flag J.sample hz
  have e1 : bluePoint (representative J.sample.1) t.1 = bluePoint _ a := blue_eq _ ht
  have e2 := Red.corner_site hb hw
  rcases disk_link h t (e1 ▸ hc) with hd | hd
  · exact redDistance_disk J ell (by rw [hr, e2, ← e1]; exact hd)
  · rw [redDistance_comm]
    exact redDistance_disk J ell (by rw [hr, e2, ← e1]; exact hd)

/-- `P1257.Red.trace_step` for both colours. -/
theorem trace_step {red : Bool} {coins : ℕ → Bool} {j : ℕ}
    (hv : ValidSeparator (geometryOf J red ell coins) (separatorCandidate J.sample j)) {z : Sphere}
    (hz : z ∈ (separatorCandidate J.sample j).realTrace) :
    ∃ u ∈ (separatorCandidate J.sample j).vertices, ∃ v ∈ (separatorCandidate J.sample j).vertices,
      siteAdjacent J.sample u v ∧ z ∈ siteEdgeTrace J.sample u v ∧
      siteEdgeTrace J.sample u v ⊆ (geometryOf J red ell coins).physical := by
  obtain ⟨-, hch, -, htr, hph, -⟩ := hv
  rw [htr] at hz hph
  obtain ⟨i, hz⟩ := mem_iUnion.1 hz
  obtain ⟨u, hz⟩ := mem_iUnion.1 hz
  obtain ⟨hu, hz⟩ := mem_iUnion.1 hz
  obtain ⟨v, hz⟩ := mem_iUnion.1 hz
  obtain ⟨hw, hz⟩ := mem_iUnion.1 hz
  refine ⟨u, List.mem_of_getElem? hu, v, List.mem_of_getElem? hw, ?_, hz, ?_⟩
  · obtain ⟨h1, h1'⟩ := List.getElem?_eq_some_iff.1 hu
    obtain ⟨h2, h2'⟩ := List.getElem?_eq_some_iff.1 hw
    have := (List.isChain_iff_getElem.1 hch) i.val h2
    rw [h1', h2'] at this
    exact this
  · intro x hx
    exact hph (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨u, mem_iUnion.2 ⟨hu, mem_iUnion.2 ⟨v,
      mem_iUnion.2 ⟨hw, hx⟩⟩⟩⟩⟩)

/-- Consecutive sites of a valid separator: the step runs inside the disk. -/
theorem real_chain {red : Bool} {coins : ℕ → Bool} {j : ℕ}
    (hv : ValidSeparator (geometryOf J red ell coins) (separatorCandidate J.sample j)) :
    (separatorCandidate J.sample j).vertices.IsChain fun u v => siteAdjacent J.sample u v ∧
      siteEdgeTrace J.sample u v ⊆ (geometryOf J red ell coins).physical := by
  obtain ⟨-, hch, -, htr, hph, -⟩ := hv
  rw [htr] at hph
  rw [List.isChain_iff_getElem] at hch ⊢
  intro i hi
  refine ⟨hch i hi, fun x hx => hph ?_⟩
  exact mem_iUnion.2 ⟨⟨i, by omega⟩, mem_iUnion.2 ⟨_, mem_iUnion.2 ⟨List.getElem?_eq_getElem _,
    mem_iUnion.2 ⟨_, mem_iUnion.2 ⟨List.getElem?_eq_getElem hi, hx⟩⟩⟩⟩⟩

theorem siteDistance_triangle (s : ST1.Sample (ST4.size J.index)) (u v w : ℕ) :
    siteDistance s u w ≤ siteDistance s u v + siteDistance s v w := by
  unfold siteDistance graphDistance
  exact_mod_cast (P266.primal_connected (representative s.1).1).dist_triangle

theorem siteDistance_comm (s : ST1.Sample (ST4.size J.index)) (u v : ℕ) :
    siteDistance s u v = siteDistance s v u := by
  unfold siteDistance graphDistance; rw [SimpleGraph.dist_comm]

theorem cap_outside (h : Coloured.ExactAt true J) (coins : ℕ → Bool) :
    J.place (capPoint J) ∉ (geometryOf J true ell coins).physical := by
  rintro ⟨x, hx, he⟩
  exact cap_notMem_cell h (P266.uniformization_injective _ _ he ▸ hx)

theorem tipLink_of (red : Bool) (h : Coloured.ExactAt red J) (coins : ℕ → Bool) :
    P507.TipLink (geometryOf J red ell coins) (max 1 ell) := by
  intro j t hv hz u hu
  have hv' : ValidSeparator (geometryOf J red ell coins) (separatorCandidate J.sample j) := hv
  obtain ⟨a, ha, b, hb, hab, hx, hK⟩ := trace_step ell hv' hz
  obtain ⟨w, hw, hw', d, hd, ho, hs⟩ := Red.step_half J hab hx
  have hwl : w ∈ (separatorCandidate J.sample j).vertices := by
    rcases hw with rfl | rfl <;> assumption
  cases red with
  | false =>
    have h1 : siteDistance J.sample (blueRepresentative J.sample _) w ≤ 1 := blue_tip J.sample hd ho
    have h2 := path_bound (siteDistance_self J.sample) (siteDistance_comm J.sample)
      (siteDistance_triangle J.sample) _ (real_chain ell hv') (fun _ _ h => site_step J h.1) w hwl u hu
    have h3 := siteDistance_triangle J.sample (blueRepresentative J.sample
      ((geometryOf J false ell coins).trajectory t)) w u
    have h4 : (1:ℝ) ≤ max 1 ell := le_max_left _ _
    change siteDistance J.sample (blueRepresentative J.sample
      ((geometryOf J false ell coins).trajectory t)) u ≤
        ((separatorCandidate J.sample j).vertices.length - 1 : ℕ) + _
    linarith
  | true =>
    have hcap := cap_outside ell h coins
    have hc : bluePoint (representative J.sample.1) d ≠ capPoint J := fun he =>
      hcap (he ▸ Red.half_start J d ▸ hK (hs ⟨0, rfl⟩))
    have h1 := red_tip ell h hd hw' ho hc
    have h2 := path_bound (redDistance_self J ell) (redDistance_comm J ell)
      (redDistance_triangle J ell) _ (real_chain ell hv') (fun _ _ h => red_step ell hcap h.1 h.2) w hwl u hu
    have h3 := redDistance_triangle J ell (redRepresentative J.sample
      ((geometryOf J true ell coins).trajectory t)) w u
    change redDistance J ell (redRepresentative J.sample
      ((geometryOf J true ell coins).trajectory t)) u ≤
        ((separatorCandidate J.sample j).vertices.length - 1 : ℕ) + _
    linarith

end

/-- **Every tip on a separator is near all its vertices**, with the constant 1. -/
theorem TipLinks_of : CriticalFK.P507.TipLinks := by
  refine ⟨1, le_rfl, fun red ell p x => ?_⟩
  rw [one_mul]
  unfold drawing
  cases hj : joinedAt red x.1 with
  | none =>
    intro j t hv
    exact absurd hv.1 (by simp [emptySegmentGeometry, emptySeparator])
  | some J =>
    have h : Coloured.ExactAt red J := by
      unfold joinedAt at hj
      split_ifs at hj with he
      exact Option.some.inj hj ▸ he.choose_spec
    exact tipLink_of ell red h x.2

end CriticalFK.P1740
#print axioms CriticalFK.P1740.TipLinks_of
