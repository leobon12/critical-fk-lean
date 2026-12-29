import CriticalFK.P1257Repair

/-! P1258, test of the repaired experiment `P1257.experimentAt true` (a disk with a red boundary).
All ring links end at the blue cap point, and every ring link is a dart of a primal edge which
crosses the boundary of the disk. So any two sites next to the boundary are at graph distance at most
two in the joined sphere, through the cap point. The original sphere has no such vertex: there
`siteDistance` of this joined sphere does not bound the graph distance. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1258
open I01

variable {n : ℕ+} (M : ST1.Decorated n)

abbrev org (d : ST1.Dart n) : ST1.Vertex M.1.val :=
  (ST1.vertexGraph M.1.val).connectedComponentMk d

theorem org_rot (d : ST1.Dart n) : org M (M.1.val d) = org M d := by
  by_cases h : d = M.1.val d
  · rw [← h]
  · exact SimpleGraph.ConnectedComponent.eq.2
      (SimpleGraph.Adj.reachable (show (ST1.vertexGraph M.1.val).Adj d (M.1.val d) from
        ⟨h, .inl rfl⟩)).symm

/-- Crossing a link keeps its primal end. -/
theorem org_across (t : ST1.Flag n) : org M (ST1.across M.1.val 1 t).1 = org M t.1 := by
  obtain ⟨d, b⟩ := t
  cases b
  · exact org_rot M d
  · have h := org_rot M (M.1.val.symm d)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm

/-- An edge joins its two ends. -/
theorem walk_edge (d : ST1.Dart n) :
    ∃ w : (ST1.primalGraph M.1.val).Walk (org M d) (org M (ST1.edgeFlip n d)), w.length ≤ 1 := by
  by_cases h : org M d = org M (ST1.edgeFlip n d)
  · rw [← h]; exact ⟨.nil, zero_le_one⟩
  · have ha : (ST1.primalGraph M.1.val).Adj (org M d) (org M (ST1.edgeFlip n d)) :=
      ⟨h, .inl ⟨d, rfl, rfl⟩⟩
    exact ⟨.cons ha .nil, le_rfl⟩

/-- The outer ends of two edges from one vertex. -/
theorem dist_two {d d' : ST1.Dart n} (h : org M d = org M d') :
    ST1.graphDistance M.1.val (org M (ST1.edgeFlip n d)) (org M (ST1.edgeFlip n d')) ≤ 2 := by
  obtain ⟨w, hw⟩ := walk_edge M d
  obtain ⟨w', hw'⟩ := walk_edge M d'
  refine (SimpleGraph.dist_le (w.reverse.append (w'.copy h.symm rfl))).trans ?_
  rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_copy]
  omega

theorem seam_bit (v : ST1.Flag n) : (S03.seam M v).2 = !v.2 := by
  by_cases hc : v.1.1 ∈ M.2 <;> simp [S03.seam, hc, ST1.across]

/-- The links of the ring in order, all with the bit of the anchor, all from one vertex. -/
theorem ring_origin {p : ℕ} {D : S03.Disk p} (J : JoinedDisk p D) (h : P1257.ExactAt true J) :
    ∀ m (hm : m < p + 0), ∃ t : ST1.Flag (ST4.size J.index),
      J.darts (.inl t) = .inr (⟨m, hm⟩, true) ∧ t.2 = true ∧
      org (ST1.representative J.sample.1) t.1 = org (ST1.representative J.sample.1) J.anchor.1 := by
  obtain ⟨h1, h2, h3, h4, i, hi, h5⟩ := h
  set M := ST1.representative J.sample.1
  intro m
  induction m with
  | zero =>
    intro hm
    refine ⟨J.anchor, ?_, h1, rfl⟩
    rw [h5, show i = ⟨0, hm⟩ from Fin.ext hi]
  | succ m ih =>
    intro hm
    obtain ⟨t, ht, hb, ho⟩ := ih (by omega)
    -- across the link to the next triangle
    set u := ST1.across M.1.val 1 t with hu
    have e1 : J.darts (.inl u) = .inr (⟨m+1, hm⟩, false) := by
      have := h2 (.inl t)
      rw [ht] at this
      refine this.trans ?_
      simp only [S03.ringFlip]
      congr 2
      exact Fin.ext (Nat.mod_eq_of_lt hm)
    have hub : u.2 = false := by
      rw [hu]; obtain ⟨d, b⟩ := t
      change b = true at hb
      subst hb; rfl
    -- the other link of that triangle
    obtain ⟨a, ha⟩ := J.darts.surjective (.inr (⟨m+1, hm⟩, true))
    obtain ⟨v, rfl⟩ := (h4 a).2 (by rw [ha]; trivial)
    have e2 : S03.tutteNext M (.inl v) = .inl u := by
      apply J.darts.injective
      rw [h3, ha, e1]
      unfold S03.ringNext
      exact ite_eq_left (c := (true = (capWord p).val ⟨m+1, hm⟩)) rfl
    have e3 : v.2 = decide (v.1.1 ∉ M.2) ∧ S03.seam M v = u := by
      simp only [S03.tutteNext] at e2
      split_ifs at e2 with hc
      · exact ⟨hc, Sum.inl.inj e2⟩
    have hvb : v.2 = true := by
      have h6 := seam_bit M v
      rw [e3.2, hub] at h6
      cases hv : v.2
      · rw [hv] at h6; exact absurd h6 (by decide)
      · rfl
    have hocc : v.1.1 ∉ M.2 := by simpa [hvb] using e3.1
    have h7 : u.1 = v.1 := by
      rw [← e3.2, S03.seam, ite_eq_right hocc]; simp [ST1.across]
    refine ⟨v, ha, hvb, ?_⟩
    rw [← h7, hu, org_across]
    exact ho

/-- **The shortcut.** In the joined sphere of a red disk the far ends of any two ring links, one for
each slot of the boundary, are at graph distance at most two. -/
theorem red_cap_shortcut {p : ℕ} {D : S03.Disk p} (J : JoinedDisk p D) (h : P1257.ExactAt true J)
    (i j : Fin (p + 0)) : ∃ t u : ST1.Flag (ST4.size J.index),
      J.darts (.inl t) = .inr (i, true) ∧ J.darts (.inl u) = .inr (j, true) ∧
      ST1.graphDistance (ST1.representative J.sample.1).1.val
        (org (ST1.representative J.sample.1) (ST1.edgeFlip _ t.1))
        (org (ST1.representative J.sample.1) (ST1.edgeFlip _ u.1)) ≤ 2 := by
  obtain ⟨t, ht, -, h1⟩ := ring_origin J h i.1 i.2
  obtain ⟨u, hu, -, h2⟩ := ring_origin J h j.1 j.2
  exact ⟨t, u, ht, hu, dist_two _ (h1.trans h2.symm)⟩

end CriticalFK.P1258
#print axioms CriticalFK.P1258.red_cap_shortcut
