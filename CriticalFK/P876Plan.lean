import CriticalFK.P876Bridge
import CriticalFK.P876Mass

/-! P876: plan for the CORRECTED bridge family `Gap2_repaired`. The four families are one elimination; its common pieces are those of
`P875Plan.lean` and are not repeated. Here the piece which belongs to the bridges, `P875.Gap5`, is
reduced to `Gap1` below: no matrix, no weight, only two slots which nothing earlier tells apart.
`Gap2_of_installed` returns to the old name as soon as the corrected reader stands in I01. -/
noncomputable section
open Set MeasureTheory Filter CriticalFK.F07
open scoped Classical BigOperators
namespace CriticalFK.P876
open I01 P875

/-- Each requested bridge has a detached slot `a` and a slot `b` of the same side in front of the
detached ones, both unmarked, which are counted equally by every ring slice of the chart and by
every other coordinate of at most the same birth rank. -/
def Uncut (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : Prop :=
  ∀ i : Fin c.key.schema.first.length, ∀ n p z e s j, c.key.schema.first[i] = .bridge n →
    (finiteMosaicPieces x P c.key.requests m)[n]? = some p → p.before = some z →
    p.events = [e] → e.step = .bridge s j → IsPeelEvent x.2.1 z e →
    ∃ a b u v, (z.frame.sideList s).length - j ≤ u ∧ (z.frame.sideList s)[u]? = some a ∧
      v < (z.frame.sideList s).length - j ∧ (z.frame.sideList s)[v]? = some b ∧
      ¬ Marked c.key.requests x P m c.key.marks a ∧ ¬ Marked c.key.requests x P m c.key.marks b ∧
      (∀ o, ∀ r < c.key.schema.chunks, ringCount c.key.requests x P m o r (Finsupp.single a 1) =
        ringCount c.key.requests x P m o r (Finsupp.single b 1)) ∧
      ∀ l : Fin c.key.schema.first.length, l ≠ i →
        birthRank c.key.requests x P m c.key.schema.first[l] ≤
          birthRank c.key.requests x P m c.key.schema.first[i] →
        keyCount c.key.requests x P m c.key.schema.first[l] (Finsupp.single a 1) =
          keyCount c.key.requests x P m c.key.schema.first[l] (Finsupp.single b 1)

/-- The bridge piece: with high probability the pinch of a requested bridge is not at a place
where one of the finitely many earlier reads of the chart ends. Take `a`, `b` a few slots from the
paired slot (NOT next to it: after a right bridge that slot is the root of the detached disk,
`root_right`). A slice of a ring, a side list at an earlier requested time, a detached disk of an
earlier bridge and the arc up to a source or target meet the side list of the bridge in a bounded
number of intervals; the pinch would have to be within a few slots of an end of one of them. In
the limit the size of a designated jump is almost surely different from each of these finitely
many distances (Lévy jump counting, P163), and side paths converge at almost every sample
(`PrimaryLabels`). Rings which are exposed later have only new slots (`P656.face_new_slots`).
Files: P1230Slots, P1232Slots, P956Core, P881Defs. -/
def Gap1 : Prop := Eventually Uncut

theorem bridge_key {c : FiniteChartCode} {i : Fin c.key.schema.first.length}
    (h : P553.coordinateFamily c.key.schema.first[i] = 1) :
    ∃ n a ε, c.key.schema.first[i] = .bridge n ∧
      (mosaicRequests c.key.requests)[n]? = some (.bridge a ε) := by
  have hm : c.key.schema.first[i] ∈ c.key.schema.first := List.getElem_mem i.isLt
  cases hk : c.key.schema.first[i] with
  | bridge n =>
    rw [hk] at hm
    refine ⟨n, ?_⟩
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨⟨q, l⟩, hq, hq'⟩ := List.mem_flatMap.mp (List.mem_filter.mp hm).1
      rw [List.mem_zipIdx_iff_getElem?] at hq
      cases q with
      | bridge a ε =>
        obtain rfl : n = l := by simpa [requestCoordinates] using hq'
        exact ⟨a, ε, rfl, hq⟩
      | _ => simp [requestCoordinates] at hq'
    · simp at hm
  | outer _ | freshMark _ _ | sweepLeft _ | sweepRight _ =>
    rw [hk] at h
    simp [P553.coordinateFamily] at h

/-- Two slots which nothing earlier tells apart give the triangular vector of the bridge. -/
theorem straddles_of_uncut (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks)
    (hr : Realized c x P m) (hu : Uncut c x P m) : StraddlesAt 1 c x P m := by
  intro i hi
  obtain ⟨n, a₀, ε, hk, hq⟩ := bridge_key hi
  obtain ⟨p, z, e, s, j, hp, hz, he, hs, hev⟩ := bridge_piece hq hr.1.2.1
  obtain ⟨a, b, u, v, h1, h2, h3, h4, ha, hb, hring, hkey⟩ := hu i n p z e s j hk hp hz he hs hev
  refine ⟨Finsupp.single a 1 - Finsupp.single b 1, ⟨fun t ht => ?_, fun r hr => ?_⟩, ?_,
    fun l hl hrank => ?_⟩
  · have h5 : a ≠ t := fun h => ha (h ▸ ht)
    have h6 : b ≠ t := fun h => hb (h ▸ ht)
    simp [h5, h6]
  · rw [map_sub, map_sub, hring false r hr, hring true r hr, sub_self, sub_self]
  · change keyCount c.key.requests x P m c.key.schema.first[i] _ = 1
    rw [hk]
    simp only [keyCount, bridgeCount, hp, Option.bind_some, he, List.head?_cons, hs]
    exact pair_count hev hs h1 h2 h3 h4
  · change keyCount c.key.requests x P m c.key.schema.first[l] _ = 0
    rw [map_sub, hkey l hl hrank, sub_self]

/-- The bridge piece of the common plan. -/
theorem bridges_of (h : Gap1) : P875.Gap5 := fun Ω _ p B buffers hb hp =>
  InMass.of_realized p hp (h Ω p B buffers hb hp) straddles_of_uncut

/-- The corrected statement of this task from the common pieces of P875 and the bridge piece. -/
theorem Gap2_repaired_plan (h1 : P875.Gap1) (h2 : P875.Gap2) (h3 : P875.Gap3) (h4 : P875.Gap4)
    (h5 : Gap1) (h6 : P875.Gap6) (h7 : P875.Gap7) : Gap2_repaired :=
  generation_plan h1 h2 h3 h4 (bridges_of h5) h6 h7 1

/-- Under the old name. -/
theorem Gap2_of_installed (hI : P875.Installed) (h : Gap2_repaired) : P553.Gap2 :=
  generation_installed hI 1 h

#print axioms bridges_of
#print axioms Gap2_repaired_plan
#print axioms Gap2_of_installed

end CriticalFK.P876
