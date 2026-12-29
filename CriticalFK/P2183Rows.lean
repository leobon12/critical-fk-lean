import CriticalFK.P2153Join

/-! P2183, part 2 (finite): the terminals of a tidy block stand in its layout in the order of their positions (`terminals_read`, `terminalAt_read`), whatever the branches are. -/
set_option autoImplicit false
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2183
open I01 P1548 P2153

/-- Positions of the terminals. -/
def ends (h : ℕ) (J : List ℕ) : List ℕ := (List.range J.length).filter fun p => retainedTerminal h (num J p)

section
variable {c : FiniteChartCode} {J : List ℕ} {b : Fin c.blocks}

theorem terminals_read (hT : Tidy c J) {x : PalmSample} {P : ℝ} {m : MosaicMarks} (hR : c.Realized x P m) : (compiledLayout c b).terminals = (ends c.key.requests J).map (num J) := by
  have hl := hT.2.2.2
  let rv : BoundaryPort → BoundaryPort → Bool := fun s t => transportReversed (chartInterface x P c.key.requests m (num J s.1,s.2)) (chartInterface x P c.key.requests m (num J t.1,t.2))
  let cn : BoundaryPort → BoundaryPort → ℕ := fun s t => (transportValues (chartInterface x P c.key.requests m (num J s.1,s.2)) (chartInterface x P c.key.requests m (num J t.1,t.2)) (rv s t)).length
  have h : c.rows[b] = (sk c J rv cn).dedup.map (re c J) := rows_read hT.2.2.1 hl hR b (fun _ _ => rfl) fun _ _ => rfl
  have sh := sharp hl
  have e1 : ((sk c J rv cn).dedup.map (re c J)).filterMap termOf? = ((sk c J rv cn).dedup.filterMap termOf?).map (num J) := by
    rw [List.filterMap_map, List.map_filterMap]
    refine List.filterMap_congr fun s _ => ?_
    cases s <;> rfl
  have e2 : (sk c J rv cn).filterMap termOf? = ends c.key.requests J := by
    unfold sk skel
    rw [List.filterMap_append]
    have z1 : ((ports J.length true).flatMap fun s => (ports J.length false).flatMap fun t => pair rv cn s t).filterMap termOf? = [] := by
      refine List.filterMap_eq_nil_iff.2 fun q hq => ?_
      obtain ⟨s,-,hq⟩ := List.mem_flatMap.1 hq
      obtain ⟨t,-,hq⟩ := List.mem_flatMap.1 hq
      obtain ⟨r,-,hq⟩ := List.mem_flatMap.1 hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> rfl
    rw [z1, List.append_nil]
    unfold ends
    induction (List.range J.length) with
    | nil => rfl
    | cons p l ih =>
      rw [List.flatMap_cons, List.filterMap_append, ih, List.filter_cons]
      unfold own
      split_ifs <;> rfl
  have e3 : (sk c J rv cn).dedup.filterMap termOf? = ends c.key.requests J := by
    have s0 : (ends c.key.requests J).Pairwise (· < ·) := List.pairwise_lt_range.filter _
    have s1 : ((sk c J rv cn).dedup.filterMap termOf?).Sublist (ends c.key.requests J) := e2 ▸ (List.dedup_sublist _).filterMap _
    refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ h1 h2 => absurd h1 h2.asymm) (s0.sublist s1) s0 ((List.perm_ext_iff_of_nodup ((s0.sublist s1).imp fun h => h.ne) (s0.imp fun h => h.ne)).2 fun a => ?_)
    rw [← e2]
    simp only [List.mem_filterMap, List.mem_dedup]
  have hinj : ∀ p ∈ ends c.key.requests J, ∀ s ∈ ends c.key.requests J, num J p = num J s → p = s := fun p hp s hs e =>
    sh.g p (List.mem_range.1 (List.mem_filter.1 hp).1) s (List.mem_range.1 (List.mem_filter.1 hs).1) e
  change (c.rows[b].filterMap termOf?).dedup = _
  rw [h, e1, e3, P1996.dedup_map_on _ _ hinj]
  congr 1
  exact List.Nodup.dedup ((List.nodup_range).filter _)

theorem group_read (hT : Tidy c J) : c.groups.getD b.val [] = J := by
  have : b.val = 0 := by have := b.2; have h2 := hT.2.1; omega
  rw [this, hT.2.2.1]; rfl

/-- The place in the group of the terminal number i. -/
theorem terminalAt_read (hT : Tidy c J) {x : PalmSample} {P : ℝ} {m : MosaicMarks} (hR : c.Realized x P m) (i : ℕ) : P1996.terminalAt c b i = (ends c.key.requests J)[i]? := by
  unfold P1996.terminalAt
  rw [terminals_read hT hR, group_read hT, List.getElem?_map]
  cases h : (ends c.key.requests J)[i]? with
  | none => rfl
  | some p =>
    have hp : p < J.length := List.mem_range.1 (List.mem_filter.1 (List.mem_of_getElem? h)).1
    have hn : J.Nodup := hT.2.2.2.imp fun h => h.1
    simp only [Option.map_some, num, List.getD_eq_getElem _ _ hp]
    rw [hn.idxOf_getElem]

end
end CriticalFK.P2183
