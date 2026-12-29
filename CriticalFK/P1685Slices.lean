import CriticalFK.P1685Slots

/-! P1685: the slots of all slices of a chart: no slot is on two slices; the free slots of one slice in the order of the ring. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P1685
open I01 S03 ST1 S08 P872 P1312 P875 P1630

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

theorem slice_mem {p : MosaicPiece x} {o : Bool} {v : ℕ} : v ∈ sliceLabels p o ↔ ∃ k, p.outerStart ≤ p.panel.baseIndex k ∧
    p.panel.baseIndex k < p.outerStop ∧ p.panel.outerBase k = o ∧ p.panel.label k = some v := by
  rw [slice_eq, List.mem_filterMap]
  constructor
  · rintro ⟨k, hk, hv⟩
    have h := of_decide_eq_true (List.mem_filter.1 hk).2
    exact ⟨k, h.1, h.2.1, h.2.2, hv⟩
  · rintro ⟨k, h1, h2, h3, hv⟩
    exact ⟨k, List.mem_filter.2 ⟨List.mem_finRange k, decide_eq_true ⟨h1, h2, h3⟩⟩, hv⟩

/-- The slices of the chart. -/
abbrev Slices (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : List (MosaicPiece x) :=
  (finiteMosaicPieces x P c.key.requests m).filter fun p => p.request.isChunk

theorem slices_length : (Slices c x P m).length = c.key.schema.chunks := by
  change _ = ((mosaicRequests c.key.requests).filter MosaicRequest.isChunk).length
  have h : (finiteMosaicPieces x P c.key.requests m).map (·.request) = mosaicRequests c.key.requests := by
    refine List.ext_getElem? fun k => ?_
    rw [List.getElem?_map, P874.pieces_get, Option.map_map]
    cases (mosaicRequests c.key.requests)[k]? with
    | none => rfl
    | some r => exact congrArg some (P564.readMosaicPiece_request ..)
  rw [← h, List.filter_map, List.length_map]
  rfl

theorem slices_get {p : MosaicPiece x} (h : p ∈ Slices c x P m) :
    (∃ i : ℕ, (finiteMosaicPieces x P c.key.requests m)[i]? = some p) ∧ p.request.isChunk = true := by
  obtain ⟨h1, h2⟩ := List.mem_filter.1 h
  exact ⟨List.mem_iff_getElem?.1 h1, h2⟩

/-- **No slot is on two slices.** -/
theorem slices_apart (hx : c.Realized x P m) {j j' : ℕ} (hjj : j ≠ j') {p p' : MosaicPiece x} (hp : (Slices c x P m)[j]? = some p)
    (hp' : (Slices c x P m)[j']? = some p') {o o' : Bool} {v : ℕ} (hv : v ∈ sliceLabels p o) (hv' : v ∈ sliceLabels p' o') : False := by
  have key : ∀ {j j' : ℕ} {p p' : MosaicPiece x} {o o'}, j < j' → (Slices c x P m)[j]? = some p → (Slices c x P m)[j']? = some p' →
      v ∈ sliceLabels p o → v ∈ sliceLabels p' o' → False := by
    intro j j' p p' o o' hlt hp hp' hv hv'
    have hA : (Slices c x P m).Pairwise MosaicPiece.Apart := hx.1.2.2.2.2.2.2.2.2.1.2.2.filter _
    obtain ⟨hj, e⟩ := List.getElem?_eq_some_iff.1 hp
    obtain ⟨hj', e'⟩ := List.getElem?_eq_some_iff.1 hp'
    have h1 := List.pairwise_iff_getElem.1 hA j j' hj hj' hlt
    rw [e, e'] at h1
    have F : ∀ {p : MosaicPiece x} {o}, p ∈ Slices c x P m → v ∈ sliceLabels p o → ∃ u, Opens (representative x.2.1.1.1) u v ∧
        range (flagInclusion (representative x.2.1.1.1).1.val u) ⊆ p.cell := by
      intro p o hm hv
      obtain ⟨⟨i, hi⟩, hq⟩ := slices_get hm
      obtain ⟨hf, hs, -⟩ := chunk_data hi (hx.1.2.1 p (List.mem_of_getElem? hi)) hq
      obtain ⟨k, a1, a2, -, a3⟩ := slice_mem.1 hv
      obtain ⟨u, h2, h3⟩ := hf.opens k v a3
      exact ⟨u, h3, (slice_flag a1 a2 h2 rfl).trans hs⟩
    obtain ⟨u, h2, h3⟩ := F (List.mem_of_getElem? hp) hv
    obtain ⟨u', h2', h3'⟩ := F (List.mem_of_getElem? hp') hv'
    obtain rfl := h2.unique h2'
    exact h1 u ⟨h3, h3'⟩
  rcases lt_or_gt_of_ne hjj with h | h
  · exact key h hp hp' hv hv'
  · exact key h hp' hp hv' hv

/-- The free letters of a slice in the order of the ring word. -/
def letters (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (p : MosaicPiece x) : List (Fin p.panel.length) :=
  (List.finRange p.panel.length).filter fun k => p.outerStart ≤ p.panel.baseIndex k ∧ p.panel.baseIndex k < p.outerStop ∧
    ∃ v, p.panel.label k = some v ∧ ¬ Taboo c x P m v

/-- Their labels. -/
def free (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (p : MosaicPiece x) : List ℕ :=
  (letters c P m p).map fun k => (p.panel.label k).getD 0

theorem letters_mem {p : MosaicPiece x} {k} : k ∈ letters c P m p ↔ p.outerStart ≤ p.panel.baseIndex k ∧
    p.panel.baseIndex k < p.outerStop ∧ ∃ v, p.panel.label k = some v ∧ ¬ Taboo c x P m v := by
  unfold letters
  rw [List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨List.mem_finRange k, h⟩⟩

theorem free_mem {p : MosaicPiece x} {v : ℕ} : v ∈ free c P m p ↔ (∃ o, v ∈ sliceLabels p o) ∧ ¬ Taboo c x P m v := by
  unfold free
  rw [List.mem_map]
  constructor
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨h1, h2, v, h3, h4⟩ := letters_mem.1 hk
    rw [h3]
    exact ⟨⟨_, slice_mem.2 ⟨k, h1, h2, rfl, h3⟩⟩, h4⟩
  · rintro ⟨⟨o, h⟩, h4⟩
    obtain ⟨k, h1, h2, -, h3⟩ := slice_mem.1 h
    exact ⟨k, letters_mem.2 ⟨h1, h2, v, h3, h4⟩, by rw [h3]; rfl⟩

theorem free_nodup {p : MosaicPiece x} (hf : Fine p.panel) : (free c P m p).Nodup := by
  refine List.Nodup.map_on ?_ ((List.nodup_finRange _).filter _)
  intro k hk k' hk' e
  obtain ⟨-, -, v, h, -⟩ := letters_mem.1 hk
  obtain ⟨-, -, v', h', -⟩ := letters_mem.1 hk'
  rw [h, h'] at e
  exact hf.same h (by rw [h', ← show v = v' from e])

/-- Neighbours among the free slots of a slice are on a short slice. -/
theorem free_near {p : MosaicPiece x} (hf : Fine p.panel) (T : Finset ℕ) (hT : ∀ n, Taboo c x P m n → n ∈ T) {v v' : ℕ}
    (h : Next (free c P m p) v v') : ∃ a b, b ≤ a + (T.card + 2) ∧ ∀ w, w = v ∨ w = v' → ∃ k, a ≤ p.panel.baseIndex k ∧
      p.panel.baseIndex k < b ∧ p.panel.label k = some w := by
  obtain ⟨l₁, l₂, h⟩ := h
  obtain ⟨q₁, r, e, -, h2⟩ := List.map_eq_append_iff.1 h
  obtain ⟨k, r', rfl, hk, h3⟩ := List.map_eq_cons_iff.1 h2
  obtain ⟨k', q₂, rfl, hk', -⟩ := List.map_eq_cons_iff.1 h3
  have hs : (letters c P m p).Pairwise (· < ·) := (List.pairwise_lt_finRange _).filter _
  have m1 : k ∈ letters c P m p := by rw [e]; simp
  have m2 : k' ∈ letters c P m p := by rw [e]; simp
  rw [e] at hs
  obtain ⟨-, s2, s3⟩ := List.pairwise_append.1 hs
  obtain ⟨s4, s5⟩ := List.pairwise_cons.1 s2
  obtain ⟨s6, -⟩ := List.pairwise_cons.1 s5
  have hno : ∀ j, k < j → j < k' → j ∉ letters c P m p := by
    intro j h1 h2 hj
    rw [e] at hj
    rcases List.mem_append.1 hj with h | h
    · exact absurd (s3 j h k List.mem_cons_self) (not_lt.2 h1.le)
    · rcases List.mem_cons.1 h with h | h
      · exact h1.ne h.symm
      · rcases List.mem_cons.1 h with h | h
        · exact h2.ne h
        · exact absurd (s6 j h) (not_lt.2 h2.le)
  obtain ⟨a1, a2, w, a3, -⟩ := letters_mem.1 m1
  obtain ⟨b1, b2, w', b3, -⟩ := letters_mem.1 m2
  obtain ⟨a, b, h5, h6, h7⟩ := near hf T (s4 k' List.mem_cons_self) ⟨a1, a2⟩ ⟨b1, b2⟩ fun j h1 h2 h8 h9 v hv => by
    by_contra hvT
    exact hno j h1 h2 (letters_mem.2 ⟨h8, h9, v, hv, fun h => hvT (hT v h)⟩)
  refine ⟨a, b, h5, ?_⟩
  rw [a3] at hk
  rw [b3] at hk'
  rintro u (rfl | rfl)
  · exact ⟨k, h6.1, h6.2, by rw [a3]; exact congrArg some hk⟩
  · exact ⟨k', h7.1, h7.2, by rw [b3]; exact congrArg some hk'⟩

end CriticalFK.P1685
