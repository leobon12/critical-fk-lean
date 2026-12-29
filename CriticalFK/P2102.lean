import CriticalFK.P2102Rim
import CriticalFK.P2012Read
import CriticalFK.P2013Draw
import CriticalFK.P1928Read
import CriticalFK.P1930Raw

/-! P2102: exact incidences of one drawn sample (`P2012.Gap7`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2102
open I01 S03 P579 P1491 P2013

section Pieces
variable {n : ℕ+} {M : ST1.Decorated n} {G : DrawnTrace M} (h : Drew G)
include h

theorem len_states : G.states.length = G.trace.steps.length := h.drawn.1

theorem state_ge {u : ℕ} (hu : G.trace.steps.length ≤ u) : G.state u = G.last := by
  unfold DrawnTrace.state; rw [List.getElem?_eq_none (by rw [len_states h]; exact hu)]; rfl

theorem child_ge {u : ℕ} (hu : G.trace.steps.length ≤ u) : G.child u = G.last := by
  unfold DrawnTrace.child; rw [List.getElem?_eq_none (by rw [len_states h]; exact hu)]; rfl

/-- The cells decrease, also behind the last step. -/
theorem nest {u v : ℕ} (huv : u ≤ v) : (G.state v).cell ⊆ (G.state u).cell := by
  rcases le_total v G.trace.steps.length with hv | hv
  · exact h.nest huv hv
  · rw [state_ge h hv]
    rcases le_total u G.trace.steps.length with hu | hu
    · rw [h.last]; exact h.nest hu le_rfl
    · rw [state_ge h hu]

/-- The piece of step `u` lies in its polygon. -/
theorem piece_sub (u : ℕ) : G.exposed u ∪ (G.child u).cell ⊆ (G.state u).cell := by
  rcases Nat.lt_or_ge u G.trace.steps.length with hu | hu
  · rw [h.drawn.2.2.2.1 u hu]; exact subset_union_left
  · refine union_subset (union_subset (union_subset ?_ (P1487.slotTrace_cell _ 0)) ?_) ?_
    · exact iUnion₂_subset fun t ht => P1487.flag_cell ht.1
    · exact (P1487.slotTrace_cell _ 0).trans (nest h (Nat.le_succ u))
    · rw [state_ge h hu, child_ge h hu]

omit h in
theorem frontier_sub (u : ℕ) (S : Set ℤ) : G.frontier u S ⊆ P1487.rim (G.state u) :=
  iUnion₂_subset fun i _ => subset_iUnion (fun i => (G.state u).slotTrace i) i

theorem state_rim (u : ℕ) : P1487.rim (G.state u) ⊆ (G.state 0).cell :=
  (P2063.rim_cell _).trans (nest h (Nat.zero_le u))

theorem step_at {u : ℕ} (hu : u < G.trace.steps.length) : ∃ g, EmbeddedStep (G.state u) g (G.child u) (G.state (u+1)) :=
  ⟨_, (h.drawn.2.2.1 u _ (List.getElem?_eq_getElem hu)).2⟩

theorem geo_state {u : ℕ} (hu : u ≤ G.trace.steps.length) : P506.DiskGeometry (G.state u) := (h.drawn.2.1 u hu).1

/-- Rims of earlier polygons meet a later one on its rim. -/
theorem rim_later {u v : ℕ} (huv : u ≤ v) (hv : v ≤ G.trace.steps.length) : P1487.rim (G.state u) ∩ (G.state v).cell ⊆ P1487.rim (G.state v) := by
  induction v, huv using Nat.le_induction with
  | base => exact inter_subset_left
  | succ v huv ih =>
    obtain ⟨g, hg⟩ := step_at h hv
    rintro x ⟨hx, hc⟩
    exact (P1487.step_facts (geo_state h (by omega)) hg).1.rim_next ⟨ih (by omega) ⟨hx, nest h (Nat.le_succ v) hc⟩, hc⟩

variable {A : ℕ} (hA : A ≤ G.trace.steps.length)
include hA

theorem child_geo : P506.DiskGeometry (G.child A) := by
  rcases hA.lt_or_eq with h1 | h1
  · obtain ⟨g, hg⟩ := step_at h h1
    exact (P1487.step_facts (geo_state h hA) hg).1.gC
  · rw [child_ge h h1.ge, h.last]; exact geo_state h le_rfl

/-- Every rim meets the detached disk of step `A` on its rim. -/
theorem rim_child (u : ℕ) : P1487.rim (G.state u) ∩ (G.child A).cell ⊆ P1487.rim (G.child A) := by
  rcases hA.lt_or_eq with h1 | h1
  · obtain ⟨g, hg⟩ := step_at h h1
    obtain ⟨c1, c2⟩ := child_side (geo_state h hA) hg
    rcases Nat.lt_or_ge A u with h2 | h2
    · exact fun x hx => c2 ⟨nest h h2 (P2063.rim_cell _ hx.1), hx.2⟩
    · exact fun x hx => c1 ⟨rim_later h h2 hA ⟨hx.1, piece_sub h A (.inr hx.2)⟩, hx.2⟩
  · rw [child_ge h h1.ge]
    rcases le_total u G.trace.steps.length with h2 | h2
    · rw [h.last]; exact rim_later h h2 le_rfl
    · rw [state_ge h h2]; exact inter_subset_left

/-- Every other step meets the detached disk of step `A` on its rim. -/
theorem piece_child {u : ℕ} (hu : u < G.trace.steps.length) (hne : u ≠ A) :
    (G.exposed u ∪ (G.child u).cell) ∩ (G.child A).cell ⊆ P1487.rim (G.child A) := by
  rintro x ⟨hx, hc⟩
  rcases lt_or_gt_of_ne hne with h2 | h2
  · refine rim_child h hA A ⟨h.drawn.2.2.2.2.2 u A h2 hA ⟨hx, ?_⟩, hc⟩
    exact piece_sub h A (.inr hc)
  · obtain ⟨g, hg⟩ := step_at h (h2.trans hu)
    exact (child_side (geo_state h hA) hg).2 ⟨nest h h2 (piece_sub h u hx), hc⟩

theorem last_child (hne : A ≠ G.trace.steps.length) : G.last.cell ∩ (G.child A).cell ⊆ P1487.rim (G.child A) := by
  have h1 : A < G.trace.steps.length := by omega
  obtain ⟨g, hg⟩ := step_at h h1
  rw [h.last]
  exact fun x hx => (child_side (geo_state h hA) hg).2 ⟨nest h h1 hx.1, hx.2⟩

end Pieces

/-- Place of the disk in use: not in the gap; the gap ends before the last step. -/
theorem place {e : PassageCase} {d : ℕ} (he : e.Valid d) (hh : e.hasHelper = true) {r P : ℝ} {y : TargetedSample} (h : Tested e r P y) :
    (y.aperture e r).step ≤ y.trace.steps.length ∧ y.base + innerCut e r ≤ y.trace.steps.length ∧
      (y.aperture e r).step ∉ gapSteps e r y := by
  obtain ⟨hk, hk0, -⟩ := P1930.kind_ne hh
  have R := P2012.rec_of he h
  obtain ⟨q, Q⟩ := P1930.raw_of he.1 hh h.1
  have hkind := Q.kind
  obtain ⟨c1, c2⟩ := R.cut
  have i1 := R.io₁
  have i2 := R.io₂
  have hdef : y.aperture e r = y.trace.aperture (y.trace.label y.base e.half.coordinate) (!e.half.forward)
      (if e.half.forward then y.base + outerCut e r true else y.base - outerCut e r false) := by
    unfold TargetedSample.aperture; rw [ite_eq_right hk0]
  obtain ⟨-, -, -, -, f1, f2⟩ := he
  rcases hk with hk | hk
  · have hf := f1 (.inl hk)
    simp only [hf, Bool.not_false, Bool.false_eq_true, ite_false] at hdef
    rw [hk, hdef] at hkind
    have := (P1928.past_read (hkind.resolve_right fun h => absurd h.1 (by decide))).1
    rw [← hdef] at this
    exact ⟨by omega, by omega, fun hm => by have := hm.1; omega⟩
  · have hf := f2 hk
    simp only [hf, Bool.not_true, ite_true] at hdef
    rw [hk, hdef] at hkind
    have := P1928.future_read (hkind.imp_right fun h => h.2)
    rw [← hdef] at this
    exact ⟨this.2.1, by omega, fun hm => by have h1 := hm.2; have h2 := this.1; omega⟩

/-- **Exact incidences of one drawn sample.** -/
theorem Gap7_of : CriticalFK.P2012.Gap7 := by
  intro _ red d e he r y J ht hJ hv
  have h := drew_main (red := red) (y := y) hJ
  have hcell : (drawnMain red y J).state 0 = Coloured.interiorAt red J := (P1492.sample_walk (P1491.joinedAt_exact hJ)).2.1
  have hlen : (drawnMain red y J).trace.steps.length = y.trace.steps.length := rfl
  have hclosed := P1491.cell_closed (Coloured.interiorAt red J)
  have hu : ∀ u, (drawnMain red y J).exposed u ∪ ((drawnMain red y J).child u).cell ⊆ (Coloured.interiorAt red J).cell := fun u => by
    rw [← hcell]; exact (piece_sub h u).trans (nest h (Nat.zero_le u))
  have hs : ∀ u, P1487.rim ((drawnMain red y J).state u) ⊆ (Coloured.interiorAt red J).cell := fun u => by
    rw [← hcell]; exact state_rim h u
  have hl : (drawnMain red y J).last.cell ⊆ (Coloured.interiorAt red J).cell := by
    rw [← state_ge h le_rfl, ← hcell]; exact nest h (Nat.zero_le _)
  have ha : ∀ S, usedArc red e r y J S ⊆ (Coloured.interiorAt red J).cell := fun S =>
    (P1491.arc_cell _ _ S).trans (subset_union_right.trans (hu _))
  refine ⟨closure_minimal ?_ hclosed, fun hk => closure_minimal ?_ hclosed, fun hh hq => ?_⟩
  · rintro x (((hx | hx) | hx) | hx)
    · obtain ⟨u, -, hx⟩ := mem_iUnion₂.1 hx
      exact hu u (.inl hx)
    · obtain ⟨u, -, hx⟩ := mem_iUnion₂.1 hx
      exact hu u (.inr hx)
    · rcases hx with hx | hx <;> exact hs _ (frontier_sub _ _ hx)
    · simp only [passagePieces] at hx
      split_ifs at hx
      · exact hs _ (frontier_sub _ _ hx)
      · rcases hx with hx | hx
        exacts [ha _ hx, hs _ (frontier_sub _ _ hx)]
      · rcases hx with hx | hx
        exacts [ha _ hx, hx.elim]
      · exact hx.elim
  · have hh : ¬ e.hasHelper = true := by simp [PassageCase.hasHelper, hk]
    rintro x ((((hx | hx) | hx) | hx) | hx)
    · obtain ⟨u, -, hx⟩ := mem_iUnion₂.1 hx
      exact hu u (.inl hx)
    · rcases hx with hx | hx
      · obtain ⟨u, -, hx⟩ := mem_iUnion₂.1 hx
        exact hu u (.inr hx)
      · split_ifs at hx
        exacts [hx.elim, hl hx]
    · simp only [passagePieces, ite_eq_right hh] at hx; exact hx.elim
    · simp only [passagePieces, ite_eq_right hh] at hx; exact hx.elim
    · simp only [passagePieces, ite_eq_left hk] at hx
      rcases hx with hx | hx
      · exact hs 0 (mem_iUnion.2 ⟨0, hx⟩)
      · exact hs 0 (frontier_sub _ _ hx)
  · obtain ⟨a1, a2, a3⟩ := place he hh ht
    obtain ⟨-, -, -, -, v0, vD, -⟩ := he.1
    have v0' : (0:ℝ) < e.regime.v := by exact_mod_cast v0
    have vD' : 20 * (e.regime.v:ℝ) < e.regime.D := by exact_mod_cast vD
    have hP : 0 < unitPerimeter r := by
      by_contra hn
      have := mul_nonpos_of_nonneg_of_nonpos v0'.le (not_lt.1 hn)
      linarith
    have hDP : 20 * ((e.regime.v:ℝ) * unitPerimeter r) < e.regime.D * unitPerimeter r := by
      rw [← mul_assoc]; exact mul_lt_mul_of_pos_right vD' hP
    set v := (e.regime.v:ℝ) * unitPerimeter r with hv'
    have hk0 : e.kind ≠ .initialWall := (P1930.kind_ne hh).2.2
    have gK : P506.DiskGeometry (usedDisk red e r y J) := child_geo h a1
    have hq0 : 0 < (usedDisk red e r y J).filling.1 := by
      have : (0:ℝ) < (usedDisk red e r y J).filling.1 := by linarith
      exact_mod_cast this
    have hrim : usedArc red e r y J univ = P1487.rim (usedDisk red e r y J) := arc_univ hq0 _
    have harc : ∀ S, usedArc red e r y J S ⊆ P1487.rim (usedDisk red e r y J) := fun S =>
      hrim ▸ P1491.arc_mono _ _ (subset_univ S)
    have hR := rim_child h a1
    have hC := fun {u} (h1 : u < y.trace.steps.length) (h2 : u ≠ (y.aperture e r).step) => piece_child h a1 h1 h2
    have hgap : ∀ u ∈ gapSteps e r y, u < y.trace.steps.length ∧ u ≠ (y.aperture e r).step := fun u hm =>
      ⟨hm.2.trans_le a2, fun h => a3 (h ▸ hm)⟩
    refine ⟨subset_union_right.trans (hu _), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hrim]
      refine closure_rim gK hq0 ?_
      rintro x ⟨((hx | hx) | hx) | hx, hc⟩
      · obtain ⟨u, hm, hx⟩ := mem_iUnion₂.1 hx
        exact hC (hgap u hm).1 (hgap u hm).2 ⟨.inl hx, hc⟩
      · obtain ⟨u, hm, hx⟩ := mem_iUnion₂.1 hx
        exact hC (hgap u hm).1 (hgap u hm).2 ⟨.inr hx, hc⟩
      · rcases hx with hx | hx <;> exact hR _ ⟨frontier_sub _ _ hx, hc⟩
      · simp only [passagePieces, ite_eq_right hk0, ite_eq_left hh] at hx
        rcases hx with hx | hx
        · exact harc _ hx
        · split_ifs at hx
          exacts [hR _ ⟨frontier_sub _ _ hx, hc⟩, hx.elim]
    · rw [hrim]
      refine closure_rim gK hq0 ?_
      rintro x ⟨(((hx | hx) | hx) | hx) | hx, hc⟩
      · obtain ⟨u, hm, hx⟩ := mem_iUnion₂.1 hx
        exact hC (hm.1.elim (fun h => by omega) fun h => h.2) (hm.2 hh) ⟨.inl hx, hc⟩
      · rcases hx with hx | hx
        · obtain ⟨u, hm, hx⟩ := mem_iUnion₂.1 hx
          exact hC (hm.1.elim (fun h => by omega) fun h => h.2) (hm.2 hh) ⟨.inr hx, hc⟩
        · split_ifs at hx with h1
          · exact hx.elim
          · exact last_child h a1 (fun h2 => h1 ⟨hh, h2⟩) ⟨hx, hc⟩
      · simp only [passagePieces, ite_eq_left hh] at hx
        rcases hx with hx | hx <;> exact hR _ ⟨mem_iUnion.2 ⟨0, hx⟩, hc⟩
      · simp only [passagePieces, ite_eq_left hh] at hx
        rcases hx with hx | hx
        · exact harc _ hx
        · split_ifs at hx
          exacts [hR _ ⟨frontier_sub _ _ hx, hc⟩, hx.elim]
      · simp only [passagePieces, ite_eq_right hk0] at hx
        have g0 := geo_state h (Nat.zero_le _)
        rw [hcell] at g0
        refine hR 0 ⟨?_, hc⟩
        rw [hcell]
        exact compl_rim g0 ⟨hx, hu _ (.inr hc)⟩
    · rw [hrim]
      exact closure_rim gK hq0 fun x hx => (hx.1.2 hx.2).elim
    · have := arc_near gK hq0 ((y.trace.apertureSlot (y.aperture e r).step (y.trace.label y.base e.half.coordinate)).getD 0)
        (show 0 ≤ 5 * (e.regime.v : ℝ) * unitPerimeter r by positivity)
      exact this
    · have := arc_far gK ((y.trace.apertureSlot (y.aperture e r).step (y.trace.label y.base e.half.coordinate)).getD 0)
        (show 0 ≤ 8 * (e.regime.v : ℝ) * unitPerimeter r by positivity) (by linarith)
      exact this
    · -- the slot opposite to the label
      set q := (usedDisk red e r y J).filling.1 with hq'
      have hk : q / 2 < q := by omega
      obtain ⟨p, hp⟩ := P1491.slotTrace_nonempty (usedDisk red e r y J)
        ((y.trace.apertureSlot (y.aperture e r).step (y.trace.label y.base e.half.coordinate)).getD 0 + q / 2)
      have hm : min (q/2) (q - q/2) = q/2 := by omega
      have hb : (q:ℝ) ≤ 2 * ((q/2 : ℕ):ℝ) + 1 := by exact_mod_cast (by omega : q ≤ 2 * (q/2) + 1)
      refine ⟨p, subset_closure (.inl (.inr ?_)), ?_⟩
      · simp only [passagePieces, ite_eq_left hh]
        refine .inl (mem_arc.2 ⟨q/2, hk, ?_, hp⟩)
        change min _ _ ≤ ((min (q/2) (q - q/2) : ℕ) : ℝ)
        rw [hm]
        exact (min_le_right _ _).trans (by rw [sub_mul]; linarith)
      · refine mem_arc.2 ⟨q/2, hk, ?_, hp⟩
        change _ < ((min (q/2) (q - q/2) : ℕ) : ℝ)
        rw [hm]
        linarith

end CriticalFK.P2102
#print axioms CriticalFK.P2102.Gap7_of
