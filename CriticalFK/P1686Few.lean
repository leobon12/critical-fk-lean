import CriticalFK.P1686Off
import CriticalFK.P1630Plan
import CriticalFK.P865Labels

/-! P1686: the slots with a role (`P1630.Taboo`) lie in a list whose length is bounded by the code. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1686
open I01 S03 P872 P873 P865 P1343 P875
open P880 (distinguishedSlots markEnds endSlots)

variable {x : PalmSample} {P : ℝ} {m : MosaicMarks}

theorem total_none {l : List ℕ} {v : ℕ} (h : v ∉ l) : total l (Finsupp.single v 1) = 0 := by
  rw [P876.total_single, List.count_eq_zero_of_not_mem h]; simp

theorem total_one {l : List ℕ} (hl : l.Nodup) {v : ℕ} (h : v ∈ l) : total l (Finsupp.single v 1) = 1 := by
  rw [P876.total_single, List.count_eq_one_of_mem hl h]; simp

/-- What one step glues: at most three slots. -/
theorem glued_step {k : ℕ} {y : FiniteSample k} {z : PeelState (ST1.representative y.1.1)}
    {e : PeelEvent (ST1.representative y.1.1)} (h : IsPeelEvent y z e) (hx : Exact z.disk)
    (hS : P874.Split z e.child e.after.disk (exposedOperation y z e)) (lo hi : ℕ) :
    ∃ L : List ℕ, L.length ≤ 3 ∧ ∀ v, v ∈ z.disk.boundary ++ P1343.slots (facePanel y z e) lo hi true →
      v ∉ e.after.disk.boundary → v ∉ e.child.boundary → v ∈ L := by
  have nd := P656.boundary_nodup _ h.1.1
  cases hs : e.step with
  | bridge s j =>
    obtain ⟨d, -, -, -, H⟩ := P1683.bridge_total h hs
    refine ⟨[d, z.frame.active], by simp, fun v hv h1 h2 => ?_⟩
    have hP : facePanel y z e = emptyPanel _ := by unfold facePanel; rw [hs]
    have he : P1343.slots (facePanel y z e) lo hi true = [] := by
      rw [hP]; simp [P1343.slots, RingPanel.interface, emptyPanel]
    rw [he, List.append_nil] at hv
    have := H (Finsupp.single v 1)
    rw [total_one nd hv, total_none h1, total_none h2, Finsupp.single_apply, Finsupp.single_apply] at this
    by_contra hn
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    rw [ite_eq_right hn.1, ite_eq_right hn.2] at this
    omega
  | face s runs =>
    have hF := event_face h hs
    obtain ⟨ρ, -, H⟩ := P1646.face_ring h.1.1 hs hF (P874.valid_pos h.1)
    refine ⟨[z.frame.active, ρ], by simp, fun v hv h1 h2 => ?_⟩
    rcases List.mem_append.1 hv with hv | hv
    · have := P1683.face_total h hx hS hs (Finsupp.single v 1)
      rw [total_one nd hv, total_none h1, Finsupp.single_apply] at this
      by_contra hn
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
      rw [ite_eq_right hn.1] at this
      have h0 : 0 ≤ ∑ i ∈ Finset.range (runs.length - 1), (Finsupp.single v (1:ℤ)) (e.after.disk.boundary[i]?.getD 0) :=
        Finset.sum_nonneg fun i _ => by rw [Finsupp.single_apply]; split_ifs <;> simp
      omega
    · obtain ⟨i, ⟨-, -, ho⟩, hl⟩ := mem_slots.1 hv
      obtain ⟨R, S, hR, -, -, -, -, hf, -⟩ := H.ex
      have h3 := hR.lt i ho
      rw [hf i ho] at hl
      have hl := Option.some.inj hl
      by_cases h0 : R i = 0
      · rw [ite_eq_left h0] at hl; simp [hl]
      · rw [ite_eq_right h0] at hl
        have h4 : R i - 1 < e.after.disk.boundary.length := by
          have := hF.2.2.1
          have := P874.valid_pos h.1
          rw [P656.boundary_length]; omega
        rw [List.getElem?_eq_getElem h4, Option.getD_some] at hl
        exact absurd (hl ▸ List.getElem_mem h4) h1

theorem glued_piece {q : MosaicRequests} {i : ℕ} {r : MosaicRequest} (hi : q[i]? = some r)
    (hv : (readMosaicPiece x P q m i r).Valid P q m) (hr : r.isJump = true) :
    ∃ L : List ℕ, L.length ≤ 3 ∧ ∀ z e v, (readMosaicPiece x P q m i r).before = some z →
      e ∈ (readMosaicPiece x P q m i r).events → v ∈ z.disk.boundary ++ sliceLabels (readMosaicPiece x P q m i r) true →
      v ∉ e.after.disk.boundary → v ∉ e.child.boundary → v ∈ L := by
  obtain ⟨z, e, hz, he, hb, hev⟩ := jump_before hi hr hv
  obtain ⟨c, hc⟩ := P1118.caller_of_state hz
  obtain ⟨z', hz', hpe, hx, hS, -⟩ := step_data hc he
  cases hz.symm.trans hz'
  have hP : (readMosaicPiece x P q m i r).panel = facePanel x.2.1 z e :=
    P1312.panel_of (by intro t u h; rw [request_eq] at h; subst h; cases hr) hb hev
  obtain ⟨L, h1, h2⟩ := glued_step hpe hx hS (readMosaicPiece x P q m i r).outerStart (readMosaicPiece x P q m i r).outerStop
  refine ⟨L, h1, fun z1 e1 v h3 h4 h5 h6 h7 => ?_⟩
  cases hb.symm.trans h3
  rw [hev, List.mem_singleton] at h4
  subst h4
  refine h2 v ?_ h6 h7
  rw [← hP]; exact h5

/-- The bound. -/
def few (c : FiniteChartCode) : ℕ := 1 + ends c + (mosaicRequests c.key.requests).length * 3 +
  (mosaicRequests c.key.requests).length * 1

theorem taboo_few {c : FiniteChartCode} (hx : c.Realized x P m) :
    ∃ L : List ℕ, L.length ≤ few c ∧ ∀ v, P1630.Taboo c x P m v → v ∈ L := by
  have A := fine_of hx.1
  have g : ∀ i, ∃ L : List ℕ, L.length ≤ 3 ∧ ∀ r, (mosaicRequests c.key.requests)[i]? = some r → r.isJump = true →
      ∀ z e v, (readMosaicPiece x P (mosaicRequests c.key.requests) m i r).before = some z →
      e ∈ (readMosaicPiece x P (mosaicRequests c.key.requests) m i r).events →
      v ∈ z.disk.boundary ++ sliceLabels (readMosaicPiece x P (mosaicRequests c.key.requests) m i r) true →
      v ∉ e.after.disk.boundary → v ∉ e.child.boundary → v ∈ L := by
    intro i
    by_cases h : ∃ r, (mosaicRequests c.key.requests)[i]? = some r ∧ r.isJump = true
    · obtain ⟨r, hr, hj⟩ := h
      obtain ⟨L, h1, h2⟩ := glued_piece hr (A.valid i r hr) hj
      refine ⟨L, h1, fun r' hr' _ => ?_⟩
      cases hr.symm.trans hr'
      exact h2
    · exact ⟨[], by simp, fun r hr hj => (h ⟨r, hr, hj⟩).elim⟩
  choose G hG1 hG2 using g
  refine ⟨((0 :: distinguishedSlots c x P m) ++ (List.range (mosaicRequests c.key.requests).length).flatMap G) ++
    (mosaicRequests c.key.requests).flatMap fun r => ((mosaicCaller x r.address).bind (·.disk.boundary[0]?)).toList, ?_, ?_⟩
  · have h1 := distinguished_le hx
    have h2 := flatMap_le (List.range (mosaicRequests c.key.requests).length) G 3 fun i _ => hG1 i
    have h3 := flatMap_le (mosaicRequests c.key.requests) (fun r => ((mosaicCaller x r.address).bind (·.disk.boundary[0]?)).toList)
      1 fun r _ => by cases ((mosaicCaller x r.address).bind (·.disk.boundary[0]?)) <;> simp
    rw [List.length_range] at h2
    simp only [List.length_append, List.length_cons]
    unfold few; omega
  · have dist : ∀ {v}, v ∈ distinguishedSlots c x P m → v ∈ ((0 :: distinguishedSlots c x P m) ++
        (List.range (mosaicRequests c.key.requests).length).flatMap G) ++ (mosaicRequests c.key.requests).flatMap
        fun r => ((mosaicCaller x r.address).bind (·.disk.boundary[0]?)).toList := fun h =>
      List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ h))
    have mark : ∀ {k v}, k ∈ c.key.marks → v ∈ markEnds x k → v ∈ distinguishedSlots c x P m := fun h1 h2 =>
      List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, h1, h2⟩))
    intro v hv
    rcases hv with ((⟨p, hp, z, hz, hv⟩ | ⟨p, hp, hj, z, hz, e, he, h1, h2, h3⟩ | ⟨k, hk, d, hd, hv⟩) | ⟨k, hk, d, hd, hv⟩) | ⟨r, hr, d, hd, hv⟩
    · refine dist (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, ?_⟩)))
      refine List.mem_append_left _ (List.mem_flatMap.2 ⟨z, ?_, ?_⟩)
      · rcases hz with hz | hz <;> simp [hz]
      · rcases hv with rfl | rfl <;> simp
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hp
      obtain ⟨r, hr, rfl⟩ := piece_get hi
      rw [request_eq] at hj
      refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, ?_, hG2 i r hr hj z e v hz he h1 h2 h3⟩))
      exact List.mem_range.2 (List.getElem?_eq_some_iff.1 hr).1
    · rcases hv with rfl | ⟨j, hj, hv⟩
      · unfold FanCaller.active
        cases h : d.disk.boundary[d.sourceIndex]? with
        | none => simp
        | some v =>
          refine dist (mark hk ?_)
          unfold markEnds
          simp [hd, h]
      · refine dist (mark hk ?_)
        unfold markEnds
        simp [hd, hj, hv]
    · refine dist (mark hk ?_)
      unfold markEnds endSlots
      rw [← List.head?_eq_getElem?] at hv
      simp [hd, hv]
    · exact List.mem_append_right _ (List.mem_flatMap.2 ⟨r, hr, by simp [hd, hv]⟩)

/-- A long list without repetition has a slot without a role. -/
theorem exists_free {c : FiniteChartCode} (hx : c.Realized x P m) {l : List ℕ} (hl : l.Nodup) (h : few c < l.length) :
    ∃ v ∈ l, ¬ P1630.Taboo c x P m v := by
  obtain ⟨L, h1, h2⟩ := taboo_few hx
  obtain ⟨v, hv, hn⟩ := exists_regular hl (h1.trans_lt h)
  exact ⟨v, hv, fun h => hn (h2 v h)⟩

end CriticalFK.P1686
#print axioms CriticalFK.P1686.exists_free
