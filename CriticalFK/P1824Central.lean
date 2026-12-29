import CriticalFK.P1824Vertex
import CriticalFK.P1378Ring

/-! P1824: every flag of the central ring has a corner in one of the two root disks (exact). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1824
open I01 S03 S08 P872 ST1

theorem base_some {k l : ℕ} {w : RingWord k l} {D : Disk k} {E : Disk l} {i : Fin (k + l)} {b} (h : ringBase w D E i = some b) :
    (∃ a, b = .inl (.inl a)) ∨ ∃ a, b = .inl (.inr a) := by
  unfold ringBase at h
  split_ifs at h
  · obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.1 h; exact Or.inl ⟨a, rfl⟩
  · obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.1 h; exact Or.inr ⟨a, rfl⟩

/-- A corner of a flag on the base of its triangle. -/
theorem base_corner {n : ℕ+} {M : Decorated n} {t : ST1.Flag n} {q : TutteTriangle M} (h : triangleOf M t = q) :
    flagInclusion M.1.val t (triangleCorner (if !decide (t.1.1 ∈ M.2) then 2 else 0)) ∈ tutteSideTrace M (.inr q) := by
  rw [base_trace h]
  refine Or.inl ⟨_, ?_, rfl⟩
  by_cases ho : t.1.1 ∈ M.2 <;> simp [ho, barycentric, triangleCorner]

/-- **A flag of the central ring has a corner in a root disk.** -/
theorem central_corner {x : PalmSample} {pair} (hp : embeddedCut (markedLoop x) = some pair) {lo hi : ℕ} {t}
    (ht : t ∈ (centralPanel x).sliceFlags lo hi) :
    ∃ y ∈ range (flagInclusion (representative x.2.1.1.1).1.val t), Corner (representative x.2.1.1.1) y ∧
      (y ∈ pair.1.cell ∨ y ∈ pair.2.cell) := by
  unfold embeddedCut at hp
  obtain ⟨q, hq, hp⟩ := Option.bind_eq_some_iff.mp hp
  split_ifs at hp with hex
  cases Option.some.inj hp
  obtain ⟨g1, g2, g3, g4⟩ := hex.choose_spec
  have key : ∃ i u, hex.choose (.inl u) = .inr (i, q.1.val i) ∧
      triangleOf (representative x.2.1.1.1) t = triangleOf (representative x.2.1.1.1) u := by
    have e : centralPanel x = ⟨palmBlue x + palmRed x, palmBlue x, (fun i => ((List.ofFn q.1.val).take (i.val+1)).count true - 1),
        (fun i => crossedFlag (hex.choose.symm (.inr (i,q.1.val i)))),
        (fun i => (S03.ringBase q.1 q.2.1 q.2.2 i).map (fun a => sideNumber (hex.choose.symm a))), q.1.val⟩ := by
      unfold centralPanel
      dsimp only
      rw [show selectedCut (markedLoop x) (palmBlue x) (palmRed x) = some q from hq]
      exact dite_eq_left hex
    rw [e] at ht
    obtain ⟨i, -, -, u, hu, htu⟩ := ht
    refine ⟨i, u, ?_, htu⟩
    change crossedFlag (hex.choose.symm (.inr (i,q.1.val i))) = some u at hu
    cases hd : hex.choose.symm (.inr (i,q.1.val i)) with
    | inr q' => rw [hd] at hu; simp [crossedFlag] at hu
    | inl u' =>
      rw [hd] at hu
      cases hu
      rw [← hd, Equiv.apply_symm_apply]
  obtain ⟨i, u, hu, htu⟩ := key
  -- the base of the triangle
  have h1 := g2 (.inl u)
  rw [hu] at h1
  have h2 : ringNext q.1 q.2.1 q.2.2 (.inr (i, q.1.val i)) = .inr (i, !q.1.val i) := by
    change (if q.1.val i = q.1.val i then _ else _) = _
    rw [ite_eq_left rfl]
  rw [h2] at h1
  have hbase : ∃ b, ringBase q.1 q.2.1 q.2.2 i = some b ∧
      hex.choose.symm b = .inr (triangleOf (representative x.2.1.1.1) u) := by
    by_cases hf : P70.firstFlag (representative (markedLoop x).map) u
    · rw [P70.tutteNext_first _ _ hf] at h1
      have h3 := g2 (.inl (seam (representative (markedLoop x).map) u))
      rw [h1] at h3
      have h4 : ringNext q.1 q.2.1 q.2.2 (.inr (i, !q.1.val i)) = (ringBase q.1 q.2.1 q.2.2 i).getD (.inr (i, !q.1.val i)) := by
        change (if (!q.1.val i) = q.1.val i then _ else _) = _
        rw [ite_eq_right (by simp)]
      rw [h4, P70.tutteNext_second _ _ (by rw [P70.firstFlag_seam]; exact not_not.2 hf), P70.triangleOf_seam] at h3
      cases hb : ringBase q.1 q.2.1 q.2.2 i with
      | none =>
        rw [hb, Option.getD_none] at h3
        obtain ⟨s, hs⟩ := (g3 (.inr (triangleOf (representative (markedLoop x).map) u))).2 (by rw [h3]; trivial)
        cases hs
      | some b =>
        rw [hb, Option.getD_some] at h3
        exact ⟨b, rfl, by rw [← h3, Equiv.symm_apply_apply]; rfl⟩
    · rw [P70.tutteNext_second _ _ hf] at h1
      obtain ⟨s, hs⟩ := (g3 (.inr (triangleOf (representative (markedLoop x).map) u))).2 (by rw [h1]; trivial)
      cases hs
  obtain ⟨b, hb, hbq⟩ := hbase
  -- a corner of the base
  let y := flagInclusion (representative x.2.1.1.1).1.val t (triangleCorner (if !decide (t.1.1 ∈ (representative x.2.1.1.1).2) then 2 else 0))
  have hy : y ∈ tutteSideTrace (representative x.2.1.1.1) (hex.choose.symm b) := by
    rw [hbq]; exact base_corner htu
  refine ⟨y, mem_range_self _, ⟨t, _, rfl⟩, ?_⟩
  rcases base_some hb with ⟨d, rfl⟩ | ⟨d, rfl⟩
  · exact Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨d, hy⟩)))
  · exact Or.inr (Or.inl (Or.inr (mem_iUnion.2 ⟨d, hy⟩)))

end CriticalFK.P1824
#print axioms CriticalFK.P1824.central_corner
