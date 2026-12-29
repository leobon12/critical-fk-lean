import CriticalFK.I01DefsPolygonal

/-! Certificates for the total finite selectors. These lemmas do not assume
that their geometric existence tests succeed. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P506
open I01

theorem advanceCode_spec {p : ℕ} {D : S03.Disk p} (J : JoinedDisk p D)
    (c : F14.DiskCode) (T U : EmbeddedDisk (ST1.representative J.sample.1))
    (hex : ∃ w, DrawsAdvance J c T U w) :
    DrawsAdvance J c T U (advanceCode J c T U) := by
  have h : ∃ l, ∃ w : PolygonalCode, w.length = l ∧ DrawsAdvance J c T U w := by
    obtain ⟨w, hw⟩ := hex
    exact ⟨w.length, w, rfl, hw⟩
  have he : ∃ k, ∃ w : PolygonalCode, Encodable.decode k = some w ∧
      w.length = Nat.find h ∧ DrawsAdvance J c T U w := by
    obtain ⟨w, hl, hw⟩ := Nat.find_spec h
    exact ⟨Encodable.encode w, w, Encodable.encodek w, hl, hw⟩
  obtain ⟨w, hd, hl, hw⟩ := Nat.find_spec he
  simpa only [advanceCode, dif_pos h, dif_pos he, hd, Option.getD_some] using hw

theorem advanceCode_minimal {p : ℕ} {D : S03.Disk p} (J : JoinedDisk p D)
    (c : F14.DiskCode) (T U : EmbeddedDisk (ST1.representative J.sample.1))
    {w : PolygonalCode} (hw : DrawsAdvance J c T U w) :
    (advanceCode J c T U).length ≤ w.length := by
  have h : ∃ l, ∃ w : PolygonalCode, w.length = l ∧ DrawsAdvance J c T U w :=
    ⟨w.length, w, rfl, hw⟩
  have he : ∃ k, ∃ w : PolygonalCode, Encodable.decode k = some w ∧
      w.length = Nat.find h ∧ DrawsAdvance J c T U w := by
    obtain ⟨w, hl, hw⟩ := Nat.find_spec h
    exact ⟨Encodable.encode w, w, Encodable.encodek w, hl, hw⟩
  obtain ⟨v, hd, hl, hv⟩ := Nat.find_spec he
  simpa only [advanceCode, dif_pos h, dif_pos he, hd, Option.getD_some, hl] using
    Nat.find_min' h ⟨w, rfl, hw⟩

theorem advanceCode_eq_nil_of_no_drawing {p : ℕ} {D : S03.Disk p}
    (J : JoinedDisk p D) (c : F14.DiskCode)
    (T U : EmbeddedDisk (ST1.representative J.sample.1))
    (h : ¬ ∃ w, DrawsAdvance J c T U w) : advanceCode J c T U = [] := by
  have hn : ¬ ∃ l, ∃ w : PolygonalCode, w.length = l ∧ DrawsAdvance J c T U w := by
    rintro ⟨l, w, _, hw⟩
    exact h ⟨w, hw⟩
  simp only [advanceCode, dif_neg hn]

theorem embeddedSplit_certificate {n : ℕ+} {M : ST1.Decorated n}
    {c : F14.DiskCode} {T : EmbeddedDisk M} {q}
    (h : embeddedSplit c T = some q) : IsEmbeddedSplit c T q.1 q.2 := by
  unfold embeddedSplit at h
  split at h <;> rename_i hex
  · cases Option.some.inj h
    exact hex.choose_spec
  · contradiction

theorem embeddedSplit_spec {n : ℕ+} {M : ST1.Decorated n}
    (c : F14.DiskCode) (T : EmbeddedDisk M)
    (h : ∃ D E, IsEmbeddedSplit c T D E) :
    ∃ q, embeddedSplit c T = some q ∧ IsEmbeddedSplit c T q.1 q.2 := by
  have hq : ∃ q : EmbeddedDisk M × EmbeddedDisk M, IsEmbeddedSplit c T q.1 q.2 := by
    obtain ⟨D, E, h⟩ := h
    exact ⟨⟨D, E⟩, h⟩
  exact ⟨hq.choose, by simp only [embeddedSplit, dif_pos hq], hq.choose_spec⟩

theorem embeddedSegment_nonempty {n : ℕ+} {M : ST1.Decorated n}
    (p fuel : ℕ) (c : F14.DiskCode) (T : EmbeddedDisk M) :
    embeddedSegment p fuel c T ≠ [] := by
  cases fuel
  · simp [embeddedSegment]
  · simp only [embeddedSegment]
    split
    · cases retainedEmbedding c T <;> simp
    · simp

theorem embeddedSegment_length_le {n : ℕ+} {M : ST1.Decorated n}
    (p fuel : ℕ) (c : F14.DiskCode) (T : EmbeddedDisk M) :
    (embeddedSegment p fuel c T).length ≤ fuel + 1 := by
  induction fuel generalizing c T with
  | zero => simp [embeddedSegment]
  | succ fuel ih =>
    simp only [embeddedSegment]
    split
    · cases retainedEmbedding c T with
      | none => simp
      | some U => simpa only [List.length_cons] using Nat.add_le_add_right (ih c.retained U) 1
    · simp

theorem no_exact_joined_point (D : S03.Disk 0) (J : JoinedDisk 0 D) : ¬ J.Exact := by
  intro h
  obtain ⟨i, _, _⟩ := h.2.2.2.2
  exact Fin.elim0 i

theorem joinedDisk_zero (D : S03.Disk 0) : joinedDisk D = none := by
  have hn : ¬ ∃ J : JoinedDisk 0 D, J.Exact := by
    rintro ⟨J, h⟩
    exact no_exact_joined_point D J h
  simp only [joinedDisk, dif_neg hn]

#print axioms advanceCode_spec
#print axioms embeddedSegment_length_le
#print axioms joinedDisk_zero

end CriticalFK.P506
