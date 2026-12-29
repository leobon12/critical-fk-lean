import CriticalFK.P1697Marks

/-! P1791: an explored caller e is fresh exactly if the code lists the mark (e, 0); its source index is then a coordinate of the chart.
One sample. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1791
open I01 P1337 P1697

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks} {e : S12.Address}

/-- **Fresh callers and the marks of the code.** -/
theorem fresh_iff_mark (hR : c.Realized x P m) (he : Explored c e) {d} (hd : mosaicCaller x e = some d)
    (hall : ∀ r ∈ mosaicRequests c.key.requests, ∃ d, mosaicCaller x r.address = some d) :
    d.fresh = true ↔ (e, 0) ∈ c.key.marks := by
  have hm : c.key.marks = chartMarkKeys x c.key.requests := (congrArg (fun c : FiniteChartCode => c.key.marks) hR.2).symm
  obtain ⟨r, hr, hr'⟩ := List.mem_filterMap.1 he
  obtain ⟨rfl, -⟩ := explores_some hr'
  rw [hm]
  constructor
  · intro hf
    obtain ⟨b, -, -, -, h1⟩ := birth_of (apart_of hR.1 hr) hd
    refine List.mem_dedup.2 (List.mem_flatMap.2 ⟨r, hr, ?_⟩)
    have h2 : (r.address, 0) ∈ callerMarkKeys x r.address := by simp [callerMarkKeys, h1.1 hf]
    unfold explores at hr'
    split at hr'
    · cases hr'
    · cases hr'
    · rename_i h3 h4
      split
      · exact (h3 _ rfl).elim
      · exact (h4 _ _ rfl).elim
      · exact h2
  · intro h
    obtain ⟨q, hq, h1⟩ := List.mem_flatMap.1 (List.mem_dedup.1 h)
    have h2 : (r.address, 0) ∈ callerMarkKeys x q.address := by
      split at h1
      · cases h1
      · cases h1
      · exact h1
    have h3 : r.address = poolBirth x q.address := by
      simp only [callerMarkKeys, List.mem_cons, Prod.mk.injEq, and_true, Option.mem_toList, Option.map_eq_some_iff] at h2
      rcases h2 with h2 | ⟨_, _, _, h2⟩
      · exact h2
      · cases h2
    obtain ⟨d', hd'⟩ := hall q hq
    obtain ⟨J, b, h4, h5, -⟩ := P964.last_fresh q.address hd'
    have h6 := P964.poolBirth_eq hd' (apart_of hR.1 hq) h4
    have h7 := h4.fresh
    rw [← h6, ← h3, hd] at h7
    simpa using h7

/-- The place of the mark among the axes. -/
theorem mark_axis (h : (e, 0) ∈ c.key.marks) : ∃ i, ∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks) (d), mosaicCaller x e = some d →
    (finiteScales c x P m).1 i = (d.sourceIndex : ℝ) / P := by
  have hk : S12.CoordinateKey.freshMark (Encodable.encode e) 0 ∈ c.key.schema.first :=
    List.mem_append_right _ (List.mem_map.2 ⟨(e, 0), h, rfl⟩)
  have hi := List.idxOf_lt_length_iff.mpr hk
  have he : c.key.schema.first[(⟨_, hi⟩ : Fin c.key.schema.first.length)] = .freshMark (Encodable.encode e) 0 := List.getElem_idxOf hi
  refine ⟨_, fun x P m d hd => (dite_eq_left hi).trans ?_⟩
  simp only [chartCoordinates]
  rw [he]
  simp [birthMarkValue, hd]

end CriticalFK.P1791
#print axioms CriticalFK.P1791.fresh_iff_mark
#print axioms CriticalFK.P1791.mark_axis
