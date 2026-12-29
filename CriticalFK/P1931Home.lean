import CriticalFK.P1927Stage
import CriticalFK.P1492Fit

/-! P1931: the triangle behind a slot, and the slots of a disk in terms of triangles outside of it. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1931
open I01 S03 ST1 P490 P506 P579 P1487 P1492 P1488 P1927

variable {n : ℕ+} {M : ST1.Decorated n}

/-- A point in the interior of a side. -/
theorem mid_point (i : Fin 3) : ∃ p : Triangle, barycentric p i = 0 ∧ ∀ j, j ≠ i → barycentric p j ≠ 0 := by
  fin_cases i
  · refine ⟨⟨(1/2, 1/2), by norm_num, by norm_num, by norm_num⟩, by norm_num [barycentric], fun j hj => ?_⟩
    fin_cases j <;> simp_all [barycentric]
  · refine ⟨⟨(0, 1/2), by norm_num, by norm_num, by norm_num⟩, by norm_num [barycentric], fun j hj => ?_⟩
    fin_cases j <;> (simp_all [barycentric]; try norm_num)
  · refine ⟨⟨(1/2, 0), by norm_num, by norm_num, by norm_num⟩, by norm_num [barycentric], fun j hj => ?_⟩
    fin_cases j <;> (simp_all [barycentric]; try norm_num)

/-- The base of a triangle outside of the disk is a slot, if it lies in the disk. -/
theorem rim_side {D : EmbeddedDisk M} (hD : DiskGeometry D) (hp : 0 < D.filling.1) {t : Flag n} (ht : .inl t ∉ range D.dart)
    (hc : tutteSideTrace M (bs M t) ⊆ D.cell) : ∃ i < D.filling.1, sd D i = some (bs M t) := by
  obtain ⟨p, hp0, hp1⟩ := mid_point (bi M t)
  obtain ⟨i, hi⟩ := mem_iUnion.1 (rim_of_flag hD ht ⟨⟨p, rfl⟩, hc (on_base hp0)⟩)
  obtain ⟨a, ha⟩ := bd_exists D.filling.2 hp i
  have hs : Slot D.filling.2 a := ⟨i, ha⟩
  obtain ⟨m, hm, hb⟩ := hs.lt
  obtain ⟨q, hq, -⟩ := hD.colour i a ha
  rw [slotTrace_some ha, hq] at hi
  obtain ⟨t₂, rfl⟩ : ∃ t, triangleOf M t = q := ⟨_, P70.triangleOf_triangleFlag M q⟩
  have hsd : sd D m = some (bs M t₂) := (sd_some hb).trans (congrArg some hq)
  have key : ∀ u, bs M u = bs M t₂ → ∀ p₂, flagInclusion M.1.val u p₂ = flagInclusion M.1.val t p → ∃ i < D.filling.1, sd D i = some (bs M t) := by
    intro u hu p₂ he
    obtain ⟨-, rfl | rfl⟩ := side_unique hp0 hp1 he.symm
    · exact ⟨m, hm, hu ▸ hsd⟩
    · rw [← hu, other_eq] at hsd
      have h1 := mem_flip hD (sd_mem hsd)
      rw [P70.tutteFlip_involutive] at h1
      rcases behind_last hD h1 with ⟨v, h2, h3⟩ | h2
      · rcases same_tri h2 with rfl | rfl
        · exact (ht h3).elim
        · exact (ht (has_seam hD h3).1).elim
      · exact h2
  change flagInclusion M.1.val t p ∈ tutteSideTrace M (bs M t₂) at hi
  rw [base_sides] at hi
  rcases hi with ⟨p₂, -, h2⟩ | ⟨p₂, -, h2⟩
  · exact key t₂ rfl p₂ h2
  · exact key _ (congrArg Sum.inr (P70.triangleOf_seam M t₂)) p₂ h2

/-- The triangle behind a slot. -/
theorem slot_behind {D : EmbeddedDisk M} (hD : DiskGeometry D) {i : ℕ} {s} (h : sd D i = some s) :
    ∃ t, bs M t = s ∧ .inl t ∉ range D.dart ∧ tutteSideTrace M s ⊆ D.cell := by
  obtain ⟨a, ha, e⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨q, hq, -⟩ := hD.colour i a ha
  obtain ⟨t, rfl⟩ : ∃ t, triangleOf M t = q := ⟨_, P70.triangleOf_triangleFlag M q⟩
  refine ⟨t, hq.symm.trans e, fun h1 => inner_of_has hD hq (tri_has hD (P70.triangleOf_triangleFlag M _).symm h1) ⟨i, ha⟩, ?_⟩
  rw [← sd_trace h]; exact slotTrace_cell D i

end CriticalFK.P1931
