import CriticalFK.P874Flags
import CriticalFK.P489Fiber
import CriticalFK.P84Labels

/-! P874: the flags inside of the cell of a disk are exactly its crossed darts,
so their number is twice the volume. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P874
open I01 S03

variable {n : ℕ+} {M : ST1.Decorated n}

theorem triangle_flags {u v : ST1.Flag n} (h : triangleOf M u = triangleOf M v) :
    v = u ∨ v = seam M u := by
  have h1 : ∀ a b, Relation.EqvGen (fun t u : ST1.Flag n => seam M t = u) a b →
      b = a ∨ b = seam M a := by
    intro a b h
    induction h with
    | rel a b h => exact Or.inr h.symm
    | refl a => exact Or.inl rfl
    | symm a b _ ih =>
      rcases ih with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (P70.seam_involutive M a).symm
    | trans a b c _ _ ih ih' =>
      rcases ih with rfl | rfl <;> rcases ih' with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inl (P70.seam_involutive M a)
  exact h1 u v (Quotient.exact h)

theorem next_flag {t u : ST1.Flag n} (h : tutteNext M (.inl u) = .inl t) : t = seam M u := by
  unfold tutteNext at h
  simp only at h
  split_ifs at h
  exact (Sum.inl.inj h).symm

/-- Both flags of an inner triangle are darts of the disk. -/
theorem Good.has_seam {D : EmbeddedDisk M} (hD : Good D) {u : ST1.Flag n}
    {a : DiskDart D.filling.2} (ha : D.dart a = .inl u) : Has D (seam M u) := by
  have hc := (hD.1 a).2 ⟨u, ha⟩
  have hs : ¬ P490.Slot D.filling.2 a := fun h => h.uncrossed hc
  obtain ⟨h3, h | h | h⟩ := P490.triangle hs
  · obtain ⟨t, ht⟩ := (hD.1 _).1 h.2.1
    refine ⟨_, ht.trans ?_⟩
    rw [next_flag (t := t) (u := u) (by rw [← ha, ← hD.2 a hc, ht])]
  · obtain ⟨t, ht⟩ := (hD.1 _).1 h.2.2
    refine ⟨_, ht.trans ?_⟩
    have := next_flag (M := M) (t := u) (u := t) (by rw [← ht, ← hD.2 _ h.2.2, h3, ha])
    rw [this, P70.seam_involutive M t]
  · exact absurd hc h.1

theorem Good.flags_iff {D : EmbeddedDisk M} (hD : Good D) (t : ST1.Flag n) :
    t ∈ D.flags ↔ Has D t := by
  refine ⟨?_, hD.flag_mem⟩
  rintro ⟨a, -, u, ha, hu⟩
  rcases triangle_flags hu with rfl | rfl
  · exact ⟨a, ha⟩
  · exact hD.has_seam ha

/-- The centre of a flag. -/
def centre : ST1.Triangle := ⟨(1/3, 1/3), by norm_num [ST1.triangleSet]⟩

theorem centre_pos (i : Fin 3) : ST1.barycentric centre i ≠ 0 := by
  fin_cases i <;> norm_num [ST1.barycentric, centre]

theorem centre_flag {σ : ST1.Rotation n} {t u : ST1.Flag n} {p : ST1.Triangle}
    (h : ST1.flagInclusion σ t centre = ST1.flagInclusion σ u p) : p = centre ∧ u = t :=
  P489.fiber (fun s => s) (fun i hi => absurd hi (centre_pos i)) h

theorem trace_centre {s : TutteSide M} {t : ST1.Flag n} :
    ST1.flagInclusion M.1.val t centre ∉ tutteSideTrace M s := by
  intro h
  rcases s with u | q
  · obtain ⟨p, hp, he⟩ := h
    rw [(centre_flag he.symm).1] at hp
    exact centre_pos 1 hp
  · rcases h with ⟨p, hp, he⟩ | ⟨p, hp, he⟩
    · rw [(centre_flag he.symm).1] at hp
      exact centre_pos _ hp
    · rw [(centre_flag he.symm).1] at hp
      exact centre_pos _ hp

theorem Good.inside_iff {D : EmbeddedDisk M} (hD : Good D) (t : ST1.Flag n) :
    range (ST1.flagInclusion M.1.val t) ⊆ D.cell ↔ Has D t := by
  refine ⟨fun h => ?_, hD.range_subset⟩
  rcases h ⟨centre, rfl⟩ with (h | h) | h
  · obtain ⟨u, hu, p, hp⟩ := mem_iUnion₂.mp h
    rw [← (centre_flag hp.symm).2]
    exact (hD.flags_iff u).1 hu
  · obtain ⟨a, ha⟩ := mem_iUnion.mp h
    exact (trace_centre ha).elim
  · have h1 := (centre_flag h.2).1
    have h2 : ∀ i : Fin 3, ∃ j, ST1.barycentric (ST1.triangleCorner i) j = 0 := by
      intro i
      fin_cases i
      · exact ⟨1, by simp [P489.bary_corner]⟩
      · exact ⟨0, by simp [P489.bary_corner]⟩
      · exact ⟨0, by simp [P489.bary_corner]⟩
    obtain ⟨j, hj⟩ := h2 (if D.blue then 0 else 2)
    rw [h1] at hj
    exact (centre_pos j hj).elim

theorem Good.card_inside {D : EmbeddedDisk M} (hD : Good D) (hi : Function.Injective D.dart) :
    (Finset.univ.filter (fun t : ST1.Flag n =>
      range (ST1.flagInclusion M.1.val t) ⊆ D.cell)).card = 2 * diskVolume D.filling.2 := by
  rw [← P84.crossed_card D.filling.2, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  symm
  refine Nat.card_congr (Equiv.ofBijective
    (fun a : {d : DiskDart D.filling.2 // diskCrossed D.filling.2 d} =>
      (⟨((hD.1 a.1).1 a.2).choose, (hD.inside_iff _).2 ⟨a.1, ((hD.1 a.1).1 a.2).choose_spec⟩⟩ :
        {t : ST1.Flag n // range (ST1.flagInclusion M.1.val t) ⊆ D.cell})) ⟨?_, ?_⟩)
  · intro a b hab
    have h1 := ((hD.1 a.1).1 a.2).choose_spec
    have h2 := ((hD.1 b.1).1 b.2).choose_spec
    have h3 := congrArg Subtype.val hab
    dsimp only at h3
    exact Subtype.ext (hi (h1.trans ((congrArg Sum.inl h3).trans h2.symm)))
  · rintro ⟨t, ht⟩
    obtain ⟨a, ha⟩ := (hD.inside_iff t).1 ht
    have hc := (hD.1 a).2 ⟨t, ha⟩
    refine ⟨⟨a, hc⟩, Subtype.ext ?_⟩
    exact Sum.inl.inj (((hD.1 a).1 hc).choose_spec.symm.trans ha)

end CriticalFK.P874
