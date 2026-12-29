import CriticalFK.P1766Iso
import CriticalFK.P1766Ring
import CriticalFK.P1158Read

/-! P1766: the two root disks of two samples with the same outside correspond, if D lies in one of them. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1766
open S03 S48 I01 P490 P1158 P659

variable {x x' : PalmSample} {D : ED x} {D' : ED x'} {ρ : Sd x → Sd x' → Prop}
  {c c' : P191.CutCode} {e : Sd x ≃ RingDart c.2.2.1 c.2.2.2} {e' : Sd x' ≃ RingDart c'.2.2.1 c'.2.2.2}

theorem cut_at {y : PalmSample} {c : P191.CutCode} {e : Sd y ≃ RingDart c.2.2.1 c.2.2.2}
    (h : CutDarts ⟨⟨ST4.size y.1, y.2.1.1⟩, (markedLoop y).loop, false⟩ y.2.2 c e) : CutAt c.2.1 c.2.2.1 c.2.2.2 e y.2.2 := by
  obtain ⟨-, hp, -, -, hf, hn, hc, i, hi, h0⟩ := h
  refine ⟨hp, hf, hn, hc, h0.trans ?_⟩
  rw [show i = ⟨0, hp⟩ from Fin.ext hi]

theorem side_inj (c : P191.CutCode) (s : Bool) : Function.Injective (sideDart c s) := by
  cases s
  · exact Sum.inl_injective.comp Sum.inl_injective
  · exact Sum.inl_injective.comp Sum.inr_injective

/-- A dart is on the ring or in exactly one of the two disks. -/
theorem split_darts {y : PalmSample} {c : P191.CutCode} {e : Sd y ≃ RingDart c.2.2.1 c.2.2.2} (hp : 0 < c.1.1 + c.1.2) (a : Sd y) (s : Bool) :
    a ∈ rg (ringDisk e y.2.2 s) ↔ a ∉ rg (ringDisk e y.2.2 !s) ∧ ∀ j b, a ≠ rd e hp j b := by
  have hr : ∀ s, a ∈ rg (ringDisk e y.2.2 s) ↔ ∃ d, e a = sideDart c s d := fun s =>
    ⟨fun ⟨d, hd⟩ => ⟨d, by rw [← hd]; exact e.apply_symm_apply _⟩, fun ⟨d, hd⟩ => ⟨d, (e.symm_apply_eq).2 hd.symm⟩⟩
  have hq : (∀ j b, a ≠ rd e hp j b) ↔ ∀ q, e a ≠ .inr q := by
    constructor
    · rintro h ⟨i, b⟩ hq
      refine h i.val b ?_
      rw [rd, Equiv.eq_symm_apply, hq]
      exact congrArg Sum.inr (Prod.ext (Fin.ext (Nat.mod_eq_of_lt i.isLt).symm) rfl)
    · intro h j b hj
      exact h _ ((Equiv.eq_symm_apply e).1 hj)
  have hs : ∀ (q : RingDart c.2.2.1 c.2.2.2) (s : Bool), (∃ d, q = sideDart c s d) ↔
      Sum.elim (Sum.elim (fun _ => some false) fun _ => some true) (fun _ => none) q = some s := by
    rintro ((d | d) | q) s <;> cases s <;> simp only [Sum.elim_inl, Sum.elim_inr]
    · exact ⟨fun _ => trivial, fun _ => ⟨d, rfl⟩⟩
    · exact ⟨fun ⟨b, hb⟩ => by simp [sideDart] at hb, fun h => by simp at h⟩
    · exact ⟨fun ⟨b, hb⟩ => by simp [sideDart] at hb, fun h => by simp at h⟩
    · exact ⟨fun _ => trivial, fun _ => ⟨d, rfl⟩⟩
    · exact ⟨fun ⟨b, hb⟩ => by simp [sideDart] at hb, fun h => by simp at h⟩
    · exact ⟨fun ⟨b, hb⟩ => by simp [sideDart] at hb, fun h => by simp at h⟩
  rw [hr, hr, hq, hs, hs]
  rcases e a with (d | d) | q <;> cases s <;> simp

theorem side_slots (hp : c'.1.1 = c.1.1 ∧ c'.1.2 = c.1.2)
    (hs : (∀ i a a', boundaryDart c.2.2.1 i = some a → boundaryDart c'.2.2.1 i = some a' → ρ (e.symm (.inl (.inl a))) (e'.symm (.inl (.inl a')))) ∧
      ∀ i a a', boundaryDart c.2.2.2 i = some a → boundaryDart c'.2.2.2 i = some a' → ρ (e.symm (.inl (.inr a))) (e'.symm (.inl (.inr a'))))
    (s : Bool) : (ringDisk e' x'.2.2 s).filling.1 = (ringDisk e x.2.2 s).filling.1 ∧
      ∀ i b b', boundaryDart (ringDisk e x.2.2 s).filling.2 i = some b → boundaryDart (ringDisk e' x'.2.2 s).filling.2 i = some b' →
        ρ ((ringDisk e x.2.2 s).dart b) ((ringDisk e' x'.2.2 s).dart b') := by
  cases s
  · exact ⟨hp.1, hs.1⟩
  · exact ⟨hp.2, hs.2⟩

/-- **Both root disks.** -/
theorem root_lift (h : Outside x x' D D' ρ)
    (he : CutDarts ⟨⟨ST4.size x.1, x.2.1.1⟩, (markedLoop x).loop, false⟩ x.2.2 c e)
    (he' : CutDarts ⟨⟨ST4.size x'.1, x'.2.1.1⟩, (markedLoop x').loop, false⟩ x'.2.2 c' e') {s : Bool}
    (hD : rg D ⊆ rg (ringDisk e x.2.2 s)) (t : Bool) : DiskLift D D' ρ (ringDisk e x.2.2 t) (ringDisk e' x'.2.2 t) := by
  have H := cut_at he
  have H' := cut_at he'
  have hoff : ∀ j b, rd e H.pos j b ∉ rg D := fun j b hj => ((split_darts H.pos _ s).1 (hD hj)).2 j b rfl
  have flip : ∀ j b a', ρ (rd e H.pos j b) a' → ρ (tutteFlip _ (rd e H.pos j b)) (tutteFlip _ a') := fun j b a' ha => h.flip _ _ ha (hoff j b)
  have per := ring_per H H' h.one h.next h.link h.start flip
  have sl := side_slots (x := x) (x' := x') per (ring_slots H H' h.one h.next h.link h.start flip)
  have loc : ∀ t, Located (ringDisk e x.2.2 t) := (ringSides_of_cut e H.pos h.bit H.flip H.next H.cross H.start).located
  have loc' : ∀ t, Located (ringDisk e' x'.2.2 t) := (ringSides_of_cut e' H'.pos h.bit' H'.flip H'.next H'.cross H'.start).located
  have hd : Disjoint (rg (ringDisk e x.2.2 !s)) (rg D) := disjoint_left.2 fun a h1 h2 => ((split_darts H.pos _ s).1 (hD h2)).1 h1
  have other : DiskLift D D' ρ (ringDisk e x.2.2 !s) (ringDisk e' x'.2.2 !s) := by
    refine lift_apart h hd ?_ rfl (sl _).1 (sl _).2
    exact disk_rel (loc _) (loc' _) (e.symm.injective.comp (side_inj c _)) (e'.symm.injective.comp (side_inj c' _)) (sl _).1 h.one h.next
      (fun a a' ha hr => h.flip a a' hr (disjoint_left.1 hd ha)) h.link (sl _).2
  have hring : ∀ a a', ρ a a' → ((∀ j b, a ≠ rd e H.pos j b) ↔ ∀ j b, a' ≠ rd e' H'.pos j b) := by
    intro a a' ha
    constructor
    · intro h1 j b hj
      obtain ⟨i, hi⟩ := ring_back H H' h.next h.link h.start flip j b
      exact h1 i b ((h.one _ _ _ _ ha hi).2 hj)
    · intro h1 j b hj
      exact h1 j b ((h.one _ _ _ _ ha (ring_all H H' h.one h.next h.link h.start flip j b)).1 hj)
  have main : DiskLift D D' ρ (ringDisk e x.2.2 s) (ringDisk e' x'.2.2 s) := by
    refine ⟨(sl s).1, rfl, (sl s).2, fun a a' ha => ?_, .inr ⟨hD, fun a' ha' => ?_, ?_⟩⟩
    · rw [split_darts H.pos, split_darts H'.pos, other.mem a a' ha, hring a a' ha]
    · refine (split_darts H'.pos _ s).2 ⟨fun h1 => ?_, fun j b hj => ?_⟩
      · rcases other.cases with ⟨-, h2, -⟩ | ⟨h2, -, -⟩
        · exact disjoint_left.1 h2 h1 ha'
        · obtain ⟨b, -⟩ := bd_exists D.filling.2 h.pos 0
          exact disjoint_left.1 hd (h2 ⟨b, rfl⟩) ⟨b, rfl⟩
      · obtain ⟨i, hi⟩ := ring_back H H' h.next h.link h.start flip j b
        exact hoff i b ((h.mem hi).2 (hj ▸ ha'))
    · have v := P495.CutDarts.volume he
      have v' := P495.CutDarts.volume he'
      have vs := h.size
      have vo : diskVolume (ringDisk e' x'.2.2 !s).filling.2 = diskVolume (ringDisk e x.2.2 !s).filling.2 := by
        rcases other.cases with ⟨-, -, h1, -⟩ | ⟨h2, -, -⟩
        · rw [h1]
        · obtain ⟨b, -⟩ := bd_exists D.filling.2 h.pos 0
          exact (disjoint_left.1 hd (h2 ⟨b, rfl⟩) ⟨b, rfl⟩).elim
      have n1 : ((ST4.size x.1 : ℕ+) : ℕ) = x.1 + 1 := rfl
      have n2 : ((ST4.size x'.1 : ℕ+) : ℕ) = x'.1 + 1 := rfl
      dsimp only at v v'
      rw [n1] at v
      rw [n2] at v'
      obtain ⟨p1, p2⟩ := per
      cases s
      · change diskVolume c'.2.2.2 = diskVolume c.2.2.2 at vo
        change diskVolume c'.2.2.1 + _ = diskVolume c.2.2.1 + _
        omega
      · change diskVolume c'.2.2.1 = diskVolume c.2.2.1 at vo
        change diskVolume c'.2.2.2 + _ = diskVolume c.2.2.2 + _
        omega
  by_cases hts : t = s
  · rw [hts]; exact main
  · rw [show t = !s by cases t <;> cases s <;> simp_all]; exact other

end CriticalFK.P1766
