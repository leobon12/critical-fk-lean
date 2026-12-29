import CriticalFK.P1589Tree
import CriticalFK.P957Match

/-! P1589: a caller on a disk and a caller on the cap of this disk, with copied seeds: when are they the same caller. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1589
open I01 S03 S08 S48 P656 P659

variable {k : ℕ} {x : FiniteSample k} {C : EmbeddedDisk (ST1.representative x.1.1)} {A : SideData C} {v' : Seeds}
  (hu : ∀ q r, localKeys A.loopsMap A.births q = some r → v' q = x.2 r)

theorem cap_blue (A : SideData C) : A.cap.interior.blue = (!C.blue ^^ C.blue) := by
  change true = _
  cases C.blue <;> rfl

theorem names_mem (A : SideData C) (t : ℕ) : A.names.symm t ∈ A.cap.interior.boundary ↔ t ∈ C.boundary := by
  have h := P957.root_boundary A
  constructor
  · intro h1
    rw [h]
    exact List.mem_map.2 ⟨_, h1, A.names.apply_symm_apply t⟩
  · intro h1
    rw [h] at h1
    obtain ⟨r, hr, h2⟩ := List.mem_map.1 h1
    rw [← h2, Equiv.symm_apply_apply]; exact hr

/-- A disk with a new source. -/
theorem fresh_child (pos : Bool) (h : pos = true → physicalDirection x C.outerFlag =
      physicalDirection (seeded A.cap v') A.cap.interior.outerFlag) :
    Rel (A.across v' hu) (!C.blue) (freshCaller x C pos) (freshCaller (seeded A.cap v') A.cap.interior pos) := by
  refine fresh_rel (A.marked v' hu) (P957.root_related A) (cap_blue A) pos ?_
  cases pos with
  | false => rfl
  | true => exact congrArg (true && ·) (h rfl)

/-- A disk with old labels. -/
theorem old_rel {c : FanCaller (ST1.representative x.1.1)} {d : FanCaller (ST1.representative A.cap.sample.1)}
    (hc : c.disk = C ∧ c.sourceIndex = 0 ∧ c.fresh = false ∧ c.positive = false)
    (hd : d.disk = A.cap.interior ∧ d.sourceIndex = 0 ∧ d.fresh = false ∧ d.positive = false)
    (hlab : ∀ l, LabRel (A.across v' hu) C A.cap.interior (c.targetAt x l) (d.targetAt (seeded A.cap v') l))
    (hE : ∀ t, t ∈ c.eligible ↔ t ∈ C.boundary ∧ ∃ l, c.targetAt x l = some t)
    (hE' : ∀ t, t ∈ d.eligible ↔ t ∈ A.cap.interior.boundary ∧ ∃ l, d.targetAt (seeded A.cap v') l = some t) :
    Rel (A.across v' hu) (!C.blue) c d := by
  obtain ⟨c1, c2, c3, c4⟩ := hc
  obtain ⟨d1, d2, d3, d4⟩ := hd
  have hr : DiskRel (A.across v' hu).rel C A.cap.interior := P957.root_related A
  refine ⟨by rw [c1, d1]; exact hr, by rw [c1, d1]; exact cap_blue A, by rw [c2, d2], by rw [c3, d3], by rw [c4, d4], ?_, fun t => ?_,
    fun l => by rw [c1, d1]; exact hlab l, fun _ h => by rw [c3] at h; cases h⟩
  · unfold callerDirection; rw [c4, d4]; rfl
  · change A.names.symm t ∈ _ ↔ _
    rw [hE', hE, names_mem]
    refine and_congr_right fun ht => exists_congr fun l => ?_
    rcases hlab l with h5 | ⟨t', s', h5, h6, h7, h8⟩
    · rw [h5]
      exact ⟨fun h => by
        obtain ⟨t', h6, h7⟩ := Option.map_eq_some_iff.1 h
        rw [h6, A.names.symm.injective h7], fun h => by rw [h]; rfl⟩
    · rw [h5, h6]
      constructor
      · intro h
        rw [Option.some.inj h] at h8
        exact (h8.not_mem ((names_mem A t).2 ht)).elim
      · intro h
        rw [Option.some.inj h] at h7
        exact (h7.not_mem ht).elim

end CriticalFK.P1589
