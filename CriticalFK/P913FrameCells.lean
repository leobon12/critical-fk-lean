import CriticalFK.P913Disjoint
import CriticalFK.P656FanPlaced
import CriticalFK.P492FrameArea

/-! P913: finitely many callers of one generation carry disjoint complete flags of the frame, so the frame area of a set which
contains their cells is at least the sum of their areas. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P913
open S48 I01
open P492 (CrossDart)

/-- What the area count uses of a caller. -/
structure Counted {D : S08.Filling} (F : Frame D) (c : FanCaller (ST1.representative F.cap.sample.1)) : Prop where
  inj : Function.Injective c.disk.dart
  cross : ∀ a, S03.diskCrossed c.disk.filling.2 a ↔ ∃ t, c.disk.dart a = .inl t
  inside : rg c.disk ⊆ rg F.cap.interior

theorem interior_injective {D : S08.Filling} (J : JoinedDisk D.1 D.2) : Function.Injective J.interior.dart :=
  J.darts.symm.injective.comp (Sum.inl_injective.comp Sum.inl_injective)

theorem counted {D : S08.Filling} (F : Frame D) (u : Seeds) (w) (a : List ℕ) {c}
    (h : fanFrom F.cap u w a = some c) : Counted F c := by
  have hs : (startCaller F.cap u w).disk = F.cap.interior := by cases w <;> rfl
  refine ⟨?_, (P656.fan_placed D F.cap F.exact u w a h).cross, ?_⟩
  · exact P505.descendCaller_injective _ _ (by rw [hs]; exact interior_injective _) a h
  · have := descend_subset a h
    rwa [hs] at this

variable {D : S08.Filling} {F : Frame D}

/-- The flag of a crossed dart of a caller. -/
def theFlag {c : FanCaller (ST1.representative F.cap.sample.1)} (hc : Counted F c) (a : CrossDart c.disk.filling) :
    ST1.Flag (ST4.size F.cap.index) := ((hc.cross a.val).1 a.property).choose

theorem theFlag_spec {c : FanCaller (ST1.representative F.cap.sample.1)} (hc : Counted F c)
    (a : CrossDart c.disk.filling) : c.disk.dart a.val = .inl (theFlag hc a) :=
  ((hc.cross a.val).1 a.property).choose_spec

theorem theFlag_cell {c : FanCaller (ST1.representative F.cap.sample.1)} (hc : Counted F c)
    (a : CrossDart c.disk.filling) (p) : spot F.cap (theFlag hc a) p ∈ c.disk.cell := by
  refine Or.inl (Or.inl (mem_iUnion₂.2 ⟨theFlag hc a, ⟨a.val, fun i _ hi => ?_, _, theFlag_spec hc a, rfl⟩, p, rfl⟩))
  exact P490.Slot.uncrossed ⟨i, hi⟩ a.property

theorem theFlag_closed (hcap : S48.CapSphere) {c : FanCaller (ST1.representative F.cap.sample.1)} (hc : Counted F c)
    (a : CrossDart c.disk.filling) (p) : F.place (spot F.cap (theFlag hc a) p) ∈ closedDisc := by
  obtain ⟨b, hb⟩ := hc.inside ⟨a.val, rfl⟩
  refine P492.frame_dart_closed hcap F b ⟨_, ?_, rfl⟩
  have h1 : F.cap.darts.symm (.inl (.inl b)) = .inl (theFlag hc a) := hb.trans (theFlag_spec hc a)
  simp only [dartCell, h1]
  exact mem_range_self p

theorem family_area (hcap : S48.CapSphere) {I : Type*} [Fintype I]
    (c : I → FanCaller (ST1.representative F.cap.sample.1)) (hc : ∀ i, Counted F (c i))
    (hd : Pairwise fun i j => Disjoint (rg (c i).disk) (rg (c j).disk)) {S : Set ST3.Sphere} (hS : MeasurableSet S)
    (h : ∀ i, F.place '' (c i).disk.cell ⊆ S) :
    ENNReal.ofReal (∑ i, (S03.diskVolume (c i).disk.filling.2 : ℝ) * areaUnit D.1) ≤ F.area S := by
  let f : (Σ i, CrossDart (c i).disk.filling) → ST1.Flag (ST4.size F.cap.index) := fun a => theFlag (hc a.1) a.2
  have hf : Function.Injective f := by
    rintro ⟨i, a⟩ ⟨j, b⟩ he
    have he' : (c i).disk.dart a.val = (c j).disk.dart b.val := by
      rw [theFlag_spec (hc i) a, theFlag_spec (hc j) b]
      exact congrArg Sum.inl he
    have hij : i = j := by
      by_contra hn
      exact Set.disjoint_left.1 (hd hn) ⟨a.val, rfl⟩ ⟨b.val, he'.symm⟩
    subst j
    have hab : a = b := Subtype.ext ((hc i).inj he')
    subst b
    rfl
  have hh := P492.frame_area_lower_flags F f hf hS fun a p =>
    ⟨h a.1 ⟨_, theFlag_cell (hc a.1) a.2 p, rfl⟩, theFlag_closed hcap (hc a.1) a.2 p⟩
  have he : (Fintype.card (Σ i, CrossDart (c i).disk.filling) : ℝ) * (areaUnit D.1 / 2) =
      ∑ i, (S03.diskVolume (c i).disk.filling.2 : ℝ) * areaUnit D.1 := by
    rw [Fintype.card_sigma, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [P492.crossDart_card]
    push_cast
    ring
  rwa [he] at hh

#print axioms counted
#print axioms family_area
end CriticalFK.P913
