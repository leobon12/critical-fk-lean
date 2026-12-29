import CriticalFK.S48DefsSphere
import CriticalFK.ST1MarkWitness

/-! Marks are irrelevant to frames; the remaining cap data have a countable code. -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CriticalFK.P493
open S48

def CapCode (D : S08.Filling) := Σ n : ℕ, Σ c : ST1.F (ST4.size n),
  ST1.Flag (ST4.size n) × (S03.TutteSide (ST1.representative c) ≃ S03.RingDart D.2 S03.pointDisk)

instance (D : S08.Filling) : Countable (CapCode D) := by
  unfold CapCode
  infer_instance

def CapCode.cap {D : S08.Filling} (c : CapCode D) : I01.JoinedDisk D.1 D.2 :=
  ⟨c.1, ⟨c.2.1, ST1.cornerMarks _⟩, c.2.2.1, c.2.2.2⟩

def capCode {D : S08.Filling} (J : I01.JoinedDisk D.1 D.2) : CapCode D :=
  ⟨J.index, J.sample.1, J.anchor, J.darts⟩

def normalizeFrame {D : S08.Filling} (F : Frame D) : Frame D where
  cap := (capCode F.cap).cap
  exact := F.exact
  place := F.place
  tour := F.tour
  tour_spec := F.tour_spec
  seam := F.seam
  outer := F.outer

theorem normalizeFrame_body {D : S08.Filling} (F : Frame D) (ε : ℝ) (R : Set ℂ) (y : LoopDisk) :
    (SpatialNear ε {R} (normalizeFrame F) y ∧ AreaNear ε R (normalizeFrame F) y ∧
      AreaBack ε R (normalizeFrame F) y) ↔
    SpatialNear ε {R} F y ∧ AreaNear ε R F y ∧ AreaBack ε R F y := by
  apply and_congr
  · unfold SpatialNear
    apply and_congr
    · have hr (i : ℕ) (s : Bool) : ringFlag (normalizeFrame F).cap i s = ringFlag F.cap i s := by
        unfold ringFlag
        split_ifs with hi
        · simp only [normalizeFrame, capCode, CapCode.cap]
          cases F.cap.darts.symm (.inr (⟨i, hi⟩, s)) <;> rfl
        · rfl
      unfold BoundaryNear
      simp only [hr]
      rfl
    · apply and_congr <;> rfl
  · apply and_congr <;> rfl

theorem nearOff_iff_caps (ε : ℝ) (R : Set ℂ) (D : S08.Filling) (y : LoopDisk) :
    NearOff ε R D y ↔ ∃ c : CapCode D, ∃ F : Frame D,
      F.cap = c.cap ∧ SpatialNear ε {R} F y ∧ AreaNear ε R F y ∧ AreaBack ε R F y := by
  constructor
  · rintro ⟨F, hF⟩
    exact ⟨capCode F.cap, normalizeFrame F, rfl, (normalizeFrame_body F ε R y).mpr hF⟩
  · rintro ⟨c, F, -, hF⟩
    exact ⟨F, hF⟩

#print axioms nearOff_iff_caps
end CriticalFK.P493
