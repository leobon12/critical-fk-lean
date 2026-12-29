import CriticalFK.P659Loops
import CriticalFK.P656CompleteBridge

/-! P659: changing the names of boundary occurrences. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P659
open I01 S03 S08 S48 P656

def frameMap (φ : ℕ → ℕ) (b : SlotFrame) : SlotFrame :=
  ⟨φ b.target,φ b.active,b.left.map φ,b.right.map φ⟩

@[simp] theorem frameMap_lengths (φ : ℕ → ℕ) (b : SlotFrame) :
    (frameMap φ b).lengths=b.lengths := by simp [frameMap,SlotFrame.lengths]

@[simp] theorem frameMap_rim (φ : ℕ → ℕ) (b : SlotFrame) :
    frameRim (frameMap φ b)=(frameRim b).map φ := by
  simp [frameMap,frameRim]

theorem frameMap_valid {φ : ℕ → ℕ} (hφ : Function.Injective φ)
    {b : SlotFrame} (hb : b.Valid) : (frameMap φ b).Valid := by
  simpa [SlotFrame.Valid,SlotFrame.slots,frameMap] using hb.map hφ

theorem frame_eq_of_rim {b c : SlotFrame} (hl : b.left.length=c.left.length)
    (h : frameRim b=frameRim c) : b=c := by
  obtain ⟨ha,hh⟩ := List.cons.inj h
  obtain ⟨hl,ht,hr⟩ := append_cons_parts (by simpa using hl) hh
  have hleft : b.left=c.left := List.reverse_injective hl
  cases b; cases c; simp_all

theorem frameMap_eq_of_rim (φ : ℕ → ℕ) {b c : SlotFrame}
    (hl : c.lengths=b.lengths) (h : frameRim c=(frameRim b).map φ) :
    c=frameMap φ b := by
  apply frame_eq_of_rim
  · simpa [SlotFrame.lengths,frameMap] using congrArg SideLengths.left hl
  · rw [frameMap_rim]; exact h

theorem getD_map_of_lt {l : List ℕ} {i : ℕ} (hi : i<l.length) (φ : ℕ → ℕ) :
    ((l.map φ)[i]?).getD 0=φ ((l[i]?).getD 0) := by
  simp [List.getElem?_eq_getElem hi]

theorem frameAt_map {l : List ℕ} (hl : 0<l.length) (φ : ℕ → ℕ) (s t : ℕ) :
    frameAt (l.map φ) s t=frameMap φ (frameAt l s t) := by
  have h0 : 0<(l.rotate (t%l.length)).length := by simpa using hl
  have hs : (s+l.length-t%l.length)%l.length < (l.rotate (t%l.length)).length := by
    simpa using Nat.mod_lt (s+l.length-t%l.length) hl
  simp only [frameAt,frameMap,List.length_map,← List.map_rotate]
  rw [getD_map_of_lt h0,getD_map_of_lt hs]
  simp

/-- Equality of the filling and a prescribed relation on each individual dart. -/
def DiskRel {n m : ℕ+} {M : ST1.Decorated n} {N : ST1.Decorated m}
    (R : TutteSide M → TutteSide N → Prop) (D : EmbeddedDisk M) (E : EmbeddedDisk N) : Prop :=
  ∃ h : D.filling=E.filling, ∀ a, R (D.dart a) (E.dart (castDart h a))

theorem DiskRel.boundary {n m : ℕ+} {M : ST1.Decorated n} {N : ST1.Decorated m}
    {R : TutteSide M → TutteSide N → Prop} {φ : ℕ → ℕ}
    (hφ : ∀ a b, R a b → sideNumber b=φ (sideNumber a))
    {D : EmbeddedDisk M} {E : EmbeddedDisk N} (h : DiskRel R D E) :
    E.boundary=D.boundary.map φ :=
  boundary_transport D E h.choose φ (fun a => hφ _ _ (h.choose_spec a))

theorem rooted_transfer {n m : ℕ+} {M : ST1.Decorated n} {N : ST1.Decorated m}
    {D : EmbeddedDisk M} {E : EmbeddedDisk N} (h : D.filling=E.filling)
    {φ : ℕ → ℕ} (hb : E.boundary=D.boundary.map φ) {b : SlotFrame}
    {T : Filling} {r : DiskDart T.2 ≃ DiskDart D.filling.2}
    (hr : Rooted ⟨D,b⟩ T r) :
    ∃ r' : DiskDart T.2 ≃ DiskDart E.filling.2,
      Rooted ⟨E,frameMap φ b⟩ T r' ∧ ∀ a, r' a=castDart h (r a) := by
  rcases D with ⟨D,f,t,c⟩; rcases E with ⟨E,g,u,d⟩
  dsimp only at h
  subst E
  refine ⟨r,⟨hr.1,?_⟩,fun _ => rfl⟩
  obtain ⟨i,hi⟩ := hr.1
  change IsReroot T D i r at hi
  change (atRoot (⟨D,g,u,d⟩ : EmbeddedDisk N) T r).boundary[0]?=some (φ b.active)
  rw [atRoot_boundary (⟨D,g,u,d⟩ : EmbeddedDisk N) hi,hb,← List.map_rotate,List.getElem?_map]
  have hh := hr.2
  rw [atRoot_boundary _ hi] at hh
  rw [hh]
  rfl

#print axioms rooted_transfer
end CriticalFK.P659
