import CriticalFK.P73DiskClass
import CriticalFK.P73RingWord

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open ST1 S03 Equiv

variable {n : ℕ+} {p : ℕ} {T : Decorated n}

def rootBlueTriangle (h : IsDisk p T) {c : Dart n → Bool} (hc : IsColoring T c)
    (hn : faceOf T.1 (edgeFlip n (root n)) ≠ faceOf T.1 (root n)) : BlueCrossed T c :=
  blueTriangle h hc _ hn

def rootTriangleLoop (h : IsDisk p T) {c : Dart n → Bool} (hc : IsColoring T c)
    (hn : faceOf T.1 (edgeFlip n (root n)) ≠ faceOf T.1 (root n)) : TriangleLoop T :=
  (loopGraph T).connectedComponentMk (rootBlueTriangle h hc hn).val

theorem rootTriangleLoop_face (h : IsDisk p T) {c : Dart n → Bool} (hc : IsColoring T c)
    (hn : faceOf T.1 (edgeFlip n (root n)) ≠ faceOf T.1 (root n)) :
    faceOf T.1 (edgeFlip n (root n)) ∈ loopFaceSet T (rootTriangleLoop h hc hn) :=
  (mem_loopFaceSet _ _ _).mpr ⟨(rootBlueTriangle h hc hn).val.val,
    blueTriangle_face h hc _ hn, (rootBlueTriangle h hc hn).val.property, rfl⟩

theorem rootBlueTriangle_base (h : IsDisk p T) {c : Dart n → Bool} (hc : IsColoring T c)
    (hb : c (root n) = true)
    (hn : faceOf T.1 (edgeFlip n (root n)) ≠ faceOf T.1 (root n)) :
    c (triangleBase h (faceOf T.1 (rootBlueTriangle h hc hn).val.val)
      (crossed_not_boundary h (rootBlueTriangle h hc hn).val.property)) = true := by
  have he : faceOf T.1 (rootBlueTriangle h hc hn).val.val =
      faceOf T.1 (edgeFlip n (root n)) := blueTriangle_face h hc _ hn
  have hn' := crossed_not_boundary h (rootBlueTriangle h hc hn).val.property
  have hbase : triangleBase h (faceOf T.1 (rootBlueTriangle h hc hn).val.val) hn' =
      edgeFlip n (root n) :=
    (triangleBase_unique h _ hn' _ he.symm (root_flip_not_crossed h)).symm
  rw [hbase]
  exact root_base_blue h hc hb

theorem rootTriangleLoop_red_label (h : IsDisk p T) {c : Dart n → Bool} (hc : IsColoring T c)
    (hn : faceOf T.1 (edgeFlip n (root n)) ≠ faceOf T.1 (root n)) :
    rootCutLabel T (rootTriangleLoop h hc hn) c
      (edgeFlip n (rootBlueTriangle h hc hn).val.val) = .inr false := by
  let a := rootBlueTriangle h hc hn
  have hf : inTriangleLoop T (rootTriangleLoop h hc hn) (edgeFlip n a.val.val) :=
    (inTriangleLoop_flip _ _ _).mpr ⟨a.val.property, rfl⟩
  rw [rootCutLabel_ring T _ c _ ((mem_loopFaceSet _ _ _).mpr ⟨_, rfl, hf⟩)]
  have he := crossedFlip_color hc a.val
  simpa only [crossedFlip_apply, a.property, Bool.not_true] using congrArg Sum.inr he

/-- The forward face deletion on labelled disks, including point children. -/
def extractFaceData (h : IsDisk p T) {c : Dart n → Bool} (hc : IsColoring T c)
    (hb : ∀ a ∈ faceDarts T.1 (faceOf T.1 (root n)), c a = true)
    (hn : faceOf T.1 (edgeFlip n (root n)) ≠ faceOf T.1 (root n)) : FaceData p := by
  let a := rootBlueTriangle h hc hn
  let L := rootTriangleLoop h hc hn
  have hL := rootTriangleLoop_face h hc hn
  have hb0 : c (root n) = true := hb _ (by simp [faceDarts])
  let k := loopBaseCount h c L true
  let l := loopBaseCount h c L false
  have hk : 0 < k := loopBaseCount_blue_pos h hc hb0 L hL
  have hkl : k - 1 + 1 = k := Nat.sub_add_cancel hk
  let w : BaseRing k l := extractedBaseRing h hc a (rootBlueTriangle_base h hc hb0 hn)
  let I : Disk l := cutComponentDisk h hc hb L hL (edgeFlip n a.val.val) false
    (rootTriangleLoop_red_label h hc hn)
  have he : p + k - 2 = p + (k - 1) - 1 := by omega
  let O : Disk (p + (k-1) - 1) := he ▸ cutComponentDisk h hc hb L hL (root n) true
    (rootCutLabel_boundary h L c _ rfl)
  exact ⟨k-1, ⟨l, hkl.symm ▸ w, I⟩, O⟩

#print axioms extractFaceData
end CriticalFK.P73
