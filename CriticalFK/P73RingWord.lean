import CriticalFK.P73RingBases
import CriticalFK.P73PeelingSums

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open ST1 S03 Equiv

variable {n : ℕ+} {p : ℕ} {T : Decorated n}

def loopFaceOrbitEquiv (h : IsDisk p T) {c : Dart n → Bool} (hc : IsColoring T c)
    (a : BlueCrossed T c) : Fin (Function.minimalPeriod (loopBluePerm h hc) a) ≃
      {f : Face T.1.val // f ∈ loopFaceSet T ((loopGraph T).connectedComponentMk a.val)} :=
  (loopOrbitEquiv h hc a).trans ((Equiv.subtypeEquivRight (fun _ => eq_comm)).trans
    (loopBlueFaceEquiv h hc ((loopGraph T).connectedComponentMk a.val)))

theorem loopFaceOrbitEquiv_zero (h : IsDisk p T) {c : Dart n → Bool} (hc : IsColoring T c)
    (a : BlueCrossed T c) (i : Fin (Function.minimalPeriod (loopBluePerm h hc) a)) (hi : i.val = 0) :
    (loopFaceOrbitEquiv h hc a i).val = faceOf T.1 a.val.val := by
  change faceOf T.1 ((loopBluePerm h hc)^[i.val] a).val.val = _
  rw [hi]
  rfl

theorem loop_period_card (h : IsDisk p T) {c : Dart n → Bool} (hc : IsColoring T c)
    (a : BlueCrossed T c) : Function.minimalPeriod (loopBluePerm h hc) a =
      (loopFaceSet T ((loopGraph T).connectedComponentMk a.val)).card := by
  simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_congr (loopFaceOrbitEquiv h hc a)

def ringWordFaceEnum (h : IsDisk p T) {c : Dart n → Bool} (hc : IsColoring T c)
    (a : BlueCrossed T c) :
    Fin (loopBaseCount h c ((loopGraph T).connectedComponentMk a.val) true +
      loopBaseCount h c ((loopGraph T).connectedComponentMk a.val) false) ≃
    {f : Face T.1.val // f ∈ loopFaceSet T ((loopGraph T).connectedComponentMk a.val)} :=
  (finCongr ((loopBaseCount_add h c _).trans (loop_period_card h hc a).symm)).trans
    (loopFaceOrbitEquiv h hc a)

def extractedRingWord (h : IsDisk p T) {c : Dart n → Bool} (hc : IsColoring T c)
    (a : BlueCrossed T c) : RingWord
      (loopBaseCount h c ((loopGraph T).connectedComponentMk a.val) true)
      (loopBaseCount h c ((loopGraph T).connectedComponentMk a.val) false) :=
  ⟨fun i => loopBaseColor h c _ (ringWordFaceEnum h hc a i), by
    exact Finset.card_equiv (ringWordFaceEnum h hc a) (fun i => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and])⟩

theorem extractedRingWord_first (h : IsDisk p T) {c : Dart n → Bool} (hc : IsColoring T c)
    (a : BlueCrossed T c)
    (hb : c (triangleBase h (faceOf T.1 a.val.val) (crossed_not_boundary h a.val.property)) = true) :
    ∀ i, i.val = 0 → (extractedRingWord h hc a).val i = true := by
  intro i hi
  have he : (ringWordFaceEnum h hc a i).val = faceOf T.1 a.val.val :=
    loopFaceOrbitEquiv_zero h hc a _ hi
  change c (triangleBase h (ringWordFaceEnum h hc a i).val _) = true
  simpa only [he] using hb

def extractedBaseRing (h : IsDisk p T) {c : Dart n → Bool} (hc : IsColoring T c)
    (a : BlueCrossed T c)
    (hb : c (triangleBase h (faceOf T.1 a.val.val) (crossed_not_boundary h a.val.property)) = true) :
    BaseRing (loopBaseCount h c ((loopGraph T).connectedComponentMk a.val) true)
      (loopBaseCount h c ((loopGraph T).connectedComponentMk a.val) false) :=
  ⟨extractedRingWord h hc a, extractedRingWord_first h hc a hb⟩

#print axioms extractedRingWord
#print axioms extractedBaseRing
end CriticalFK.P73
