import CriticalFK.P73CutPerimeters
import CriticalFK.P71Invariance

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open ST1 S03 Equiv

variable {n : ℕ+} {p : ℕ}

theorem representative_mk_isom (T : Decorated n) :
    Isom (representative (Quotient.mk (mapSetoid n) T)) T :=
  Quotient.exact (Quotient.out_eq (Quotient.mk (mapSetoid n) T))

def diskOfDecorated (T : Decorated n) (h : IsDisk p T) : Disk p :=
  .inr ⟨n, ⟨Quotient.mk _ T, P71.isDisk_of_isom (isom_symm (representative_mk_isom T)) h⟩⟩

theorem diskOfDecorated_volume (T : Decorated n) (h : IsDisk p T) :
    diskVolume (diskOfDecorated T h) = Fintype.card (Face T.1.val) - 1 := by
  obtain ⟨e, hr, hf, hv, hA⟩ := representative_mk_isom T
  change Fintype.card (Face (representative (Quotient.mk (mapSetoid n) T)).1.val) - 1 = _
  rw [Fintype.card_congr (P71.faceEquiv e hf hv)]

theorem diskOfDecorated_loops (T : Decorated n) (h : IsDisk p T) :
    diskLoops (diskOfDecorated T h) = loopCount T :=
  P71.loopCount_isom (representative_mk_isom T)

theorem diskOfDecorated_eq {T U : Decorated n} (hT : IsDisk p T) (hU : IsDisk p U) :
    diskOfDecorated T hT = diskOfDecorated U hU ↔ Isom T U := by
  constructor
  · intro he
    have hs : (⟨n, ⟨Quotient.mk _ T, _⟩⟩ : PositiveDisk p) =
        ⟨n, ⟨Quotient.mk _ U, _⟩⟩ := Sum.inr.inj he
    have hm : (⟨Quotient.mk _ T, _⟩ : {M : F n // IsDisk p (representative M)}) =
        ⟨Quotient.mk _ U, _⟩ := eq_of_heq (Sigma.mk.inj hs).2
    exact Quotient.exact (congrArg Subtype.val hm)
  · intro hi
    unfold diskOfDecorated
    congr 3
    exact Quotient.sound hi

theorem boundaryRetained_eq_of_cycle (σ : Rotation n) (A : Finset (Edge n))
    {a b : Dart n} (h : ((boundaryPerm σ A)⁻¹).SameCycle a b) :
    boundaryRetained σ A a = boundaryRetained σ A b := by
  ext d
  simp only [boundaryRetained, Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_congr_right (fun _ => ⟨fun ha => h.symm.trans ha, fun hb => h.trans hb⟩)

variable {T : Decorated n}

def cutComponentDisk (h : IsDisk p T) {c : Dart n → Bool} (hc : IsColoring T c)
    (hb : ∀ a ∈ faceDarts T.1 (faceOf T.1 (root n)), c a = true)
    (L : TriangleLoop T)
    (hL : faceOf T.1 (edgeFlip n (root n)) ∈ loopFaceSet T L) (a : Dart n) (b : Bool)
    (ha : rootCutLabel T L c a = .inr b) :
    Disk (if b then p + loopBaseCount h c L true - 2 else loopBaseCount h c L false) := by
  let A := (rootLoopRemoved T L)ᶜ
  have hb0 : c (root n) = true := hb _ (by simp [faceDarts])
  by_cases he : (componentEdges T.1.val A a).Nonempty
  · let r := boundaryEntry T.1.val A a he
    have har := boundaryEntry_cycle T.1.val A a he
    have hr : rootCutLabel T L c r.val = .inr b :=
      ((rootLoopCutPerm_sameCycle h hc hb0 L hL a r.val).mp har).symm.trans ha
    have hdeg := component_boundary_degree T A r
    rw [← boundaryRetained_eq_of_cycle _ _ har,
      root_cut_boundary_card h hc hb0 L hL a b ha] at hdeg
    exact diskOfDecorated (componentDecoration T A r)
      (hdeg ▸ root_cut_component_isDisk h hc hb L hL r b hr)
  · refine .inl ⟨(), ?_⟩
    have hempty : boundaryRetained T.1.val A a = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp (fun hn => he ((boundaryRetained_nonempty _ _ _).mp hn))
    have hcard := root_cut_boundary_card h hc hb0 L hL a b ha
    rw [show boundaryRetained T.1.val (rootLoopRemoved T L)ᶜ a = ∅ from hempty,
      Finset.card_empty] at hcard
    exact hcard.symm

#print axioms diskOfDecorated
#print axioms diskOfDecorated_eq
#print axioms cutComponentDisk
end CriticalFK.P73
