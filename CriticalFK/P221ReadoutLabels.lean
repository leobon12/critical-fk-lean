import CriticalFK.P221RawRegular
import CriticalFK.P221LabelAlphabet

/-! Finite whole label readers from the common local field and finite
local complements. All regularity assumptions refer to individual fields. -/
noncomputable section
open Set IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10 S11

theorem rawReads_first_labels (C : UnroutedCaller) (hN : RawReads C.node)
    (hne : (points C.node.domain).Nonempty) :
    ∀ i, CellIndex C.node.domain (halfLayer C.node.domain C.node.mean C.node.field) i →
      (halfLayer C.node.domain C.node.mean C.node.field).label i =
        (C.node.mean - 1) * heightGap ∨
      (halfLayer C.node.domain C.node.mean C.node.field).label i =
        (C.node.mean + 1) * heightGap := by
  intro i hi
  simpa only [sweepNode, List.foldl_nil, rootNode, sub_mul, add_mul, one_mul] using
    (hN [] hne).1.lab i hi

theorem rawReads_second_labels (C : UnroutedCaller) (hN : RawReads C.node) :
    let A := halfLayer C.node.domain C.node.mean C.node.field
    ∀ i, CellIndex C.node.domain A i →
    let B := halfLayer (cell C.node.domain A i) (A.label i / heightGap)
      (restrictField (cell C.node.domain A i) C.node.field)
    ∀ j, CellIndex (cell C.node.domain A i) B j →
      B.label j = A.label i - heightGap ∨ B.label j = A.label i + heightGap := by
  dsimp only
  intro i hi j hj
  have hn : (points (sweepNode C.node.domain C.node.mean C.node.field [i]).domain).Nonempty :=
    ⟨rationalPoint i, P211.cell_nonempty hi⟩
  have hg := (hN [i] hn).1.lab j hj
  simpa only [sweepNode, List.foldl_cons, List.foldl_nil, rootNode, nextHalf,
    div_mul_cancel₀ _ heightGap_pos.ne'] using hg

theorem finite_labels_of_meanReaders {T : Type*}
    (C : T → UnroutedCaller) (V B U : Window)
    (hVB : V ≤ B) (hBU : B ≤ U)
    (J : T → AuxiliaryField) (h : T → PlaneField)
    (hlocalField : ∀ s t, localField U (J s) = localField U (J t))
    (hlift : ∀ t, IsRealLift (J t) (h t))
    (hfield : ∀ t, (C t).node.field = restrictField (C t).node.domain (h t))
    (hN : ∀ t, RawReads (C t).node)
    (hne : ∀ t, (points (C t).node.domain).Nonempty)
    (hR : ∀ t, StageMeanReadable (C t))
    (hlocal : (range (fun t k =>
      (points (C t).node.domain \ stageTrace (C t) k) ∩ points B)).Finite)
    (hpass : ∀ t k, let A := (points (C t).node.domain \ stageTrace (C t) k) ∩ points B
      (connectedComponentIn A ''
        {x ∈ A ∩ points V | ¬ closure (connectedComponentIn A x) ⊆ points B}).Finite) :
    (range (fun t k => (localLayer (C t) V k).label)).Finite := by
  have hl := fun t => rawReads_first_labels (C t) (hN t) (hne t)
  apply finite_labels_of_finite_local_complements C V B hVB hlocal hl
    stageAlphabet stageAlphabet_finite
    (fun t k x hx => stageMean_mem_alphabet (C t) (hl t)
      (rawReads_second_labels (C t) (hN t)) k hx.1) hpass
  intro s t k heq
  dsimp only
  intro x y hx hy hxc hyc
  exact internal_stage_mean_difference (C s) (C t) U B hBU (hR s) (hR t)
    (hlocalField s t) (hlift s) (hlift t) (hfield s) (hfield t)
    k heq x y hx.1 hy.1 hxc hyc

end CriticalFK.P221
