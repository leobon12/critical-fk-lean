import CriticalFK.P1942Defs

/-! P1942: the embedded sphere of a cast, read in the chart of its marks, is the record in the frame n. So the kernel of `castLaw` is the kernel
of `drawn`. The numbers of the root callers are the same with and without charts. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1942
open ST3 S08 S48 P495 I01 P1637 P1699 P1816
open S10 (AuxiliaryField)

/-- The three facts on frames which hold for almost every cast. -/
structure Framed (v : Pre) : Prop where
  simple : v.1.1.1.1.1.2.2.1.IsSimple
  planar : (OnePoint.infty : ST3.Sphere) ∉ v.1.1.1.1.1.2.2.1.trace
  first : ST2.DistinctMarks v.1.1.2
  red : v.1.1.2 2 ∈ redSide v.1.1.1.1.1
  second : ST2.DistinctMarks v.1.2
  off : v.1.2 2 ∉ v.1.1.1.1.1.2.2.1.trace

/-- **The sphere in the chart of its marks.** -/
theorem face_target {v : Pre} (h : Framed v) : markedTarget (faceAt v).1 (faceAt v).2 =
    ((tgt (here v).1).1,(tgt (here v).1).2.1,(faceAt v).2) := by
  have k := congrArg Prod.fst (P1637.seen_marks (x := v.1.1.1.1.1) h.simple h.planar (faceAt v).2 (K := fun _ => ∅) (fun _ => isClosed_empty)
    h.first h.red h.second)
  rw [← shown_face] at k
  refine Eq.trans k ?_
  refine Prod.ext rfl (Prod.ext (Prod.ext rfl ?_) rfl)
  have h0 : (ST2.normalizingMap v.1.2).symm (v.1.2 0) = pt 0 := by
    rw [Homeomorph.symm_apply_eq]; exact ((ST2.normalizingMap_spec h.second).2 0).symm
  have h2 : ST2.normalizingMap v.1.2 OnePoint.infty = v.1.2 2 := (ST2.normalizingMap_spec h.second).2 2
  have hT := sideDomains_twoSides h.simple h.planar
  have side : sideDomain (here v).1.2.2.1 (here v).1.2.2.2 =
      (ST2.normalizingMap v.1.2).symm '' sideDomain v.1.1.1.1.1.2.2.1 v.1.1.1.1.1.2.2.2 := by
    have hu : v.1.2 2 ∈ sideDomain v.1.1.1.1.1.2.2.1 v.1.1.1.1.1.2.2.2 ∨ v.1.2 2 ∈ sideDomain v.1.1.1.1.1.2.2.1 (!v.1.1.1.1.1.2.2.2) := by
      have k : v.1.2 2 ∈ sideDomain v.1.1.1.1.1.2.2.1 false ∪ sideDomain v.1.1.1.1.1.2.2.1 true := by
        rw [hT.union]; exact h.off
      cases v.1.1.1.1.1.2.2.2
      · exact k
      · exact k.symm
    change sideDomain (v.1.1.1.1.1.2.2.1.map (ST2.normalizingMap v.1.2).symm)
      (decide (ST2.normalizingMap v.1.2 OnePoint.infty ∈ sideDomain v.1.1.1.1.1.2.2.1 v.1.1.1.1.1.2.2.2)) = _
    rw [h2]
    by_cases hc : v.1.2 2 ∈ sideDomain v.1.1.1.1.1.2.2.1 v.1.1.1.1.1.2.2.2
    · rw [decide_eq_true hc]
      exact (P783.moved_sides h.simple h.planar (ST2.normalizingMap v.1.2).symm (b := v.1.1.1.1.1.2.2.2)
        (by change ST2.normalizingMap v.1.2 OnePoint.infty ∈ _; rwa [h2])).1
    · rw [decide_eq_false hc]
      have := (P783.moved_sides h.simple h.planar (ST2.normalizingMap v.1.2).symm (b := !v.1.1.1.1.1.2.2.2)
        (by change ST2.normalizingMap v.1.2 OnePoint.infty ∈ _; rw [h2]; exact hu.resolve_left hc)).2
      rwa [Bool.not_not] at this
  refine decide_eq_decide.2 ?_
  rw [side, ← h0, (ST2.normalizingMap v.1.2).symm.injective.mem_set_image]

/-- **One kernel for both.** -/
theorem face_kernel {v : Pre} (h : Framed v) (i : IsSFiniteKernel fieldCompanionKernel) :
    P1853.seenKernel (markedTarget (faceAt v).1 (faceAt v).2) = P1853.seenKernel (tgt (here v).1) := by
  rw [face_target h, P1853.seenKernel, Kernel.map_apply _ measurable_fst, Kernel.map_apply _ measurable_fst, P705.targetKernel_apply,
    P705.targetKernel_apply]
  rfl

theorem root_number (F : (CutRecord × P1699.Marks) × AuxiliaryField → Bool × (Bool → Fld dWin)) (y : Cast) (b : Bool) (e : SphereClosureMap) :
    P1854.rootOf (sceneOf F y) b = rootAt y.2 (here y.1).1.2.2.1 e b := rfl
theorem root_caller (F : (CutRecord × P1699.Marks) × AuxiliaryField → Bool × (Bool → Fld dWin)) (y : Cast) (n : ℕ) (e : SphereClosureMap) :
    K13.caller (sceneOf F y).bare n = K13.caller (sliceOf y.2 (here y.1).1.2.2.1 e) n := rfl

end CriticalFK.P1942
