import CriticalFK.P506PlanDefs
import CriticalFK.P506Joined

/-! Assembly of the finite incidence, drawing, topology and recursion interfaces.
The only probabilistic input is the named balanced-disk statement D10_2. -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CriticalFK.P506
open I01

theorem encodes_of_perimeter_pos {p : ℕ} (D : S03.Disk p) (coins : ℕ → Bool)
    (h : 0 < (diskCode D coins).perimeter) : Encodes D coins (diskCode D coins) := by
  have he : ∃ c, Encodes D coins c := by
    by_contra hn
    simp [diskCode, hn, F14.DiskCode.perimeter] at h
  simpa only [diskCode, dite_eq_left he] using he.choose_spec

theorem drawing_of_retained (hb : BridgeDrawing) (hr : RingDrawing)
    {p : ℕ} {D : S03.Disk p} (J : JoinedDisk p D) (c : F14.DiskCode)
    (T U : EmbeddedDisk (ST1.representative J.sample.1))
    (hc : c.WellFormed) (hT : DiskGeometry T) (hU : DiskGeometry U)
    (h : retainedEmbedding c T = some U) :
    DrawsAdvance J c T U (advanceCode J c T U) := by
  apply advanceCode_spec
  cases c with
  | point => simp [retainedEmbedding, Option.bind_eq_bind] at h
  | bridge a b => exact hb p D J a b T U hc hT hU h
  | ring q s runs a b => exact hr p D J q s runs a b T U hc hT hU h

theorem list_default_irrelevant {α : Type*} (l : List α) (i : ℕ)
    (hi : i < l.length) (a b : α) : l[i]?.getD a = l[i]?.getD b := by
  rw [List.getElem?_eq_getElem hi]
  rfl

theorem segmentPoint_eq_chain (red : Bool) {p : ℕ} {D : S03.Disk p} (J : JoinedDisk p D)
    (coins : ℕ → Bool) :
    Coloured.pointAt red J coins = clampedChain ((Coloured.segmentAt red J coins).length - 1)
      (fun i =>
        let T := (Coloured.segmentAt red J coins)[i]?.getD (Coloured.interiorAt red J)
        let U := (Coloured.segmentAt red J coins)[i+1]?.getD T
        polygonalPoint J.sample (J.place T.tip)
          (advanceCode J ((F14.DiskCode.retained^[i]) (diskCode D coins)) T U)) := by
  funext t
  simp only [Coloured.pointAt, clampedChain, Nat.sub_sub]

theorem segment_realized_of_finite
    (hinit : InitialGeometry) (hb : BridgeSplitting) (hr : RingSplitting)
    (hinherit : SplitInheritance) (hbdraw : BridgeDrawing) (hrdraw : RingDrawing)
    (hglue : FinitePolygonalGluing) (htrace : FiniteTrace)
    (red : Bool) {p : ℕ} (hp : 0 < p) {D : S03.Disk p} (J : JoinedDisk p D)
    (hJ : Coloured.ExactAt red J) (coins : ℕ → Bool)
    (hc : (diskCode D coins).perimeter = p) :
    (Coloured.segmentAt red J coins).length = (S19.balancedSegment (diskCode D coins)).word.length+1 ∧
    Continuous (Coloured.pointAt red J coins) ∧
    (∀ i, i+1 < (Coloured.segmentAt red J coins).length →
      let T := (Coloured.segmentAt red J coins)[i]?.getD (Coloured.interiorAt red J)
      let U := (Coloured.segmentAt red J coins)[i+1]?.getD T
      DrawsAdvance J ((F14.DiskCode.retained^[i]) (diskCode D coins)) T U
        (advanceCode J ((F14.DiskCode.retained^[i]) (diskCode D coins)) T U)) ∧
    range (Coloured.curveAt red J coins) ⊆ J.place '' (Coloured.interiorAt red J).cell := by
  have henc := encodes_of_perimeter_pos D coins (by omega)
  obtain ⟨hlen, hlong, hsteps⟩ := htrace hb hr hinherit _ _ p (F14.segmentBudget p)
    (diskCode D coins) (Coloured.interiorAt red J) henc.1 henc.2.1 (hinit red p D J hJ)
  have hbudget : 0 < F14.segmentBudget p := by
    unfold F14.segmentBudget
    omega
  have hband : F14.InBand p (diskCode D coins).perimeter := by
    rw [hc]
    constructor <;> omega
  have hnot : diskCode D coins ≠ .point := by
    intro he
    simp [he, F14.DiskCode.perimeter] at hc
    omega
  have hlength : 1 < (Coloured.segmentAt red J coins).length := hlong hbudget hband hnot
  have hdraw : ∀ i, i+1 < (Coloured.segmentAt red J coins).length →
      let T := (Coloured.segmentAt red J coins)[i]?.getD (Coloured.interiorAt red J)
      let U := (Coloured.segmentAt red J coins)[i+1]?.getD T
      DrawsAdvance J ((F14.DiskCode.retained^[i]) (diskCode D coins)) T U
        (advanceCode J ((F14.DiskCode.retained^[i]) (diskCode D coins)) T U) := by
    intro i hi
    obtain ⟨hw, hT, hU, hret, -⟩ := hsteps i hi
    exact drawing_of_retained hbdraw hrdraw J _ _ _ hw hT hU hret
  let states := Coloured.segmentAt red J coins
  let base := fun i : ℕ => J.place (states[i]?.getD (Coloured.interiorAt red J)).tip
  let codes := fun i : ℕ =>
    let T := states[i]?.getD (Coloured.interiorAt red J)
    let U := states[i+1]?.getD T
    advanceCode J ((F14.DiskCode.retained^[i]) (diskCode D coins)) T U
  have hpieces : ∀ i < states.length-1, (codes i).Valid J.sample ∧
      polygonalPoint J.sample (base i) (codes i) 0 = base i ∧
      polygonalPoint J.sample (base i) (codes i) 1 = base (i+1) ∧
      range (fun t : unitInterval => polygonalPoint J.sample (base i) (codes i) t) ⊆
        J.place '' (Coloured.interiorAt red J).cell := by
    intro i hi
    have hi' : i+1 < states.length := by omega
    have hd := hdraw i hi'
    refine ⟨hd.1, hd.2.1, ?_, ?_⟩
    · change polygonalPoint _ _ _ 1 = _
      rw [hd.2.2.1]
      congr 2
      exact list_default_irrelevant states (i+1) hi' _ _
    · exact hd.2.2.2.trans (Set.image_mono (hsteps i hi').2.2.2.2)
  obtain ⟨hcont, hrange⟩ := hglue J.index J.sample (states.length-1) base codes
    (J.place '' (Coloured.interiorAt red J).cell) (by dsimp [states]; omega) hpieces
  have heq : Coloured.pointAt red J coins =
      clampedChain (states.length-1) (fun i => polygonalPoint J.sample (base i) (codes i)) :=
    segmentPoint_eq_chain red J coins
  rw [← heq] at hcont hrange
  refine ⟨?_, hcont, hdraw, ?_⟩
  · simpa only [Coloured.segmentAt, S19.balancedSegment, hc] using hlen
  · simpa only [Coloured.curveAt, dite_eq_left hcont, ContinuousMap.coe_mk] using hrange

theorem SegmentGeometryRealization_assembly
    (h : I01.D10_2)
    (hinit : InitialGeometry) (hb : BridgeSplitting) (hr : RingSplitting)
    (hinherit : SplitInheritance) (hbdraw : BridgeDrawing) (hrdraw : RingDrawing)
    (hglue : FinitePolygonalGluing) (htrace : FiniteTrace) :
    I01.SegmentGeometryRealization := by
  intro red p hp
  have hae := (h p).2.2.2.2.1
  filter_upwards [hae] with x hx
  obtain ⟨J, hsel, hJ⟩ := JoinedDiskRealization_of red p hp x.1
  exact ⟨J, hsel, hJ, segment_realized_of_finite hinit hb hr hinherit hbdraw hrdraw
    hglue htrace red hp J hJ x.2 hx.2.1⟩

#print axioms JoinedDiskRealization_of
#print axioms SegmentGeometryRealization_assembly
end CriticalFK.P506
