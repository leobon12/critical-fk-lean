import CriticalFK.P2047Sound
import CriticalFK.P2047Read
import CriticalFK.P2142Places

/-! P2047: the places of a part are the limit of the finite parts, seen in the chart (`Matched`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2047
open I01 P1856

/-- A part of a piece is a run of cells. -/
theorem part_run {x : PalmSample} (p : MosaicPiece x) (h : Long (requestKind p.request)) (s t : ℚ) :
    p.part s t = run p ⌊(s : ℝ) * size p⌋₊ ⌊(t : ℝ) * size p⌋₊ := by
  obtain ⟨q, first, last, before, after, events, o1, o2⟩ := p
  cases q with
  | sweep n a b =>
    ext z
    exact P1866.mem_part rfl s t z
  | chunk | central | face => rfl
  | _ => simp [Long, requestKind] at h

/-- The kind which the number of the type tells is the kind of the piece. -/
theorem kind_piece {S : Scene} {k κ : ℕ} (h : kindAt S.data.1 k κ) {p} (hp : S.piece k = some p) : requestKind p.request = κ := by
  obtain ⟨d, h⟩ := h
  have hK : P2138.kindsOf S.data.1 = blockKinds ⟨S.code,S.block⟩ := P2138.kinds_number _
  rw [hK] at h
  obtain ⟨i, h1, h2⟩ := Option.bind_eq_some_iff.1 (show ((S.code.groups.getD S.block.val [])[k]?).bind _ = some p from hp)
  unfold blockKinds at h
  rw [List.getElem?_map, h1, Option.map_some] at h
  obtain ⟨r, h3, h4⟩ := Option.map_eq_some_iff.1 (Option.some.inj h)
  have h5 := P1159.piece_at (x := S.real.sample) (P := S.real.scale) (m := S.real.marks) h3
  obtain rfl := Option.some.inj (h2.symm.trans h5)
  rw [P562.readMosaicPiece_request]
  exact congrArg Prod.fst h4

section sample
variable {C : Case} {s : C.Ω × MosaicMarks}

theorem between_eq {k κ : ℕ} (hk : kindAt (seen C s).1 k κ) (hκ : Long κ) (u u' : ℚ) (j : ℕ) :
    between C s k u u' j = C.drawing j s.1 '' refinedCell C.c C.b (C.x.primary.finite j s.1) (C.x.primary.scale j) s.2 (.inr (k,u,u')) := by
  unfold between drawn count refinedCell
  change C.drawing j s.1 '' _ = C.drawing j s.1 '' _
  refine congrArg _ ?_
  change (((C.scene j s).piece k).map _).getD ∅ = (((C.scene j s).piece k).map _).getD ∅
  cases hp : (C.scene j s).piece k with
  | none => rfl
  | some p =>
    simp only [Option.map_some, Option.getD_some]
    exact (part_run p ((kind_piece (S := C.scene j s) hk hp).symm ▸ hκ) u (min u' 1)).symm

theorem matched : Matched := by
  intro C s k κ hk hκ u u' B
  set A : ∀ j, Set (ST1.FlagSphere (ST1.representative (C.x.primary.finite j s.1).2.1.1.1).1.val) := fun j =>
    refinedCell C.c C.b (C.x.primary.finite j s.1) (C.x.primary.scale j) s.2 (.inr (k,u,u')) with hA
  have hb (j) : between C s k u u' j = C.move.symm '' (gaugePlacement C.g C.x s.1 j '' A j) := by
    rw [between_eq hk hκ, image_image]; rfl
  have hw (i : ℕ) : (seen C s).2.2 (k,u,u') i = decide (∃ i', ballUnion i' ⊆ P701.affineSphere C.z C.a '' ballUnion i ∧
      decide (spatialUpperLimit (fun j => gaugePlacement C.g C.x s.1 j '' A j) ∩ ballUnion i').Nonempty = true) := by
    change decide (∃ i', ballUnion i' ⊆ P701.affineSphere C.z C.a '' ballUnion i ∧
      I01.blockPlaces C.g C.x C.c C.b s (Encodable.encode (Sum.inr (k,u,u') : RefineCode)) i' = true) = _
    unfold I01.blockPlaces
    simp only [part_code]
    rfl
  constructor
  · intro h δ hδ
    have h1 : spatialUpperLimit (fun j => gaugePlacement C.g C.x s.1 j '' A j) ⊆ C.move '' Metric.closedBall (rationalCenter B) B.2.2 := by
      refine P2142.limit_of_within (w := (seen C s).2.2 (k,u,u')) (fun i hi i' hi' hne => ?_) h
      rw [hw] at hi
      exact of_decide_eq_false hi ⟨i', by rw [← C.move_eq]; exact hi', decide_eq_true hne⟩
    obtain ⟨η, hη, hcont⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous C.move.symm.continuous) δ hδ
    filter_upwards [P2142.near_limit h1 hη] with j hj
    rw [hb]
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨_, ⟨q, hq, rfl⟩, h2⟩ := hj y hy
    have h3 := hcont h2
    rw [C.move.symm_apply_apply] at h3
    have := Metric.mem_closedBall.1 hq
    rw [Metric.mem_closedBall]
    linarith [dist_triangle (C.move.symm y) q (rationalCenter B)]
  · intro h i hi
    rw [hw]
    refine decide_eq_false ?_
    rintro ⟨i', h1, h2⟩
    obtain ⟨z, hz, hz'⟩ := of_decide_eq_true h2
    obtain ⟨y, hy, rfl⟩ := h1 hz'
    rw [← C.move_eq] at hz
    obtain ⟨N, hN⟩ := eventually_atTop.1 h
    have hc : IsClosed (C.move '' Metric.closedBall (rationalCenter B) (B.2.2 : ℝ)) := C.move.isClosedMap _ Metric.isClosed_closedBall
    have h3 : (⋃ j ≥ N, gaugePlacement C.g C.x s.1 j '' A j) ⊆ C.move '' Metric.closedBall (rationalCenter B) B.2.2 := by
      refine iUnion₂_subset fun j hj z hz => ?_
      have := hN j hj
      rw [hb] at this
      exact ⟨C.move.symm z, this (mem_image_of_mem _ hz), C.move.apply_symm_apply z⟩
    have h4 := closure_minimal h3 hc (mem_iInter.1 hz N)
    obtain ⟨y', h5, h6⟩ := h4
    obtain rfl := C.move.injective h6
    exact disjoint_left.1 hi hy h5
end sample

end CriticalFK.P2047
#print axioms CriticalFK.P2047.matched
