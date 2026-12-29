import CriticalFK.P623Plan
import CriticalFK.P622Move

/-! P782, part 2: a valid record moved by three marks is valid, with explicit charts and side. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P782
open ST3 S08

theorem seen_through (M : Sphere ≃ₜ Sphere) (Γ : LoopCollection) (L : Loop) :
    S49.SeenThrough M Γ (mapCollection M.symm Γ) L (L.map M.symm) := by
  have back (K : Loop) : M '' (K.map M.symm).trace = K.trace := by
    rw [P38.loop_map_trace]
    exact M.toEquiv.image_symm_image K.trace
  obtain ⟨b, hb⟩ := mapCollection_spec M.symm Γ
  refine ⟨⟨b.symm, fun i => ?_⟩, (back L).symm⟩
  have h := hb (b.symm i)
  rw [b.apply_symm_apply] at h
  rw [h, back]

/-- The moved pole lies in the transported side exactly when that side is the outer one. -/
theorem side_eq {M : Sphere ≃ₜ Sphere} {A : Set Sphere} {L' : Loop} {s : Bool}
    (hp : (OnePoint.infty : Sphere) ∉ L'.trace) (h : A = M '' sideDomain L' s) :
    decide (M OnePoint.infty ∈ A) = s := by
  have hin : (OnePoint.infty : Sphere) ∈ connectedComponentIn L'.traceᶜ OnePoint.infty :=
    mem_connectedComponentIn hp
  have e : M OnePoint.infty ∈ A ↔ (OnePoint.infty : Sphere) ∈ sideDomain L' s := by
    rw [h, M.injective.mem_set_image]
  cases s
  · refine decide_eq_false fun hm => ?_
    have hm' : (OnePoint.infty : Sphere) ∈ loopInterior L' := by simpa [sideDomain] using e.1 hm
    exact hm' (Or.inr hin)
  · exact decide_eq_true (e.2 (by simpa [sideDomain] using hin))

/-- `P622.move_valid` with its charts and its side written out. -/
theorem move_explicit {x y : ST2.State} {Γ Γ' : LoopCollection} {L L' : Loop}
    {side : Bool} {q : QuantumPair} {e : Bool → SphereClosureMap}
    {Δ : Bool → LoopCollection} (M : Sphere ≃ₜ Sphere)
    (h : CutRecord.Valid 2 ((x, Γ, L, side), q, e, Δ))
    (hm : ST2.IsMobius M) (hf : y.1 = ST2.recoordinate 2 x.1 M)
    (ha : (y.2 : Measure Sphere) = (x.2 : Measure Sphere).map M.symm)
    (hl : L.IsSimple) (hl' : L'.IsSimple)
    (hp' : (OnePoint.infty : Sphere) ∉ L'.trace)
    (ht : S49.SeenThrough M Γ Γ' L L') :
    CutRecord.Valid 2 ((y, Γ', L', decide (M OnePoint.infty ∈ sideDomain L side)), q,
      fun s => P622.moveClosure M (e s), Δ) := by
  have hp := P622.valid_avoids_pole h
  obtain ⟨side', hs1, hs2⟩ := P622.move_sides M hl' hp hp' ht.2 side
  rw [side_eq hp' hs1]
  obtain ⟨⟨hpos, hv, hv1, hphase, hvol, hc1, hc2, hi1, hi2, hlen1, hlen2, hseam⟩,
    hd1, hd2⟩ := h
  have cut1 := P622.move_cut M hm hf ha hs1 (P495.sideDomain_open hl' hp' side') hc1
  have cut2 := P622.move_cut M hm hf ha hs2 (P495.sideDomain_open hl' hp' (!side')) hc2
  obtain ⟨b, hb⟩ := ht.1
  refine ⟨⟨hpos, hv, hv1, hphase, ?_, cut1, cut2, M.symm.injective.comp hi1,
      M.symm.injective.comp hi2, hlen1, hlen2, ?_⟩, ?_, ?_⟩
  · exact hvol.trans ((P170.interiorCut_area hc1).trans (P170.interiorCut_area cut1).symm)
  · intro t
    have hmem (ν : Measure ℂ) (u : ℝ) : S04.boundaryLabel ν (-1) u ∈ closedBall (0 : ℂ) 1 := by
      have hm := P91.label_mem ν (by simp [S04.boundaryCircle] : (-1 : ℂ) ∈ S04.boundaryCircle) u
      have hn : ‖S04.boundaryLabel ν (-1) u‖ = 1 := hm
      simpa only [mem_closedBall, dist_zero_right] using hn.le
    rw [P622.closure_move M _ (hmem _ _), P622.closure_move M _ (hmem _ _), hseam t]
  · exact P622.move_decoration M b hb hs1 (P622.decoration_in_disk hc1 hi1 hl hp hd1) hd1
  · exact P622.move_decoration M b hb hs2 (P622.decoration_in_disk hc2 hi2 hl hp hd2) hd2

/-- Three distinct marks, the third off the loop, keep a record valid. -/
theorem moved_valid {r : CutRecord} {p : Fin 3 → ST2.Sphere} (h : r.Valid 2)
    (hl : r.1.2.2.1.IsSimple) (hd : ST2.DistinctMarks p) (hp : p 2 ∉ r.1.2.2.1.trace) :
    CutRecord.Valid 2 (P623.movedPalm r.1 p, r.2.1,
      fun s => P622.moveClosure (ST2.normalizingMap p) (r.2.2.1 s), r.2.2.2) := by
  obtain ⟨⟨x, Γ, L, side⟩, q, e, Δ⟩ := r
  have hinf : ST2.normalizingMap p OnePoint.infty = p 2 := (ST2.normalizingMap_spec hd).2 2
  refine move_explicit (ST2.normalizingMap p) h (ST2.normalizingMap_spec hd).1 rfl
    (P49.resampledState_area x p) hl (P38.loop_map_simple _ hl) (fun hm => hp ?_)
    (seen_through _ Γ L)
  have h2 := mem_image_of_mem (ST2.normalizingMap p) hm
  rwa [← (seen_through (ST2.normalizingMap p) Γ L).2, hinf] at h2

end CriticalFK.P782
