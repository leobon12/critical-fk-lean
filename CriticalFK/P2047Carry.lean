import CriticalFK.P2047Frame
import CriticalFK.P2047Goals
import CriticalFK.P2047Cells
import CriticalFK.P2142Places

/-! P2047, from the runs of a caller to the drawn cells of a sweep of the block: a run of cells is part of a run of steps (`run_explored`), and what is near a point on the
sphere of the maps is near a point in the drawing (`carry`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2047
open I01 P1856 P2142
open P2129 (Num pc)
open P1159 (seqData)

theorem run_explored {x : PalmSample} {P : ℝ} {q : MosaicRequests} {m : MosaicMarks} {i : ℕ} {n a : S12.Address} {y z : MosaicTime}
    (hf : mosaicCaller x n = finiteCaller x a) (lo hi : ℕ) :
    run (readMosaicPiece x P q m i (.sweep n y z)) lo hi ⊆ exploredCell x a (requestStep x P q m n y + lo) (requestStep x P q m n y + hi) := by
  rintro w ⟨b, e, h1, h2, h3, h4⟩
  have ht := P1374.trace_same hf
  have hE : (readMosaicPiece x P q m i (.sweep n y z)).events = ((mosaicTrace x n).drop (requestStep x P q m n y)).take (requestStep x P q m n z - requestStep x P q m n y) := rfl
  set f := requestStep x P q m n y with hfd
  have get : ∀ {b e}, (readMosaicPiece x P q m i (.sweep n y z)).events[b]? = some e → (requestTrace x a)[f + b]? = some e := fun {b e} h => by
    rw [hE, List.getElem?_take] at h
    split_ifs at h
    rwa [List.getElem?_drop, ht] at h
  refine ⟨f + b, e, by omega, by omega, get h3, h4.imp id fun ⟨r, h5, h6⟩ => ⟨r, ?_, h6⟩⟩
  have hs : mosaicState x n f = requestState x a f := by unfold mosaicState requestState; rw [hf]
  unfold MosaicPiece.eventBefore at h5
  split_ifs at h5 with h0
  · rw [h0, add_zero, ← hs]; exact h5
  · obtain ⟨e', h7, rfl⟩ := Option.map_eq_some_iff.1 h5
    have h8 := get h7
    cases hc : finiteCaller x a with
    | none => simp [requestTrace, hc] at h8
    | some c =>
      have h9 : requestTrace x a = callerTrace x.2.1 c := by simp [requestTrace, hc]
      rw [h9] at h8
      unfold requestState
      rw [hc, Option.bind_eq_bind, Option.bind_some, ite_eq_right (by omega), show f + b - 1 = f + (b - 1) by omega, h8]; rfl

/-- The late maps, as one sequence. -/
abbrev late (C : Case) (s : C.Ω × MosaicMarks) (N : ℕ) : PrimaryData Unit := seqData (fun j => C.x.primary.scale (j + N)) (fun j => C.x.primary.finite (j + N) s.1)
  (C.x.primary.limit s.1).tree fun j => C.x.primary.placement s.1 (j + N)

/-- First step of the sweep, one step after the last. -/
abbrev first (C : Case) (s : C.Ω × MosaicMarks) (N : ℕ) (n : S12.Address) (y : MosaicTime) (j : ℕ) : ℕ :=
  requestStep (C.x.primary.finite (j + N) s.1) (C.x.primary.scale (j + N)) (mosaicRequests C.c.key.requests) s.2 n y

section
variable {C : Case} {s : C.Ω × MosaicMarks} {N k i : ℕ} {n a : S12.Address} {y z : MosaicTime}

/-- The number of a piece does not depend on the size. -/
theorem num_all {j : ℕ} {r} (H : Num (C.scene j s) k i r) (j' : ℕ) : Num (C.scene j' s) k i r := H

theorem cell_of {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (ω : Ω) (j : ℕ) (l : S12.Address) :
    finitePrimaryCell p ω j l = ((finiteCaller (p.finite j ω) l).map fun c => p.placement ω j '' c.disk.cell).getD ∅ := by
  unfold finitePrimaryCell
  cases finiteCaller (p.finite j ω) l <;> rfl

theorem anchored_late (F : P1471.Spot C.x.primary s.1) : Anchored (late C s N) () := fun l ε hε => by
  obtain ⟨q, hq⟩ := anchored F l ε hε
  refine ⟨q, ((P1471.shift_ev (Q := fun j => ∃ z ∈ finitePrimaryCell C.x.primary s.1 j l, dist z q < ε) N).2 hq).mono fun j hj => ?_⟩
  have h1 : finitePrimaryCell (late C s N) () j l = finitePrimaryCell C.x.primary s.1 (j + N) l := by rw [cell_of, cell_of]; rfl
  rw [h1]; exact hj

/-- **What is near a point stays near a point in the drawing.** -/
theorem carry (H : Num (C.scene 0 s) k i (.sweep n y z)) (hf : P873.Follows (late C s N) () n a) {ε : ℝ} (hε : 0 < ε) :
    ∃ ε' : ℝ, 0 < ε' ∧ ∀ (M M' : ℕ → ℕ) (q : ST1.Sphere),
      Nearly (late C s N) () a (fun j => first C s N n y j + M (j + N)) (fun j => first C s N n y j + M' (j + N)) ε' q →
        ∀ᶠ j in atTop, ∀ w ∈ drawn (C.scene j s) k (M j) (M' j), dist w (chart C s q) < ε := by
  obtain ⟨ε', h1, h2⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous (chart C s).continuous) ε hε
  refine ⟨ε', h1, fun M M' q hq => (P1471.shift_ev (Q := fun j => ∀ w ∈ drawn (C.scene j s) k (M j) (M' j), dist w (chart C s q) < ε) N).1 ?_⟩
  filter_upwards [hq, hf] with j h3 h4 w hw
  rw [drawn_num (num_all H (j + N))] at hw
  obtain ⟨u, hu, rfl⟩ := hw
  exact h2 (h3 _ (mem_image_of_mem _ (run_explored h4 _ _ hu)))

theorem count_frame (H : Num (C.scene 0 s) k i (.sweep n y z)) (hf : P873.Follows (late C s N) () n a)
    (hl : ∀ᶠ j in atTop, first C s N n z j ≤ (requestTrace (C.x.primary.finite (j + N) s.1) a).length) :
    ∀ᶠ j in atTop, count (C.scene (j + N) s) k = first C s N n z j - first C s N n y j := by
  filter_upwards [hf, hl] with j h1 h2
  rw [count_num (num_all H (j + N))]
  have h1 : mosaicCaller (C.x.primary.finite (j + N) s.1) n = finiteCaller (C.x.primary.finite (j + N) s.1) a := h1
  change (((mosaicTrace (C.x.primary.finite (j + N) s.1) n).drop (first C s N n y j)).take (first C s N n z j - first C s N n y j)).length = _
  rw [P1374.trace_same h1, List.length_take, List.length_drop]
  omega
end
end CriticalFK.P2047
#print axioms CriticalFK.P2047.carry
#print axioms CriticalFK.P2047.count_frame
