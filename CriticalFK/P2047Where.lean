import CriticalFK.P2047Twins
import CriticalFK.P2047Goals
import CriticalFK.P2051Rows
import CriticalFK.P1772
import CriticalFK.P2141

/-! P2047, reading the signature: a sweep of the block with the number r is the piece k (`sweep_at`), entries after the terminals (`late_iff`), and the path, the duration
and the perimeters which the values and entries of the signature show (`path_seen`, `time_seen`, `size_seen`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2047
open I01 P1856 P2138
open P2051 (group request)
open P2129 (Num pc)
open P594 (perimOf)

theorem order_length {κ : ℕ → Option (ℕ × Bool)} {ψ : ℕ → Option ℕ} {n : ℕ} (H : ∀ i, (ψ i).isSome ↔ (κ i).map Prod.fst = some n) (g : List ℕ) :
    ∀ s, (((g.map κ).zipIdx s).filter fun a => a.1.map Prod.fst = some n).length = (g.filterMap ψ).length := by
  induction g with
  | nil => simp
  | cons i g ih =>
    intro s
    rw [List.map_cons, List.zipIdx_cons]
    cases hi : ψ i with
    | none =>
      have h1 : ¬ (κ i).map Prod.fst = some n := fun h1 => by simpa [hi] using (H i).2 h1
      rw [List.filterMap_cons_none hi, List.filter_cons_of_neg (by simpa using h1), ih]
    | some w =>
      have h1 : (κ i).map Prod.fst = some n := (H i).1 (by simp [hi])
      rw [List.filterMap_cons_some hi, List.filter_cons_of_pos (by simpa using h1), List.length_cons, List.length_cons, ih]

theorem place_lt {κ : ℕ → Option (ℕ × Bool)} {ψ : ℕ → Option ℕ} {n : ℕ} (H : ∀ i, (ψ i).isSome ↔ (κ i).map Prod.fst = some n) (g : List ℕ) (r : ℕ) :
    placeIn (g.map κ) n r ≠ none ↔ r < (g.filterMap ψ).length := by
  unfold placeIn
  rw [← order_length H g 0, Ne, Option.map_eq_none_iff, List.getElem?_eq_none_iff, not_le]

section scene
variable {S : Scene}

theorem late_iff (hF : S.Fit) {e : ℕ} : Late S.data.1 e ↔ (compiledLayout S.code S.block).terminals.length ≤ e := by
  have hK : kindsOf S.data.1 = blockKinds ⟨S.code,S.block⟩ := kinds_number _
  have h1 : ∀ r, placeIn (kindsOf S.data.1) 6 r ≠ none ↔ r < (compiledLayout S.code S.block).terminals.length := fun r => by
    rw [hK, terminals_eq hF]
    refine place_lt (κ := fun i => ((mosaicRequests S.code.key.requests)[i]?).map fun r => (requestKind r,addressBlue r.address)) (fun i => ?_) (group S) r
    unfold termOf retainedTerminal
    cases (mosaicRequests S.code.key.requests)[i]? with
    | none => simp
    | some q => cases q <;> simp [requestKind]
  unfold Late
  simp only [h1]
  exact ⟨fun h => not_lt.1 fun h2 => lt_irrefl _ (h _ h2), fun h r h2 => h2.trans_le h⟩

theorem sweep_at (hF : S.Fit) {k i a t u r} (H : Num S k i (.sweep a t u)) (h : placeIn (kindsOf S.data.1) 1 r = some k) :
    (compiledLayout S.code S.block).sweeps[r]? = some (sweepRank (mosaicRequests S.code.key.requests) i) := by
  have hK : kindsOf S.data.1 = blockKinds ⟨S.code,S.block⟩ := kinds_number _
  rw [hK] at h
  have h1 : r < (compiledLayout S.code S.block).sweeps.length := by
    rw [sweeps_eq hF]
    refine (place_lt (κ := fun i => ((mosaicRequests S.code.key.requests)[i]?).map fun r => (requestKind r,addressBlue r.address)) (fun i => ?_) (group S) r).1
      (show placeIn (blockKinds ⟨S.code,S.block⟩) 1 r ≠ none by rw [h]; simp)
    unfold sweepOf
    cases (mosaicRequests S.code.key.requests)[i]? with
    | none => simp
    | some q => cases q <;> simp [MosaicRequest.isSweep, requestKind]
  have h2 := List.getElem?_eq_getElem h1
  obtain ⟨k', i', a', t', u', g1, g2, -, g4⟩ := sweep_place hF h2
  obtain rfl : k' = k := Option.some.inj (g1.symm.trans h)
  obtain rfl : i' = i := Option.some.inj (g2.symm.trans H.1)
  rw [h2, g4]
end scene

theorem dim_number (q : LocalChartType) : dimOf (localNumber q) = q.1.dim q.2 := by
  have h : ∃ q', localNumber q' = localNumber q := ⟨q, rfl⟩
  unfold dimOf
  rw [dite_eq_left h]
  have h1 := congrArg List.length (P2051.rows_of (sameLocal_of_number h.choose_spec))
  rwa [List.length_map, List.length_map] at h1

section sample
variable {C : Case} {s : C.Ω × MosaicMarks}

theorem path_seen {r σ : ℕ} (h : (compiledLayout C.c C.b).sweeps[r]? = some σ) : pathAt (seen C s) r = (C.L.cut C.c s).1.2.2 σ := by
  change (match (compiledLayout C.c C.b).sweeps[r]? with | some i => (C.L.cut C.c s).1.2.2 i | none => stepWordPath 0 []) = _
  rw [h]

theorem time_seen {r σ : ℕ} (h : (compiledLayout C.c C.b).sweeps[r]? = some σ) : timeAt (seen C s) r = (C.L.cut C.c s).1.2.1 σ := by
  have hd : dimOf (seen C s).1 = C.c.dim C.b := dim_number ⟨C.c,C.b⟩
  unfold timeAt
  rw [hd]
  have hr := (List.getElem?_eq_some_iff.1 h).1
  simp only [seen, view, Case.sight, P1625.movedSignature, localSignature, entryData, scaleParameter]
  rw [List.append_assoc, List.getElem?_append_right (by simp), List.length_ofFn, Nat.add_sub_cancel_left, List.getElem?_append_left (by simpa using hr),
    List.getElem?_map, h]
  rfl

theorem size_seen {e : ℕ} {t : S12.PrimaryInput} {l : S12.Address} (h : (C.L.cut C.c s).2.2 (some C.b) e = P1163.subtree l t) :
    sizeAt (seen C s) e = perimOf (t l) := by
  unfold sizeAt
  change P1295.nodePerim (normalTree _ ((C.L.cut C.c s).2.2 (some C.b) e) []) = _
  rw [P2141.perim_normal, h, ← P1696.perimOf_root]
  unfold P1295.nodePerim perimOf
  cases P1163.subtree l t [] <;> rfl
end sample
end CriticalFK.P2047
#print axioms CriticalFK.P2047.late_iff
#print axioms CriticalFK.P2047.sweep_at
#print axioms CriticalFK.P2047.time_seen
#print axioms CriticalFK.P2047.size_seen
