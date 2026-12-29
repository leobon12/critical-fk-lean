import CriticalFK.P1981Outer

/-! P1981. A label has one number in each interface which a sweep, a central slice or a slice of a designated ring creates. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1981
open I01 S08 S03 P799 P965 P1645 P872 P865 P1893
open P1647
open P1648 (rimB rimB_eq root_disks inner_mono central_read face_read outer_one)
open P1302 (callers childStep readsTarget)
open P1751 (requests)
open P873 (child IsCentral)

variable {ch : FiniteChartCode} {Q : ℕ → ℝ} {M : ℕ → MosaicMarks} {X : ℕ → PalmSample} {n n' : S12.Address} {S : ℕ → List (ℕ × ℕ)}

theorem arc_one {B : List ℕ} (hB : B.Nodup) {f : ℕ → ℕ} {u w : ℕ} (h : ∀ r, r < w → f r < B.length)
    (hf : ∀ r r', r < w → r' < w → f r = f r' → r = r') : One (arc B f u w).zipIdx := by
  have : (arc B f u w).Nodup := by
    refine List.Nodup.map_on (fun r hr r' hr' e => ?_) List.nodup_range'
    have k := List.mem_range'_1.1 hr; have k' := List.mem_range'_1.1 hr'
    have q := h r (by omega); have q' := h r' (by omega)
    rw [List.getElem?_eq_getElem q, List.getElem?_eq_getElem q'] at e
    exact hf r r' (by omega) (by omega) ((hB.getElem_inj_iff).1 e)
  exact fun v b b' a a' => zipIdx_unique this a a'

theorem arc_one_back {B : List ℕ} (hB : B.Nodup) {N u w : ℕ} (hN : B.length = N) (hw : w ≤ N) : One (arc B (fun r => (N - r) % N) u w).zipIdx := by
  refine arc_one hB (fun r hr => by rw [hN]; exact Nat.mod_lt _ (by omega)) fun r r' h h' e => ?_
  have key : ∀ r, r < w → (N - r) % N = if r = 0 then 0 else N - r := fun r hr => by
    split_ifs with h0
    · subst h0; simp
    · exact Nat.mod_eq_of_lt (by omega)
  rw [key r h, key r' h'] at e
  split_ifs at e <;> omega

theorem sweep_one (E : Env ch Q M X) {i : ℕ} {t u : MosaicTime} (hi : (requests ch)[i]? = some (.sweep n t u)) (s0 : F14.Side) (j : ℕ) :
    One (newLabels (X j) (Q j) ch.key.requests (M j) n t u s0) := by
  obtain ⟨c, w, h1, h2, h3⟩ := live E (reads_sweep hi) (.sweep_last (List.mem_of_getElem? hi)) j
  unfold newLabels
  split
  · rename_i z w' hz hw
    cases h3.symm.trans hw
    exact (one_side (valid_state h1 h2 h3).2.1 s0).filter _
  · exact fun v b b' h => by simp at h

theorem central_one (E : Env ch Q M X) {i : ℕ} {a b : MosaicTime} (hi : (requests ch)[i]? = some (.central a b)) (k : ℕ) :
    ∀ᶠ j in atTop, One (chartInterface (X j) (Q j) ch.key.requests (M j) (i, true, k)) := by
  filter_upwards [central_ev E, palm_blue E] with j ⟨pair, c, c', hp, h1, h2, h4, h5⟩ hb
  obtain ⟨q1, q2, q3, q4, q5⟩ := central_read hi (legal (E.draft j) hi) hp
  rcases k with - | - | k
  · rw [q3, ← h2]
    refine arc_one (P656.boundary_nodup _ (mosaic_valid h1).1) (fun r hr => ?_) fun r r' _ _ e => e
    rw [P656.boundary_length, h2, (P874.central_split _ hp).2.1]; exact hr.trans_le q2
  · rw [q4, ← h5]
    refine arc_one_back (P656.boundary_nodup _ (mosaic_valid h4).1) ?_ ((inner_mono _ q2).trans hb.2.2.le)
    rw [P656.boundary_length, h5, (P874.central_split _ hp).2.2.1]
  · rw [q5]; exact fun v b b' h => by simp at h

theorem ring_one (E : Env ch Q M X) {i : ℕ} {r : MosaicRequest} (hi : (requests ch)[i]? = some r) (hr : isRing r = true) (k : ℕ) :
    ∀ᶠ j in atTop, One (chartInterface (X j) (Q j) ch.key.requests (M j) (i, true, k)) := by
  filter_upwards [ring_state E hi hr] with j ⟨c, z, e, s, runs, h1, h2, h3, h4, h5, h6, h7, h8⟩
  have hv := legal (E.draft j) hi
  obtain ⟨z', e', s', runs', k1, -, k3, k4, k5, -, k6, k7⟩ := face_read hi hr hv
  cases h3.1.symm.trans k1.1; cases h3.2.symm.trans k1.2; cases h7.symm.trans k3
  rcases k with - | - | k
  · obtain ⟨-, -, -, -, q5, q6⟩ := outer_one hi hr hv h1 h2 h3 h7 (by omega) (valid_state h1 h2 h5) h4
    intro v b b' hb hb'
    obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 (q6 v (List.mem_map.2 ⟨_, hb, rfl⟩)).1
    have a1 := ((q5 p b).1 ⟨p, v, b, rfl, rfl, hp, hb⟩).2.2
    have a2 := ((q5 p b').1 ⟨p, v, b', rfl, rfl, hp, hb'⟩).2.2
    omega
  · have hsum := ((step_lengths k1.1 k1.2).2 s runs h7).1
    have hall := (P1646.Gap5_of.2 _ _ _ z e s runs k1.1 k1.2 h7).2.1
    have hle := (inner_mono (facePanel (X j).2.1 z e) k5).trans hall.le
    rw [k6]
    refine arc_one_back (P656.boundary_nodup _ ?_) (by rw [P656.boundary_length, hsum]) (by split_ifs <;> omega)
    exact P656.trace_child_injective _ (List.mem_of_getElem? (by simpa [mosaicTrace, h1] using h3.2))
  · rw [k7]; exact fun v b b' h => by simp at h

end CriticalFK.P1981
