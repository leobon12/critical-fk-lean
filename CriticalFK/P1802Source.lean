import CriticalFK.P1802Head

/-! P1802: one good sample. A created interface has every label once (`source_unique`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1802
open I01 S08 P872 P865 P1514 P1647 P1648 P965
open P865 (pieces_get pieceAt request_eq fine_of)
open P873 (IsCentral)

variable {x : PalmSample} {P : ℝ} {m : MosaicMarks} {h i k v b : ℕ} {r : MosaicRequest}

/-- Every label stands at one position only. -/
def Once (S : List (ℕ × ℕ)) : Prop := ∀ v a a', (v, a) ∈ S → (v, a') ∈ S → a = a'

theorem once_nil : Once [] := fun _ _ _ h => (List.not_mem_nil h).elim
theorem Once.filter {S : List (ℕ × ℕ)} (h : Once S) (p : ℕ × ℕ → Bool) : Once (S.filter p) :=
  fun v a a' h1 h2 => h v a a' (List.mem_filter.1 h1).1 (List.mem_filter.1 h2).1

theorem once_side {f : SlotFrame} (hf : f.Valid) (s : F14.Side) : Once (sideLabels f s) := by
  intro v a a' h1 h2
  rcases mem_sideLabels.1 h1 with ⟨h3, h4⟩ | ⟨q, h3, h4⟩ <;> rcases mem_sideLabels.1 h2 with ⟨h5, h6⟩ | ⟨q', h5, h6⟩
  · omega
  · exact (P669.active_notMem hf s (h4 ▸ List.mem_of_getElem? h6)).elim
  · exact (P669.active_notMem hf s (h6 ▸ List.mem_of_getElem? h4)).elim
  · have := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.1 h4).1 (P669.side_nodup hf s)).1 (h4.trans h6.symm)
    omega

/-- A part of a list without repetitions, read through an injective numbering. -/
theorem once_arc {B : List ℕ} (hB : B.Nodup) {f : ℕ → ℕ} {u w : ℕ} (hf : ∀ r, u ≤ r → r < w → f r < B.length)
    (hi : ∀ r r', u ≤ r → r < w → u ≤ r' → r' < w → f r = f r' → r = r') : Once (arc B f u w).zipIdx := by
  intro v a a' h1 h2
  rw [List.mem_zipIdx_iff_getElem?] at h1 h2
  obtain ⟨h3, h4⟩ := get_range.1 h1
  obtain ⟨h5, h6⟩ := get_range.1 h2
  have k1 := hf (u + a) (by omega) (by omega)
  have k2 := hf (u + a') (by omega) (by omega)
  dsimp only at h4 h6
  rw [List.getElem?_eq_getElem k1, Option.getD_some] at h4
  rw [List.getElem?_eq_getElem k2, Option.getD_some] at h6
  have := hi _ _ (by omega) (by omega) (by omega) (by omega) (hB.getElem_inj_iff.1 (h4.trans h6.symm))
  omega

theorem back_inj {N r r' : ℕ} (h : r < N) (h' : r' < N) (e : (N - r) % N = (N - r') % N) : r = r' := by
  rcases Nat.eq_zero_or_pos r with rfl | h1 <;> rcases Nat.eq_zero_or_pos r' with rfl | h2
  · rfl
  · rw [Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at e; omega
  · rw [Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at e; omega
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e; omega

theorem once_back {B : List ℕ} (hB : B.Nodup) {N u w : ℕ} (hN : B.length = N) (hw : w ≤ N) : Once (arc B (fun r => (N - r) % N) u w).zipIdx :=
  once_arc hB (fun r _ h => by rw [hN]; exact Nat.mod_lt _ (by omega)) fun r r' _ h1 _ h2 e => back_inj (by omega) (by omega) e

theorem source_unique {c : FiniteChartCode} (N : P1684.Nice c x P m) (i k : ℕ) : Once (chartInterface x P c.key.requests m (i, true, k)) := by
  cases hi : (mosaicRequests c.key.requests)[i]? with
  | none =>
    have : chartInterface x P c.key.requests m (i, true, k) = [] := by simp only [chartInterface, pieces_get, pieceAt, hi, Option.map_none]
    rw [this]; exact once_nil
  | some r =>
  have hv := N.adm.valid i r hi
  have nil : ∀ {S : List (ℕ × ℕ)}, S = [] → Once S := fun h => h ▸ once_nil
  have ring : isRing r = true → Once (chartInterface x P c.key.requests m (i, true, k)) := by
    intro hr
    obtain ⟨-, hc⟩ := ring_jump hr
    obtain ⟨d, hd, h0⟩ := P1684.trace_pos N (named_of_occurs (occurs_of hi hc))
    obtain ⟨z, e, s, runs, k1, -, k3, k4, k5, ⟨ρ, k6, k7⟩, k8, k9⟩ := face_read hi hr hv
    obtain ⟨z', hz', hpe, -, -, hn⟩ := step_data hd k1.2
    cases k1.1.symm.trans hz'
    rcases k with - | - | k
    · by_cases h2 : 2 ≤ runs.length
      · have hw := valid_state hd h0 hn
        obtain ⟨-, -, -, -, h3, h4⟩ := outer_one hi hr hv hd h0 k1 k3 h2 hw hpe
        intro v a a' g1 g2
        obtain ⟨q, hq⟩ := List.mem_iff_getElem?.1 (h4 v (List.mem_map.2 ⟨_, g1, rfl⟩)).1
        have f1 := ((h3 q a).1 ⟨q, v, a, rfl, rfl, hq, g1⟩).2.2
        have f2 := ((h3 q a').1 ⟨q, v, a', rfl, rfl, hq, g2⟩).2.2
        omega
      · intro v a a' g1 g2
        rw [k7] at g1 g2
        have key : ∀ {a}, (v, a) ∈ ((if s = .left then List.range' ⌊(runs.length : ℝ) * (cuts m r).1⌋₊ (⌊(runs.length : ℝ) * (cuts m r).2⌋₊ - ⌊(runs.length : ℝ) * (cuts m r).1⌋₊)
            else List.range' (runs.length - ⌊(runs.length : ℝ) * (cuts m r).2⌋₊) (⌊(runs.length : ℝ) * (cuts m r).2⌋₊ - ⌊(runs.length : ℝ) * (cuts m r).1⌋₊)).map
            fun r => if r = 0 then ρ else e.after.disk.boundary[r - 1]?.getD 0).zipIdx → a = 0 := by
          intro a h
          rw [List.mem_zipIdx_iff_getElem?] at h
          have := (List.getElem?_eq_some_iff.1 h).1
          split_ifs at this <;> simp only [List.length_map, List.length_range'] at this <;> omega
        rw [key (List.mem_filter.1 g1).1, key (List.mem_filter.1 g2).1]
    · rw [k8]
      have hsum := ((P1645.step_lengths k1.1 k1.2).2 s runs k3).1
      have hall := (P1646.Gap5_of.2 _ _ _ z e s runs k1.1 k1.2 k3).2.1
      have hle := (inner_mono (facePanel x.2.1 z e) k5).trans hall.le
      exact once_back (P656.boundary_nodup _ (P1118.child_fit k1.2).injective) (by rw [P656.boundary_length, hsum]) (by split_ifs <;> omega)
    · exact nil (k9 k)
  cases r with
  | bridge a ε =>
    refine nil ?_
    rw [interface_eq x P hi]; simp only [ite_true, MosaicPiece.outputs, request_eq]; rfl
  | fresh a => exact nil (by rw [interface_eq x P hi]; rfl)
  | terminal a t => exact nil (by rw [interface_eq x P hi]; rfl)
  | face a ε => exact ring rfl
  | chunk a ε t u => exact ring rfl
  | sweep n t u =>
    rcases source_eq (m := m) hi k with ⟨s0, h1⟩ | h1
    · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hv.2.1
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hv.2.2.1
      change mosaicState x n (requestStep x P (mosaicRequests c.key.requests) m n t) = some z at hz
      change mosaicState x n (requestStep x P (mosaicRequests c.key.requests) m n u) = some w at hw
      rw [h1, newLabels_eq hz hw]
      obtain ⟨d, hd, h0⟩ := P1684.trace_pos N (named_of_occurs (occurs_of hi (by rintro ⟨_, _, h⟩; cases h)))
      exact (once_side (valid_state hd h0 hw).2.1 s0).filter _
    · exact nil (h1 _ _)
  | central a b =>
    obtain ⟨d, hd, h0⟩ := P1684.trace_pos N (n := []) (.inl rfl)
    obtain ⟨d', hd', h0'⟩ := P1684.trace_pos N (n := [0]) (.inr (.inl rfl))
    obtain ⟨pair, hp, -⟩ := Option.bind_eq_some_iff.mp (show mosaicCaller x [] = some d from hd)
    obtain ⟨c1, c2, g1, g2, g3, g4⟩ := root_disks hp
    cases hd.symm.trans g1
    cases hd'.symm.trans g3
    obtain ⟨l1, l2, l3, l4, l5⟩ := central_read hi hv hp
    have hb : (0 < palmBlue x → innerBefore (centralPanel x) (palmBlue x) = palmRed x) := (P1646.Gap5_of.1 x pair hp).2
    rcases k with - | - | k
    · rw [l3]
      refine once_arc (g2 ▸ P656.boundary_nodup _ (disk_inj hd h0)) (fun r _ h => ?_) fun r r' _ _ _ _ h => h
      rw [P656.boundary_length, (P874.central_split _ hp).2.1]; exact h.trans_le l2
    · rw [l4]
      exact once_back (g4 ▸ P656.boundary_nodup _ (disk_inj hd' h0')) (by rw [P656.boundary_length, (P874.central_split _ hp).2.2.1])
        ((inner_mono _ l2).trans (hb (by omega)).le)
    · exact nil (l5 k)

end CriticalFK.P1802
