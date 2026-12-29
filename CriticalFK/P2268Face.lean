import CriticalFK.P2264Own
import CriticalFK.P2181Slots

/-! P2268, part 7: a whole ring (`.face`) as source: its two lists are full (`face_full`), and a label stands once in them (`face_one`). `P2181.slice_full`, `slice_one` treat slices between marks; a chart with a separable code can also contain whole rings. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2268
open I01 S08 S03 P799 P965 P1645 P872 P865 P1514 P1647 P1648 P1680 P2264 P2181

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {h : ℕ} (Z : Sure p ω h m) {i : ℕ} {a : S12.Address} {κ : ℚ} (hi : (mosaicRequests h)[i]? = some (.face a κ))
include Z hi

omit [MeasurableSpace Ω] Z hi in
theorem face_cuts (N : ℕ) : ⌊(N : ℝ) * (cuts m (.face a κ)).1⌋₊ = 0 ∧ ⌊(N : ℝ) * (cuts m (.face a κ)).2⌋₊ = N := by
  simp [cuts]

theorem face_full {k : ℕ} (hk : k < 2) : Full p.scale fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, k) := by
  have E := Z.gen.env
  have hr : isRing (.face a κ) = true := rfl
  have hP := Z.gen.scale
  have hv := E.set.legal.at hi
  obtain ⟨s, N, h1, h2⟩ := own_ev Z hi hr
  obtain ⟨⟨c, hc, hlim⟩, -⟩ := own_pos Z hi hr h1 (h2.mono fun j ⟨_, _, _, _, h3, h4, _⟩ => ⟨h3, h4⟩)
  have hlim : Tendsto (fun j => (N j : ℝ) / p.scale j) atTop (𝓝 c) := hlim.congr fun j => by simp
  interval_cases k
  · refine (full_of hP hc hlim ?_).1
    filter_upwards [hv, ring_state E hi hr, h1] with j hv ⟨c, z, e, s, runs, k1, k2, k3, k4, k5, k6, k7, k8⟩ ⟨z', e', runs', q1, q2, q3⟩
    cases k3.1.symm.trans q1.1; cases k3.2.symm.trans q1.2; cases k7.symm.trans q2
    have hw : e.after.Valid := valid_state k1 k2 k5
    obtain ⟨f1, f2, -, -, f5, f6⟩ := outer_one hi hr hv k1 k2 k3 k7 (by omega) hw k4
    obtain ⟨z', e', s', runs', g1, -, g3, -, -, ⟨ρ, -, g4⟩, -⟩ := face_read hi hr hv
    obtain ⟨c1, c2⟩ := face_cuts (m := m) (a := a) (κ := κ) runs.length
    simp only [c1, c2] at f5
    refine ⟨by rw [g4]; exact zip_sorted _ _, fun d d1 d2 => ?_, fun v d hv => ?_⟩
    · obtain ⟨q, v, u, -, q2, -, q4⟩ := (f5 (d + low0 s runs.length 0 runs.length - 1) d).2 ⟨by omega, by omega, by ring⟩
      obtain rfl : u = d := by exact_mod_cast q2
      exact ⟨v, q4⟩
    · obtain ⟨q, hq⟩ := List.getElem?_of_mem (f6 v (List.mem_map.2 ⟨_, hv, rfl⟩)).1
      have := (f5 q d).1 ⟨q, v, d, rfl, rfl, hq, hv⟩
      omega
  · obtain ⟨A, v, hv', hf⟩ := node_of (typ_of E.set) (jump_named E hi rfl)
    have key : ∀ᶠ j in atTop, ∃ z e runs, jumpAt (p.finite j ω) (p.scale j) h m a i z e ∧ e.step = .face s runs ∧ N j = runs.length ∧ e ∈ requestTrace (p.finite j ω) A := by
      filter_upwards [h1, hf] with j ⟨z, e, runs, q1, q2, q3⟩ h5
      refine ⟨z, e, runs, q1, q2, q3, ?_⟩
      have := q1.2
      rw [P1374.trace_same h5] at this
      exact List.mem_of_getElem? this
    choose! z e runs hz using fun j (hj : ∃ z e runs, jumpAt (p.finite j ω) (p.scale j) h m a i z e ∧ e.step = .face s runs ∧ N j = runs.length ∧ e ∈ requestTrace (p.finite j ω) A) => hj
    have hs : Tendsto (fun j => (((runs j).sum : ℕ) : ℝ) / p.scale j) atTop (𝓝 c) := by
      have h2 : Tendsto (fun j => ((((runs j).sum : ℕ) : ℝ) - N j) / p.scale j) atTop (𝓝 0) := P1311.tendsto_of_close fun δ hδ => by
        filter_upwards [key, (Z.ring.slice δ hδ).2 A, hP.eventually_gt_atTop 0] with j h3 h4 hP
        obtain ⟨q1, q2, q3, q4⟩ := hz j h3
        have := h4 _ q4 s _ q2 0 _ (Nat.zero_le _) le_rfl
        rw [sub_zero, abs_div, abs_of_pos hP, div_le_iff₀ hP, q3]
        simpa using this.le
      have h3 := h2.add hlim
      rw [zero_add] at h3
      exact h3.congr fun j => by ring
    refine (full_of hP hc hs ?_).1
    filter_upwards [hv, ring_state E hi hr, key] with j hv ⟨c, z', e', s', runs', k1, k2, k3, k4, k5, k6, k7, k8⟩ h3
    obtain ⟨q1, q2, q3, q4⟩ := hz j h3
    cases k3.1.symm.trans q1.1; cases k3.2.symm.trans q1.2
    obtain ⟨z₂, e₂, s₂, runs₂, g1, -, g3, g5, g6, -, g4, -⟩ := face_read hi hr hv
    cases q1.1.symm.trans g1.1; cases q1.2.symm.trans g1.2; cases q2.symm.trans g3
    have top : innerBefore (facePanel (p.finite j ω).2.1 (z j h3) (e j h3)) (runs j).length = (runs j).sum := (P1646.face_places _ _ _ _ _ s _ q1.1 q1.2 q2).2.1
    obtain ⟨c1, c2⟩ := face_cuts (m := m) (a := a) (κ := κ) (runs j).length
    have bot : innerBefore (facePanel (p.finite j ω).2.1 (z j h3) (e j h3)) 0 = 0 := by simp [innerBefore]
    rw [c1, c2, top, bot] at g4
    have := zip_part g4
    simpa using this

theorem face_one {k : ℕ} (hk : k < 2) : ∀ᶠ j in atTop, One (chartInterface (p.finite j ω) (p.scale j) h m (i, true, k)) := by
  have E := Z.gen.env
  have hr : isRing (.face a κ) = true := rfl
  filter_upwards [E.set.legal.at hi, ring_state E hi hr] with j hv ⟨c, z, e, s, runs, k1, k2, k3, k4, k5, k6, k7, k8⟩
  obtain ⟨z', e', s', runs', g1, -, g3, g5, g6, -, g4, -⟩ := face_read hi hr hv
  cases k3.1.symm.trans g1.1; cases k3.2.symm.trans g1.2; cases k7.symm.trans g3
  interval_cases k
  · have hw : e.after.Valid := valid_state k1 k2 k5
    obtain ⟨f1, f2, -, -, f5, f6⟩ := outer_one hi hr hv k1 k2 k3 k7 (by omega) hw k4
    intro v d d' hd hd'
    obtain ⟨q, hq⟩ := List.getElem?_of_mem (f6 v (List.mem_map.2 ⟨_, hd, rfl⟩)).1
    have h1 := (f5 q d).1 ⟨q, v, d, rfl, rfl, hq, hd⟩
    have h2 := (f5 q d').1 ⟨q, v, d', rfl, rfl, hq, hd'⟩
    omega
  · have top : innerBefore (facePanel (p.finite j ω).2.1 z e) runs.length = runs.sum := (P1646.face_places _ _ _ z e s runs k3.1 k3.2 k7).2.1
    have q2 := inner_mono (facePanel (p.finite j ω).2.1 z e) g6
    rw [top] at q2
    have hin : e.child.boundary.length = runs.sum ∧ e.child.boundary.Nodup :=
      ⟨by rw [P656.boundary_length, ((step_lengths k3.1 k3.2).2 s runs k7).1], P656.boundary_nodup _ (P656.event_child_injective k4)⟩
    have hw : (if s = .left then innerBefore (facePanel (p.finite j ω).2.1 z e) ⌊(runs.length : ℝ) * (cuts m (.face a κ)).2⌋₊
        else runs.sum - innerBefore (facePanel (p.finite j ω).2.1 z e) ⌊(runs.length : ℝ) * (cuts m (.face a κ)).1⌋₊) ≤ runs.sum := by
      split_ifs
      · exact q2
      · exact Nat.sub_le _ _
    refine arc_one hin.2 g4 (fun r _ h => ?_) (back_inj hw)
    rw [hin.1]; exact Nat.mod_lt _ (by omega)

end CriticalFK.P2268
#print axioms CriticalFK.P2268.face_full
#print axioms CriticalFK.P2268.face_one
