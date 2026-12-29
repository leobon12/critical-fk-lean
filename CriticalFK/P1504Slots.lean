import CriticalFK.P1504Facts

/-! The label in the trace: distances to both ends, the aperture, the slots of the lost disk. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P1504
open CriticalFK.I01 CriticalFK.P578 CriticalFK.P1502

theorem aperture_eq {T : SegmentTrace} {H : ℤ} {u s : ℕ} (h0 : u ≤ s)
    (h1 : s + 1 ≤ T.steps.length) (hin : ∀ v, u ≤ v → v ≤ s → T.Inside H v)
    (hout : ¬ T.Inside H (s + 1)) : T.aperture H false u = ⟨.negative, s⟩ := by
  unfold SegmentTrace.aperture
  rw [ite_eq_right (by push Not; exact ⟨hin u le_rfl h0, by omega⟩)]
  simp only [Bool.false_eq_true, ite_false]
  have hm : s + 1 ∈ (Finset.Ioc u T.steps.length).filter fun v => ¬ T.Inside H v := by
    simp only [Finset.mem_filter, Finset.mem_Ioc]; exact ⟨by omega, hout⟩
  have hS : ((Finset.Ioc u T.steps.length).filter fun v => ¬ T.Inside H v).Nonempty := ⟨_,hm⟩
  rw [dite_eq_left hS]
  have h2 := Finset.min'_le _ _ hm
  have h3 := Finset.min'_mem _ hS
  simp only [Finset.mem_filter, Finset.mem_Ioc] at h3
  have h4 : s < Finset.min' _ hS := by
    by_contra h
    exact h3.2 (hin _ h3.1.1.le (by omega))
  congr 1
  omega

section Trace
variable {e : PassageCase} {d : ℕ} {r P : ℝ} {R : PassageRecord} {T : SegmentTrace}
  {t s j : ℕ} {J : S08.Filling} {z₀ : ℤ}

/-- Both ends stay far above and below the label until the bridge. -/
theorem Facts.clear (F : Facts e r P R T t s j J z₀) (he : e.Valid d) (hP : 1 ≤ P)
    (ht : t ≤ s) {u : ℕ} (h1 : t + outerCut e r true ≤ u) (h2 : u ≤ s) :
    (e.regime.exterior : ℝ) * P + 3 / 2 * ((e.regime.inset : ℝ) * P) <
      T.height u - T.label t e.half.coordinate ∧
    (e.regime.exterior : ℝ) * P + 3 / 2 * ((e.regime.inset : ℝ) * P) <
      T.label t e.half.coordinate - T.floor u := by
  obtain ⟨s1,s2,s3,s4,s5,s6,s7,s8⟩ := scales he hP
  have a := F.high u h1 h2
  have b0 := abs_le.1 (F.small u h2 0)
  have b1 := abs_le.1 (F.small u h2 1)
  have c0 := abs_le.1 (F.small t ht 0)
  have c1 := abs_le.1 (F.small t ht 1)
  have hp := F.perimeter
  rcases (by omega : e.half.coordinate = 0 ∨ e.half.coordinate = 1) with h | h <;> rw [h] at a ⊢ <;>
    simp only [SegmentTrace.label, SegmentTrace.height, SegmentTrace.floor, ite_true,
      one_ne_zero, ite_false] <;> push_cast <;>
    constructor <;> linarith [b0.1, b0.2, b1.1, b1.2, c0.1, c0.2, c1.1, c1.2]

/-- After the bridge the label is far outside. -/
theorem Facts.outside (F : Facts e r P R T t s j J z₀) (he : e.Valid d) (hP : 1 ≤ P)
    (ht : t ≤ s) :
    ¬ T.Inside (T.label t e.half.coordinate) (s + 1) ∧
    (e.regime.exterior : ℝ) * P + 3 / 2 * ((e.regime.inset : ℝ) * P) <
      |(T.label t e.half.coordinate - T.height (s + 1) : ℝ)| ∧
    (e.regime.exterior : ℝ) * P + 3 / 2 * ((e.regime.inset : ℝ) * P) <
      |(T.label t e.half.coordinate - T.floor (s + 1) : ℝ)| := by
  obtain ⟨s1,s2,s3,s4,s5,s6,s7,s8⟩ := scales he hP
  have b0 := abs_le.1 (F.small s le_rfl 0)
  have b1 := abs_le.1 (F.small s le_rfl 1)
  have c0 := abs_le.1 (F.small t ht 0)
  have c1 := abs_le.1 (F.small t ht 1)
  have hp := F.perimeter
  have hl := F.loss
  have q := F.slotted
  have l : (T.path (s : ℤ) e.half.coordinate : ℝ) - T.path (t : ℤ) e.half.coordinate =
    protectedCut e r R + z₀ := by exact_mod_cast F.last
  have a0 := F.after 0
  have a1 := F.after 1
  rcases (by omega : e.half.coordinate = 0 ∨ e.half.coordinate = 1) with h | h
  · rw [h] at a0 a1 l
    rw [ite_eq_left rfl] at a0
    rw [ite_eq_right (by decide), add_zero] at a1
    have a0' : (T.path ((s + 1 : ℕ) : ℤ) 0 : ℝ) = T.path (s : ℤ) 0 + -((j : ℝ) + 2) := by
      exact_mod_cast a0
    have a1' : (T.path ((s + 1 : ℕ) : ℤ) 1 : ℝ) = T.path (s : ℤ) 1 := by exact_mod_cast a1
    rw [h]
    simp only [SegmentTrace.Inside, SegmentTrace.label, SegmentTrace.height, SegmentTrace.floor,
      ite_true]
    push_cast at a0' a1' ⊢
    refine ⟨fun hc => ?_, lt_abs.2 (Or.inl ?_), lt_abs.2 (Or.inl ?_)⟩
    · have hc2 : (T.path (t : ℤ) 0 : ℝ) < T.path ((s : ℤ) + 1) 0 := by exact_mod_cast hc.2
      linarith
    · linarith
    · linarith [b1.1, b1.2, c0.1, c0.2]
  · rw [h] at a0 a1 l
    rw [ite_eq_left rfl] at a1
    rw [ite_eq_right (by decide), add_zero] at a0
    have a1' : (T.path ((s + 1 : ℕ) : ℤ) 1 : ℝ) = T.path (s : ℤ) 1 + -((j : ℝ) + 2) := by
      exact_mod_cast a1
    have a0' : (T.path ((s + 1 : ℕ) : ℤ) 0 : ℝ) = T.path (s : ℤ) 0 := by exact_mod_cast a0
    rw [h]
    simp only [SegmentTrace.Inside, SegmentTrace.label, SegmentTrace.height, SegmentTrace.floor,
      one_ne_zero, ite_false]
    push_cast at a0' a1' ⊢
    refine ⟨fun hc => ?_, lt_abs.2 (Or.inr ?_), lt_abs.2 (Or.inr ?_)⟩
    · have hc2 : (T.path (t : ℤ) 1 : ℝ) < T.path ((s : ℤ) + 1) 1 := by
        have := hc.1
        exact_mod_cast (by omega : T.path (t : ℤ) 1 < T.path ((s : ℤ) + 1) 1)
      linarith
    · linarith [b0.1, b0.2, c1.1, c1.2]
    · linarith

theorem Facts.aperture (F : Facts e r P R T t s j J z₀) (he : e.Valid d) (hP : 1 ≤ P) :
    T.aperture (T.label t e.half.coordinate) false (t + outerCut e r true) = ⟨.negative, s⟩ := by
  obtain ⟨s1,s2,s3,s4,s5,s6,s7,s8⟩ := scales he hP
  have ho := F.order
  refine aperture_eq F.order F.length (fun v h1 h2 => ?_) (F.outside he hP (by omega)).1
  obtain ⟨a,b⟩ := F.clear he hP (by omega) h1 h2
  constructor
  · have : (T.floor v : ℝ) < T.label t e.half.coordinate := by linarith
    exact_mod_cast this
  · have : (T.label t e.half.coordinate : ℝ) < T.height v := by linarith
    exact_mod_cast this

/-- Slot of a vertex near the label in the lost disk. -/
theorem Facts.slot (F : Facts e r P R T t s j J z₀) (δ : ℤ) (h0 : 0 ≤ lossSlot e r R z₀ j - δ)
    (h1 : lossSlot e r R z₀ j - δ < j) :
    T.apertureSlot s (T.label t e.half.coordinate + δ) =
      some (lossSlot e r R z₀ j - δ).toNat := by
  have hs := F.step
  have l := F.last
  unfold SegmentTrace.apertureSlot
  rw [hs]
  rcases (by omega : e.half.coordinate = 0 ∨ e.half.coordinate = 1) with h | h
  · simp only [lossSlot, h, ite_true] at h0 h1 l ⊢
    simp only [Option.map_some, sideOf, ite_true, SegmentTrace.label, SegmentTrace.height]
    rw [ite_eq_left (by constructor <;> omega)]
    congr 2; omega
  · simp only [lossSlot, h, one_ne_zero, ite_false] at h0 h1 l ⊢
    simp only [Option.map_some, sideOf, one_ne_zero, ite_false, SegmentTrace.label,
      SegmentTrace.floor]
    rw [ite_eq_left (by constructor <;> omega)]
    congr 2; omega

/-- The slot of the label is far from both ends of the lost interval. -/
theorem Facts.slot_bounds (F : Facts e r P R T t s j J z₀) (he : e.Valid d) (hP : 1 ≤ P) :
    (e.regime.exterior : ℝ) * P < lossSlot e r R z₀ j ∧
    (lossSlot e r R z₀ j : ℝ) + (e.regime.exterior : ℝ) * P < j := by
  obtain ⟨s1,s2,s3,s4,s5,s6,s7,s8⟩ := scales he hP
  have q := F.slotted
  have hl := F.loss
  have l : (T.path (s : ℤ) e.half.coordinate : ℝ) - T.path (t : ℤ) e.half.coordinate =
    protectedCut e r R + z₀ := by exact_mod_cast F.last
  have a := F.high s F.order le_rfl
  unfold lossSlot
  split_ifs <;> push_cast <;> constructor <;> linarith

theorem Facts.filling (F : Facts e r P R T t s j J z₀) : T.fillingAt s = J := by
  simp [SegmentTrace.fillingAt, F.step]

end Trace

/-- The path of a run is the path of its trace as long as the trace lasts. -/
theorem run_path (q : HelperRun) (tail : List S08.RawMove) {k : ℕ} (hk : k ≤ q.trace.steps.length)
    (a : Fin 2) : q.path tail (k : ℤ) a = q.trace.path (k : ℤ) a := by
  have h : q.trace.path (k : ℤ) a = wsum (q.trace.steps.take k) a := by
    unfold SegmentTrace.path wsum; rw [Int.toNat_natCast]
  rw [h]
  unfold HelperRun.path
  rw [Int.toNat_natCast]
  clear h
  induction k with
  | zero => simp [wsum_nil]
  | succ k ih =>
    have hk' : k < q.trace.steps.length := hk
    rw [Finset.sum_range_succ, ih hk'.le, List.take_succ_eq_append_getElem hk', wsum_append]
    simp [HelperRun.increment, List.getElem?_eq_getElem hk', wsum]

/-- In a whole disk every slot stays next to its neighbours. -/
theorem margin_initial (J : S08.Filling) {y : ℕ} (hy : y < J.1) (ccw : Bool) :
    (initialPolygons J).margin J y ccw = J.1 := by
  have hJ : 0 < J.1 := by omega
  unfold PolygonState.margin initialPolygons
  simp only [hy, ite_true, min_self]
  refine (Nat.findGreatest_eq_iff).2 ⟨le_rfl, fun _ m _ => ?_, fun _ h1 h2 => by omega⟩
  cases ccw <;> simp [Nat.mod_lt _ hJ]

end CriticalFK.P1504
