import CriticalFK.P574Child

/-! Perimeters of the polygons of a helper: they are functions of the words, and the tape of a
run is at least as long as its budget. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P587
open I01 F14 S19

/-- The number of darts of a filling, `3F+p`. -/
def weight (F : S08.Filling) : ℕ := 3*S03.diskVolume F.2 + F.1
def codeWeight (c : DiskCode) : ℕ := 3*c.volume + c.perimeter

lemma weight_detached (d : DiskCode) (hd : d.WellFormed) :
    codeWeight d.detached ≤ codeWeight d := by
  cases d with
  | point => exact le_rfl
  | bridge a b =>
    simp only [DiskCode.detached, codeWeight, DiskCode.volume, DiskCode.perimeter]
    split_ifs <;> omega
  | ring p s rs a b =>
    have h1 := hd.2.2.1
    simp only [DiskCode.detached, codeWeight, DiskCode.volume, DiskCode.perimeter]
    omega

lemma weight_retained (d : DiskCode) (hd : d.WellFormed) :
    codeWeight d.retained ≤ codeWeight d := by
  cases d with
  | point => exact le_rfl
  | bridge a b =>
    simp only [DiskCode.retained, codeWeight, DiskCode.volume, DiskCode.perimeter]
    split_ifs <;> omega
  | ring p s rs a b =>
    have h1 := hd.2.2.2.1
    simp only [DiskCode.retained, codeWeight, DiskCode.volume, DiskCode.perimeter]
    omega

lemma run_weight (p t : ℕ) (d : DiskCode) (hd : d.WellFormed) :
    ∀ e ∈ (runSegment p t d).fillings, codeWeight e ≤ codeWeight d := by
  induction t generalizing d with
  | zero => simp [runSegment]
  | succ t ih =>
    simp only [runSegment]
    split_ifs with h
    · intro e he
      simp only [SegmentOutput.prepend, List.mem_cons] at he
      rcases he with rfl | he
      · exact weight_detached d hd
      · exact (ih d.retained (retained_wf d hd) e he).trans (weight_retained d hd)
    · simp

lemma decoded_facts (e : DiskCode) (he : e.WellFormed) :
    ((decodedDisk e).getD pointFilling).1 = e.perimeter ∧
      weight ((decodedDisk e).getD pointFilling) = codeWeight e := by
  have h := P503.represents_exists e he
  have h1 : (decodedDisk e).getD pointFilling = h.choose := by
    simp only [decodedDisk, h, dite_true, Option.getD_some]
  rw [h1]
  have h2 := P503.represents_perimeter h.choose_spec
  have h3 := (P503.represents_stats e h.choose_spec).1
  exact ⟨h2.symm, by unfold weight codeWeight; omega⟩

lemma code_facts {p : ℕ} (D : S03.Disk p) (coins : ℕ → Bool) :
    (diskCode D coins).WellFormed ∧ (diskCode D coins).perimeter = p ∧
      codeWeight (diskCode D coins) = weight ⟨p,D⟩ := by
  have h := P503.DiskEncoding_of.1 p D coins
  have h2 := P503.represents_perimeter h.2.1
  have h3 := (P503.represents_stats _ h.2.1).1
  exact ⟨h.1, h2, by unfold weight codeWeight; dsimp only at h2 h3 ⊢; omega⟩

/-- Perimeter of child `u` of a segment with a given word. -/
def childPerimeter (p : ℕ) (w : Word) (u : ℕ) : ℕ :=
  (children p w)[u]?.getD ((children p w)[w.length]?.getD 0)

lemma trace_child {c : DiskCode} (hc : c.WellFormed) (u : ℕ) :
    ((balancedTrace c).fillingAt u).1 =
      childPerimeter c.perimeter ((balancedTrace c).steps.map Prod.fst) u := by
  rw [P574.trace_word]
  have hl := (P574.run_lengths c.perimeter (segmentBudget c.perimeter) c).1
  obtain ⟨F,hF⟩ : ∃ F, F = (balancedSegment c).fillings.map
    fun d => (decodedDisk d).getD pointFilling := ⟨_,rfl⟩
  have hT : balancedTrace c = ⟨c.perimeter, (balancedSegment c).word.zip F,
      F[(balancedSegment c).word.length]?.getD pointFilling⟩ := by rw [hF]; rfl
  have hper : F.map Sigma.fst = children c.perimeter (balancedSegment c).word := by
    rw [hF, List.map_map]
    refine Eq.trans ?_ (run_segment_children c.perimeter (segmentBudget c.perimeter) c hc)
    exact List.map_congr_left fun e he =>
      (decoded_facts e (run_segment_fillings _ _ c hc e he)).1
  have hlen : F.length = (balancedSegment c).word.length + 1 := by
    rw [hF, List.length_map]; exact hl
  have hget : ∀ i : ℕ, (children c.perimeter (balancedSegment c).word)[i]? =
      F[i]?.map Sigma.fst := fun i => by rw [← hper, List.getElem?_map]
  have hlast : F[(balancedSegment c).word.length]? = some (F[(balancedSegment c).word.length]) :=
    List.getElem?_eq_getElem (by omega)
  unfold childPerimeter
  rw [hget, hget, hlast, hT]
  unfold SegmentTrace.fillingAt
  dsimp only
  by_cases hu : u < (balancedSegment c).word.length
  · have h2 : F[u]? = some (F[u]) := List.getElem?_eq_getElem (by omega)
    have h1 : ((balancedSegment c).word.zip F)[u]? = some ((balancedSegment c).word[u], F[u]) := by
      rw [List.getElem?_zip_eq_some]
      exact ⟨List.getElem?_eq_getElem hu, h2⟩
    simp only [h1, h2, Option.map_some, Option.getD_some]
  · have h1 : ((balancedSegment c).word.zip F)[u]? = none :=
      List.getElem?_eq_none (by rw [List.length_zip]; omega)
    rcases (not_lt.1 hu).eq_or_lt with h | h
    · subst h
      simp only [h1, hlast, Option.map_none, Option.map_some, Option.getD_some, Option.getD_none]
    · have h2 : F[u]? = none := List.getElem?_eq_none (by omega)
      simp only [h1, h2, hlast, Option.map_none, Option.map_some, Option.getD_some, Option.getD_none]

lemma trace_weight {c : DiskCode} (hc : c.WellFormed) (u : ℕ) :
    weight ((balancedTrace c).fillingAt u) ≤ codeWeight c := by
  have hF : ∀ x ∈ (balancedSegment c).fillings.map (fun d => (decodedDisk d).getD pointFilling),
      weight x ≤ codeWeight c := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
    rw [(decoded_facts e (run_segment_fillings _ _ c hc e he)).2]
    exact run_weight _ _ _ hc e he
  have h0 : weight pointFilling ≤ codeWeight c := by simp [weight, pointFilling, S03.diskVolume, S03.pointDisk]
  unfold SegmentTrace.fillingAt
  cases h : (balancedTrace c).steps[u]? with
  | some x =>
    simp only [Option.map_some, Option.getD_some]
    have hx := List.mem_of_getElem? h
    simp only [balancedTrace] at hx
    exact hF _ (List.of_mem_zip (a := x.1) (b := x.2) hx).2
  | none =>
    simp only [Option.map_none, Option.getD_none, balancedTrace]
    cases h' : ((balancedSegment c).fillings.map
        (fun d => (decodedDisk d).getD pointFilling))[(balancedSegment c).word.length]? with
    | some x => exact hF _ (List.mem_of_getElem? h')
    | none => exact h0

/-- One segment in a polygon exists as soon as the polygon is not a point; its children have
perimeters which are read from the word. -/
lemma segment_facts {F : S08.Filling} {i : ℕ} {coins : List Bool} {T : SegmentTrace}
    (h : segmentFrom F i coins = some T) : T.perimeter = F.1 ∧
      (∀ u, (T.fillingAt u).1 = childPerimeter F.1 (T.steps.map Prod.fst) u) ∧
      ∀ u, weight (T.fillingAt u) ≤ weight F := by
  unfold segmentFrom at h
  split_ifs at h with h0
  obtain ⟨E,hE,rfl⟩ := Option.map_eq_some_iff.mp h
  have hv : S03.diskVolume E = S03.diskVolume F.2 := by
    unfold reroot at hE
    split_ifs at hE with hr
    obtain rfl := Option.some.inj hE
    exact (P503.reroot_stats hr.choose_spec).1.symm
  obtain ⟨h1,h2,h3⟩ := code_facts E (fun k => coins[k]?.getD false)
  refine ⟨h2, fun u => ?_, fun u => (trace_weight h1 u).trans ?_⟩
  · rw [trace_child h1, h2]
  · rw [h3]; unfold weight; dsimp only; rw [hv]

lemma segment_isSome (F : S08.Filling) (i : ℕ) (coins : List Bool) :
    (segmentFrom F i coins).isSome = true ↔ F.1 ≠ 0 := by
  unfold segmentFrom
  split_ifs with h
  · simp [h]
  · have hr := P503.isReroot_exists F.2 i
    simp [reroot, hr, h]

/-! ### The tapes are long enough -/

lemma before_weight (J : S08.Filling) (seed : ℕ → Option ℕ) (coins : ℕ → List Bool) (k : ℕ) :
    ∀ q F, (polygonsBefore J seed coins k).polygon q = some F → weight F ≤ weight J := by
  induction k with
  | zero =>
    intro q F hF
    simp only [polygonsBefore, initialPolygons] at hF
    split_ifs at hF
    obtain rfl := Option.some.inj hF
    exact le_rfl
  | succ k ih =>
    simp only [polygonsBefore]
    cases h : (polygonsBefore J seed coins k).run (seed k) (coins k) with
    | none => exact ih
    | some r =>
      intro q F hF
      have hr := P574.run_some h
      simp only [PolygonState.after] at hF
      split_ifs at hF with h1 h2
      · obtain rfl := Option.some.inj hF
        exact ((segment_facts hr.2).2.2 _).trans (ih _ _ hr.1)
      · exact ih _ _ hF

lemma dart_card {p : ℕ} (D : S03.Disk p) : Nat.card (S03.DiskDart D) = weight ⟨p,D⟩ := by
  have h := P73.disk_volume_perimeter D
  have h1 : Nat.card (S03.DiskDart D) = 2*P73.diskEdges D := by
    cases D with
    | inl u => simp [S03.DiskDart, P73.diskEdges]
    | inr T =>
      change Nat.card (Fin (T.1 : ℕ) × Bool) = 2*(T.1 : ℕ)
      simp [mul_comm]
  unfold weight; dsimp only; omega

/-- The budget of a run is not longer than its tape. -/
theorem run_tape {d : ℕ} {x : HelperSample} {t : Fin d → ℤ} {u k : ℕ} {r : HelperRun}
    (h : scheduledRun x t u k = some r) : segmentBudget r.filling.1 ≤ tapeLength x.main := by
  have h1 := P574.run_some h
  have h2 := before_weight _ _ _ k _ _ h1.1
  obtain ⟨h3,-,h5⟩ := code_facts x.main.disk.1 x.main.disk.2
  have h4 : weight (x.trace.fillingAt u) ≤ weight ⟨x.main.1,x.main.disk.1⟩ :=
    h5 ▸ trace_weight h3 u
  have h6 : r.filling.1 ≤ weight r.filling := by unfold weight; omega
  refine Finset.le_sup (f := segmentBudget) (Finset.mem_range.2 ?_)
  rw [dart_card]
  omega

end CriticalFK.P587
