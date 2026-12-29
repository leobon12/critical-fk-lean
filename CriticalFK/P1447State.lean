import CriticalFK.P1447Lists

/-! P1447: the list of the unopened polygons before and after one run, and what the earlier
words determine. No probability. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1447
open I01 F14 S19 P573

/-- The names of the polygons are distinct and carry the number of the run which made them. -/
structure Good (k : ℕ) (P : PolygonState) : Prop where
  nodup : P.keys.Nodup
  some : ∀ q, q ∈ P.keys ↔ (P.polygon q).isSome
  old : ∀ q ∈ P.keys, q = [] ∨ ∃ a i v, i < k ∧ q = a ++ [i,v]

theorem Good.fresh {k : ℕ} {P : PolygonState} (h : Good k P) (a : List ℕ) (v : ℕ) :
    a ++ [k,v] ∉ P.keys := by
  intro hq
  rcases h.old _ hq with h1 | ⟨b, i, u, hi, h1⟩
  · simp at h1
  · have h2 := (List.append_inj' h1 rfl).2
    simp only [List.cons.injEq, and_true] at h2
    omega

theorem Good.mono {k : ℕ} {P : PolygonState} (h : Good k P) : Good (k+1) P :=
  ⟨h.nodup, h.some, fun q hq => (h.old q hq).imp id
    fun ⟨a, i, v, hi, he⟩ => ⟨a, i, v, by omega, he⟩⟩

def newKeys (a : List ℕ) (k n : ℕ) : List (List ℕ) := (List.range (n+1)).map fun v => a ++ [k,v]

theorem mem_newKeys {a q : List ℕ} {k n : ℕ} :
    q ∈ newKeys a k n ↔ ∃ v ≤ n, q = a ++ [k,v] := by
  simp only [newKeys, List.mem_map, List.mem_range, Nat.lt_succ_iff, eq_comm]

theorem polygon_new (P : PolygonState) (k : ℕ) (r : HelperRun) {v : ℕ}
    (hv : v ≤ r.trace.steps.length) :
    (P.after k r).polygon (r.key ++ [k,v]) = some (r.trace.fillingAt v) := by
  have h1 : r.key ++ [k,v] ≠ r.key := by simp
  have h2 : ∃ u ≤ r.trace.steps.length, r.key ++ [k,v] = r.key ++ [k,u] := ⟨v, hv, rfl⟩
  have h3 : h2.choose = v := by
    have := h2.choose_spec.2
    simpa using this.symm
  simp only [PolygonState.after, h1, ite_false, h2, dite_true, h3]

theorem polygon_old {P : PolygonState} {k : ℕ} (h : Good k P) (r : HelperRun) {q : List ℕ}
    (hq : q ∈ P.keys) (hr : q ≠ r.key) : (P.after k r).polygon q = P.polygon q := by
  have h2 : ¬ ∃ u ≤ r.trace.steps.length, q = r.key ++ [k,u] := by
    rintro ⟨u, -, rfl⟩
    exact h.fresh _ _ hq
  simp only [PolygonState.after, hr, ite_false, h2, dite_false]

theorem Good.after {P : PolygonState} {k : ℕ} (h : Good k P) (r : HelperRun) :
    Good (k+1) (P.after k r) := by
  have hk : (P.after k r).keys = P.keys.erase r.key ++ newKeys r.key k r.trace.steps.length := rfl
  refine ⟨?_, fun q => ?_, fun q hq => ?_⟩
  · rw [hk, List.nodup_append]
    refine ⟨h.nodup.erase _, List.nodup_range.map fun a b hab => by simpa using hab, ?_⟩
    rintro a ha b hb rfl
    obtain ⟨v, -, rfl⟩ := mem_newKeys.1 hb
    exact h.fresh _ _ (List.mem_of_mem_erase ha)
  · rw [hk, List.mem_append, h.nodup.mem_erase_iff, mem_newKeys]
    by_cases h1 : q = r.key
    · subst h1; simp [PolygonState.after]
    · by_cases h2 : ∃ v ≤ r.trace.steps.length, q = r.key ++ [k,v]
      · simp [PolygonState.after, h1, h2]
      · simp [PolygonState.after, h1, h2, h.some]
  · rw [hk, List.mem_append] at hq
    rcases hq with hq | hq
    · exact h.mono.old q (List.mem_of_mem_erase hq)
    · obtain ⟨v, -, rfl⟩ := mem_newKeys.1 hq
      exact Or.inr ⟨_, k, v, Nat.lt_succ_self k, rfl⟩

theorem before_good (J : S08.Filling) (seed : ℕ → Option ℕ) (c : ℕ → List Bool) (k : ℕ) :
    Good k (polygonsBefore J seed c k) := by
  induction k with
  | zero =>
    refine ⟨by simp [polygonsBefore, initialPolygons], fun q => ?_, fun q hq => ?_⟩
    · simp only [polygonsBefore, initialPolygons, List.mem_singleton]
      split_ifs with h <;> simp [h]
    · exact Or.inl (by simpa [polygonsBefore, initialPolygons] using hq)
  | succ k ih =>
    simp only [polygonsBefore]
    cases (polygonsBefore J seed c k).run (seed k) (c k) with
    | none => exact ih.mono
    | some r => exact ih.after r

def fillings (P : PolygonState) : List S08.Filling := P.keys.filterMap P.polygon

/-- The opened polygon is taken out of the list and its pieces are added at the end. -/
theorem fillings_after {P : PolygonState} {k : ℕ} (h : Good k P) {seed : Option ℕ}
    {c : List Bool} {r : HelperRun} (hr : P.run seed c = some r) {K₁ K₂ : List (List ℕ)}
    (hK : P.keys = K₁ ++ r.key :: K₂) :
    fillings P = K₁.filterMap P.polygon ++ r.filling :: K₂.filterMap P.polygon ∧
    fillings (P.after k r) =
      K₁.filterMap P.polygon ++ (K₂.filterMap P.polygon ++ pieces r.trace) := by
  have hF := (P574.run_some hr).1
  have hn := h.nodup
  rw [hK, List.nodup_append] at hn
  obtain ⟨-, h2, h3⟩ := hn
  have h1 : r.key ∉ K₁ := fun hh => h3 _ hh _ List.mem_cons_self rfl
  have h2' : r.key ∉ K₂ := (List.nodup_cons.1 h2).1
  have ho : ∀ K : List (List ℕ), (∀ q ∈ K, q ∈ P.keys) → r.key ∉ K →
      K.filterMap (P.after k r).polygon = K.filterMap P.polygon := fun K hs hm =>
    List.filterMap_congr fun q hq => polygon_old h r (hs q hq) fun he => hm (he ▸ hq)
  constructor
  · rw [fillings, hK, List.filterMap_append, List.filterMap_cons, hF]
  · have hk : (P.after k r).keys =
        P.keys.erase r.key ++ newKeys r.key k r.trace.steps.length := rfl
    have he : P.keys.erase r.key = K₁ ++ K₂ := by
      rw [hK, List.erase_append_right _ h1, List.erase_cons_head]
    rw [fillings, hk, he, List.filterMap_append, List.filterMap_append,
      ho K₁ (fun q hq => by simp [hK, hq]) h1, ho K₂ (fun q hq => by simp [hK, hq]) h2',
      List.append_assoc]
    congr 2
    rw [newKeys, List.filterMap_map, pieces, ← List.filterMap_eq_map]
    refine List.filterMap_congr fun v hv => ?_
    exact polygon_new P k r (Nat.lt_succ_iff.1 (List.mem_range.1 hv))

theorem length_fillings {P : PolygonState} {k : ℕ} (h : Good k P) {K : List (List ℕ)}
    (hK : ∀ q ∈ K, q ∈ P.keys) : (K.filterMap P.polygon).length = K.length := by
  rw [List.length_filterMap_eq_countP, List.countP_eq_length]
  exact fun q hq => (h.some q).1 (hK q hq)

theorem run_mem {P : PolygonState} {k : ℕ} (h : Good k P) {seed : Option ℕ}
    {c : List Bool} {r : HelperRun} (hr : P.run seed c = some r) : r.key ∈ P.keys :=
  (h.some _).2 (by rw [(P574.run_some hr).1]; rfl)

/-! ### Two samples with the same earlier words -/

theorem same_keys {J J' : S08.Filling} (hJ : J.1 = J'.1) (seed : ℕ → Option ℕ)
    (c c' : ℕ → List Bool) (k : ℕ)
    (hw : ∀ i < k, P587.words J seed c i = P587.words J' seed c' i) :
    (polygonsBefore J seed c k).keys = (polygonsBefore J' seed c' k).keys := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h := ih fun i hi => hw i (by omega)
    have h1 := P587.same_run (P587.same_before seed c c' hJ k fun i hi => hw i (by omega))
      (seed k) (c k) (c' k)
    have h2 := hw k (by omega)
    unfold P587.words helperRun at h2
    simp only [polygonsBefore]
    cases hr : (polygonsBefore J seed c k).run (seed k) (c k) with
    | none =>
      cases hr' : (polygonsBefore J' seed c' k).run (seed k) (c' k) with
      | none => exact h
      | some r' => simp [hr, hr'] at h1
    | some r =>
      cases hr' : (polygonsBefore J' seed c' k).run (seed k) (c' k) with
      | none => simp [hr, hr'] at h1
      | some r' =>
        rw [hr, hr'] at h1 h2
        have e1 : r.key = r'.key := congrArg Prod.fst (Option.some.inj h1)
        have e2 : r.trace.steps.length = r'.trace.steps.length := by
          simpa [P587.runWord] using congrArg List.length (Option.some.inj h2)
        simp only [PolygonState.after, h, e1, e2]

theorem same_perimeters {J J' : S08.Filling} (hJ : J.1 = J'.1) (seed : ℕ → Option ℕ)
    (c c' : ℕ → List Bool) (k : ℕ)
    (hw : ∀ i < k, P587.words J seed c i = P587.words J' seed c' i) :
    (fillings (polygonsBefore J seed c k)).map Sigma.fst =
      (fillings (polygonsBefore J' seed c' k)).map Sigma.fst := by
  rw [fillings, fillings, List.map_filterMap, List.map_filterMap, same_keys hJ seed c c' k hw]
  exact List.filterMap_congr fun q _ => (P587.same_before seed c c' hJ k hw).size q

/-- The perimeters of the pieces are read from the word. -/
theorem pieces_perimeters {F : S08.Filling} {s : ℕ} {c : List Bool} {T : SegmentTrace}
    (h : segmentFrom F s c = some T) :
    (pieces T).map Sigma.fst = children F.1 (T.steps.map Prod.fst) := by
  have hl : ∀ (p : ℕ) (w : Word), (children p w).length = w.length + 1 := by
    intro p w
    induction w generalizing p with
    | nil => rfl
    | cons a w ih => simp [children, ih]
  refine List.ext_getElem (by simp [pieces, hl]) fun i h1 h2 => ?_
  have := (P587.segment_facts h).2.1 i
  simp only [pieces, List.getElem_map, List.getElem_range, this, P587.childPerimeter,
    List.getElem?_eq_getElem h2, Option.getD_some]

end CriticalFK.P1447
