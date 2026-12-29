import CriticalFK.P573Local
import CriticalFK.P504Decode

/-! P1448: what one prescription in an isolated child reads. The history fixes the name, the
perimeter and the first slot of the run and its position in the list of unopened fillings;
neither the history nor these fillings read the current tape. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1448
open I01 F14 S19 P587 P573

/-! ### The names of the polygons -/

lemma mem_keys (J : S08.Filling) (seed : ℕ → Option ℕ) (c : ℕ → List Bool) (k : ℕ) :
    ∀ q F, (polygonsBefore J seed c k).polygon q = some F →
      q ∈ (polygonsBefore J seed c k).keys := by
  induction k with
  | zero =>
    intro q F h
    simp only [polygonsBefore, initialPolygons] at h ⊢
    split_ifs at h with hq
    simp [hq]
  | succ k ih =>
    simp only [polygonsBefore]
    cases hr : (polygonsBefore J seed c k).run (seed k) (c k) with
    | none => exact ih
    | some r =>
      intro q F h
      simp only [PolygonState.after] at h ⊢
      split_ifs at h with h1 h2
      · obtain ⟨v,hv,rfl⟩ := h2
        exact List.mem_append_right _
          (List.mem_map.2 ⟨v, List.mem_range.2 (by omega), rfl⟩)
      · exact List.mem_append_left _ ((List.mem_erase_of_ne h1).2 (ih q F h))

lemma same_keys {J J' : S08.Filling} (seed : ℕ → Option ℕ) (c c' : ℕ → List Bool)
    (hJ : J.1 = J'.1) (k : ℕ)
    (hw : ∀ i < k, words J seed c i = words J' seed c' i) :
    (polygonsBefore J seed c k).keys = (polygonsBefore J' seed c' k).keys := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h0 := ih fun i hi => hw i (by omega)
    have h := same_before seed c c' hJ k fun i hi => hw i (by omega)
    have h1 := same_run h (seed k) (c k) (c' k)
    have h2 := hw k (by omega)
    unfold words helperRun at h2
    simp only [polygonsBefore]
    cases hr : (polygonsBefore J seed c k).run (seed k) (c k) with
    | none =>
      cases hr' : (polygonsBefore J' seed c' k).run (seed k) (c' k) with
      | none => exact h0
      | some r' => simp [hr, hr'] at h1
    | some r =>
      cases hr' : (polygonsBefore J' seed c' k).run (seed k) (c' k) with
      | none => simp [hr, hr'] at h1
      | some r' =>
        rw [hr, hr'] at h1 h2
        have e1 : r.key = r'.key := congrArg Prod.fst (Option.some.inj h1)
        have e2 : r.trace.steps.length = r'.trace.steps.length := by
          simpa [P587.runWord] using congrArg List.length (Option.some.inj h2)
        simp only [PolygonState.after, h0, e1, e2]

lemma position {K : List (List ℕ)} {q : List ℕ} (hq : q ∈ K)
    (f : List ℕ → Option S08.Filling) (hf : (f q).isSome) :
    ∃ m : ℕ, ∀ g : List ℕ → Option S08.Filling,
      (∀ a, (f a).map Sigma.fst = (g a).map Sigma.fst) → (K.filterMap g)[m]? = g q := by
  obtain ⟨A,B,rfl⟩ := List.append_of_mem hq
  refine ⟨(A.filterMap f).length, fun g hg => ?_⟩
  have hl : (A.filterMap g).length = (A.filterMap f).length := by
    have h1 : (A.filterMap g).map Sigma.fst = (A.filterMap f).map Sigma.fst := by
      rw [List.map_filterMap, List.map_filterMap]
      exact List.filterMap_congr fun a _ => (hg a).symm
    simpa using congrArg List.length h1
  have hs : (g q).isSome := by
    have := congrArg Option.isSome (hg q)
    simpa [hf] using this.symm
  obtain ⟨G,hG⟩ := Option.isSome_iff_exists.1 hs
  rw [List.filterMap_append, List.filterMap_cons_some hG, ← hl]
  simp [hG]

lemma entries_state (l : List S08.Filling) : P504.entries (fillingState l) = l := by
  have key : ∀ (qs : List ℕ) (hq : qs = l.map Sigma.fst)
      (hl : ∀ i : Fin qs.length, i.val < l.length)
      (he : ∀ i : Fin qs.length, S03.Disk (l[i.val]'(hl i)).1 = S03.Disk qs[i]),
      P504.entries ⟨qs, fun i => cast (he i) (l[i.val]'(hl i)).2⟩ = l := by
    intro qs hq hl he
    refine List.ext_getElem (by simp [P504.entries, hq]) fun i h1 h2 => ?_
    have h3 : i < qs.length := by simpa [P504.entries] using h1
    have h4 : (l[i]'h2).1 = qs[i] := by simp [hq]
    simp only [P504.entries, List.getElem_ofFn]
    refine Sigma.ext h4.symm ?_
    exact cast_heq _ _
  exact key _ rfl _ _

/-! ### The augmented word of a polygon -/

def augment (F : S08.Filling) (i : ℕ) (c : List Bool) (t : List S08.RawMove) :
    List S08.RawMove :=
  match segmentFrom F i c with
  | none => []
  | some T => (List.range (segmentBudget F.1)).map (HelperRun.increment ⟨[],F,i,T⟩ t)

lemma augment_congr (F : S08.Filling) (i : ℕ) {c c' : List Bool} {t t' : List S08.RawMove}
    (hc : ∀ j < P574.loops F, (c)[j]?.getD false = (c')[j]?.getD false)
    (ht : ∀ j < segmentBudget F.1, (t)[j]?.getD (.left,0) = (t')[j]?.getD (.left,0)) :
    augment F i c t = augment F i c' t' := by
  unfold augment
  rw [P574.segmentFrom_congr F i hc]
  cases segmentFrom F i c' with
  | none => rfl
  | some T =>
    refine List.map_congr_left fun j hj => ?_
    unfold HelperRun.increment
    dsimp only
    cases T.steps[j]? with
    | some x => rfl
    | none => exact ht _ (lt_of_le_of_lt (Nat.sub_le _ _) (List.mem_range.1 hj))

lemma local_augment {x : LocalSample} {seed : ℕ → Option ℕ} {k : ℕ} {r : HelperRun}
    (h : localRun x seed k = some r) : localAugmented x seed k =
      augment r.filling r.slot (localTape x k).coins (localTape x k).tail := by
  have hT := (P574.run_some h).2
  unfold localAugmented augment
  rw [h, hT]
  rfl

/-! ### The history -/

lemma history_words {x x' : LocalSample} {seed : ℕ → Option ℕ} {k : ℕ} (hJ : x.1.1 = x'.1.1)
    (h : localHistory x seed k = localHistory x' seed k) :
    ∀ i < k, words x.1 seed (fun i => (localTape x i).coins) i =
      words x'.1 seed (fun i => (localTape x' i).coins) i :=
  same_words seed _ _ hJ k (congrArg S20.HelperHistory.earlierWords h)

/-- One position in the list and one slot serve all samples with the same history. -/
theorem selected {x₀ : LocalSample} {seed : ℕ → Option ℕ} {k : ℕ}
    (ha : (localHistory x₀ seed k).available = true) :
    ∃ m i : ℕ, ∀ x : LocalSample, x.1.1 = x₀.1.1 → localHistory x seed k = localHistory x₀ seed k →
      ∃ r, localRun x seed k = some r ∧ r.slot = i ∧
        r.filling.1 = (localHistory x₀ seed k).startingPerimeter ∧
        (P504.entries (localUnused x seed k))[m]? = some r.filling := by
  obtain ⟨r₀,h₀⟩ := Option.isSome_iff_exists.1 ha
  have hp := (P574.run_some h₀).1
  obtain ⟨m,hm⟩ := position (mem_keys _ _ _ k _ _ hp) (localPolygons x₀ seed k).polygon
    (by rw [show (localPolygons x₀ seed k).polygon r₀.key = _ from hp]; rfl)
  refine ⟨m, r₀.slot, fun x hJ hx => ?_⟩
  have hw := history_words hJ hx
  have hs := same_before seed _ _ hJ k hw
  have hk := same_keys seed _ _ hJ k hw
  have h1 := same_run hs (seed k) (localTape x k).coins (localTape x₀ k).coins
  change (localRun x seed k).map runKey = (localRun x₀ seed k).map runKey at h1
  rw [h₀] at h1
  obtain ⟨r,hr,h2⟩ := Option.map_eq_some_iff.1 h1
  refine ⟨r, hr, congrArg (fun x => x.2.2) h2, ?_, ?_⟩
  · refine (congrArg (fun x => x.2.1) h2 : r.filling.1 = r₀.filling.1).trans ?_
    simp [localHistory, h₀]
  · have h3 := hm (localPolygons x seed k).polygon fun a => (hs.size a).symm
    have h4 : r.key = r₀.key := congrArg Prod.fst h2
    rw [localUnused, entries_state]
    have h5 : (localPolygons x seed k).keys = (polygonsBefore x₀.1 seed
      (fun i => (localTape x₀ i).coins) k).keys := hk
    rw [h5, h3, ← h4]
    exact (P574.run_some hr).1

lemma before_tapes (J : S08.Filling) (seed : ℕ → Option ℕ) {c c' : ℕ → List Bool} (k : ℕ)
    (h : ∀ i < k, c i = c' i) : polygonsBefore J seed c k = polygonsBefore J seed c' k :=
  P574.before_congr J seed k fun i hi j _ => by rw [h i hi]

/-- History and unopened fillings read only the earlier tapes. -/
theorem prior_tapes {x x' : LocalSample} (seed : ℕ → Option ℕ) (k : ℕ) (hJ : x.1 = x'.1)
    (h : ∀ i < k, localTape x i = localTape x' i) :
    localHistory x seed k = localHistory x' seed k ∧
      localUnused x seed k = localUnused x' seed k := by
  have hP : ∀ i ≤ k, localPolygons x seed i = localPolygons x' seed i := fun i hi => by
    unfold localPolygons
    rw [hJ]
    exact before_tapes _ _ i fun j hj => by rw [h j (by omega)]
  have hU : localUnused x seed k = localUnused x' seed k := by
    unfold localUnused; rw [hP k le_rfl]
  refine ⟨?_, hU⟩
  have hR : ∀ i < k, localRun x seed i = localRun x' seed i := fun i hi => by
    change (localPolygons x seed i).run _ _ = (localPolygons x' seed i).run _ _
    dsimp only
    rw [hP i hi.le, h i hi]
  have hK : (localRun x seed k).map runKey = (localRun x' seed k).map runKey := by
    change ((localPolygons x seed k).run _ _).map runKey =
      ((localPolygons x' seed k).run _ _).map runKey
    rw [hP k le_rfl, run_key, run_key]
  have h1 : (localRun x seed k).isSome = (localRun x' seed k).isSome := by
    simpa using congrArg Option.isSome hK
  have h2 : (localRun x seed k).map (fun r => r.filling.1) =
      (localRun x' seed k).map (fun r => r.filling.1) := by
    have := congrArg (Option.map fun x : List ℕ × ℕ × ℕ => x.2.1) hK
    rw [Option.map_map, Option.map_map] at this
    exact this
  have h3 : (List.range k).filterMap (fun i =>
        (localRun x seed i).map fun r => r.trace.steps.map Prod.fst) =
      (List.range k).filterMap (fun i =>
        (localRun x' seed i).map fun r => r.trace.steps.map Prod.fst) :=
    List.filterMap_congr fun i hi => by rw [hR i (List.mem_range.1 hi)]
  unfold localHistory
  rw [h1, h2, h3, hU]

/-- The current polygon is not larger than the child. -/
lemma run_bounds {x : LocalSample} {seed : ℕ → Option ℕ} {k : ℕ} {r : HelperRun}
    (h : localRun x seed k = some r) :
    r.filling.1 ≠ 0 ∧ P574.loops r.filling ≤ S03.diskLoops x.1.2 ∧
      segmentBudget r.filling.1 ≤ localLength x.1 := by
  have h1 := P574.run_some h
  have h2 := before_weight _ _ _ k _ _ h1.1
  refine ⟨(segment_isSome _ _ _).1 (by rw [h1.2]; rfl),
    P574.before_bounded _ _ _ k _ _ h1.1, ?_⟩
  refine Finset.le_sup (f := segmentBudget) (Finset.mem_range.2 ?_)
  have h6 : r.filling.1 ≤ weight r.filling := by unfold weight; omega
  omega

end CriticalFK.P1448
