import CriticalFK.P1560Words
import CriticalFK.P1662
import CriticalFK.P1663Final
import CriticalFK.P1295Defs
import CriticalFK.P910Sort
import CriticalFK.P910Trace
import CriticalFK.P943Volume

/-! P1560: a child of large perimeter and late rank forces many large steps of the caller. With the
domination of the word of a query (P1662) and the size of its split (P1663): few large children of
the root of a query in a critical disk, uniformly in the perimeter of the disk. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1560
open I01 F14
open P1295 (nodePerim)
open P967 (diskTree queryStart nodeRecord SurvivorAbove)

/-- Entries before the place i of the sorted list are at least as large. -/
theorem sorted_count {α : Type*} (key : α → ℕ) (l : List α) {i : ℕ} {a : α}
    (h : (l.mergeSort (P910.down key))[i]? = some a) {θ : ℝ} (hθ : θ ≤ key a) :
    i + 1 ≤ l.countP fun b => decide (θ ≤ key b) := by
  rw [← (List.mergeSort_perm l (P910.down key)).countP_eq]
  have hs := P910.sorted_down key l
  set A := l.mergeSort (P910.down key)
  obtain ⟨hi, ha⟩ := List.getElem?_eq_some_iff.1 h
  have h1 : (A.take (i + 1)).countP (fun b => decide (θ ≤ key b)) = i + 1 := by
    refine (List.countP_eq_length.2 fun b hb => ?_).trans (by rw [List.length_take]; omega)
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hb
    rw [List.length_take] at hm
    rw [List.getElem_take, decide_eq_true_eq]
    refine hθ.trans ?_
    rcases (show m ≤ i by omega).eq_or_lt with rfl | hlt
    · rw [ha]
    · have := List.pairwise_iff_getElem.1 hs m i (by omega) hi hlt
      rw [ha] at this
      exact_mod_cast this
  rw [← h1]
  exact (List.take_sublist _ _).countP_le

/-- Places of the entries with the property p. -/
def places {α : Type*} (p : α → Prop) (l : List α) : Finset ℕ :=
  (Finset.range l.length).filter fun i => ∃ a, l[i]? = some a ∧ p a

theorem mem_places {α : Type*} {p : α → Prop} {l : List α} {i : ℕ} :
    i ∈ places p l ↔ ∃ a, l[i]? = some a ∧ p a := by
  unfold places
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨(List.getElem?_eq_some_iff.1 h.choose_spec.1).1, h⟩⟩

theorem count_places {α : Type*} (p : α → Prop) (l : List α) :
    l.countP (fun a => decide (p a)) = (places p l).card := by
  induction l using List.reverseRecOn with
  | nil => simp [places]
  | append_singleton l a ih =>
    have hn : l.length ∉ places p l := by simp [mem_places]
    have e : places p (l ++ [a]) = if p a then insert l.length (places p l) else places p l := by
      ext i
      rcases lt_trichotomy i l.length with h | rfl | h
      · have h1 : i ≠ l.length := h.ne
        split_ifs <;> simp [mem_places, List.getElem?_append_left h, h1]
      · split_ifs with h <;> simp [mem_places, h]
      · have h1 : i ≠ l.length := h.ne'
        have h2 : (l ++ [a])[i]? = none := List.getElem?_eq_none (by simp; omega)
        have h3 : l[i]? = none := List.getElem?_eq_none h.le
        split_ifs <;> simp [mem_places, h1, h2, h3]
    rw [List.countP_append, ih, e]
    by_cases h : p a
    · rw [ite_eq_left h, Finset.card_insert_of_notMem hn]; simp [h]
    · rw [ite_eq_right h]; simp [h]

variable {n : ℕ} {x : FiniteSample n}

theorem event_of {c : FanCaller (ST1.representative x.1.1)} {a} (ha : a ∈ callerTrace x c) :
    a.step.child = a.child.filling.1 := by
  unfold callerTrace at ha
  cases ht : c.target x with
  | none => simp [ht] at ha
  | some t =>
    rw [ht] at ha
    obtain ⟨y, hy⟩ := P656.trace_event _ _ ha
    exact P910.event_child hy

/-- A large child at the place i: there is a target, and there are at least i large steps. -/
theorem child_place {c d : FanCaller (ST1.representative x.1.1)} {i : ℕ} {θ : ℝ}
    (h : (callerChildren x c)[i]? = some d) (hd : θ ≤ d.disk.filling.1) :
    (c.target x).isSome ∧ i ≤ (bigSteps θ (S48.callerSteps x c)).card := by
  have h1 := sorted_count (fun e : FanCaller (ST1.representative x.1.1) => e.disk.filling.1) _ h hd
  constructor
  · by_contra hn
    have ht : c.target x = none := by simpa using hn
    have h2 : terminalCaller x c = none := by simp [terminalCaller, ht]
    simp [P910.trace_nil ht, h2] at h1
  · rw [List.countP_append, List.countP_map] at h1
    have h2 : (terminalCaller x c).toList.countP
        (fun e => decide (θ ≤ ((e.disk.filling.1 : ℕ) : ℝ))) ≤ 1 :=
      List.countP_le_length.trans (by cases terminalCaller x c <;> simp)
    have h3 : (callerTrace x c).countP ((fun e : FanCaller (ST1.representative x.1.1) =>
        decide (θ ≤ ((e.disk.filling.1 : ℕ) : ℝ))) ∘ detachedCaller x c) =
        (S48.callerSteps x c).countP fun a => decide (θ ≤ a.child) := by
      unfold S48.callerSteps
      rw [List.countP_map]
      refine List.countP_congr fun a ha => ?_
      simp only [Function.comp_apply, decide_eq_true_eq, P943.detached_disk, event_of ha]
    rw [h3, count_places fun a : Step => θ ≤ a.child] at h1
    have h4 : places (fun a : Step => θ ≤ a.child) (S48.callerSteps x c) =
        bigSteps θ (S48.callerSteps x c) := by
      ext i
      rw [mem_places, bigSteps, Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h => ⟨(List.getElem?_eq_some_iff.1 h.choose_spec.1).1, h⟩, fun h => h.2⟩
    rw [h4] at h1
    omega

theorem perim_le (d : FanCaller (ST1.representative x.1.1)) (birth : ℕ) {P unit : ℝ} (hP : 1 < P) :
    nodePerim (.inr (callerNode x d birth P unit)) * P ≤ d.disk.filling.1 := by
  have h0 := route_at hP (S48.callerSplit x d) (S48.callerSteps x d) 0
  have h1 : callerPath x d P 0 = WithLp.toLp 2 ![((S48.callerSplit x d).left : ℝ) / P,
      ((S48.callerSplit x d).right : ℝ) / P] := by
    rw [P967.callerPath_route]
    simpa [S08.runLengths] using h0
  have h2 := (P874.frame_lengths d.disk.boundary d.sourceIndex
    (d.disk.boundary.idxOf ((d.target x).getD d.active))).1
  rw [P656.boundary_length] at h2
  change (callerPath x d P 0 0 + callerPath x d P 0 1) * P ≤ _
  rw [h1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hP0 : P ≠ 0 := by linarith
  rw [← add_div, div_mul_cancel₀ _ hP0]
  exact_mod_cast h2

/-- A large node at the place i of the tree of a query. -/
theorem query_place {X : S48.FanInput} {P unit δ : ℝ} (hP : 1 < P) (hδ : 0 < δ) {k i : ℕ}
    (h : δ ≤ nodePerim (diskTree X.1 X.2 P unit k [i])) :
    ∃ r, nodeRecord X k [] = some (true,r) ∧ i ≤ (bigSteps (δ * P) r.2).card := by
  have hP0 : 0 < P := by linarith
  have key : ∀ (J : JoinedDisk X.1.1 X.1.2) (T : Unit ⊕ S12.PrimaryNode), joinedDisk X.1.2 = some J →
      T = (match descendCaller (J.sample,X.2) (queryStart J X.2 k) [i] with
        | none => .inl ()
        | some c => .inr (callerNode (J.sample,X.2) c (Encodable.encode [i]) P unit)) →
      δ ≤ nodePerim T →
      ∃ r, nodeRecord X k [] = some (true,r) ∧ i ≤ (bigSteps (δ * P) r.2).card := by
    intro J T hJ hT hle
    cases hd : descendCaller (J.sample,X.2) (queryStart J X.2 k) [i] with
    | none =>
      rw [hd] at hT
      rw [hT] at hle
      exact absurd hle (not_le.2 hδ)
    | some d =>
      rw [hd] at hT
      rw [hT] at hle
      have h1 : (callerChildren (J.sample,X.2) (queryStart J X.2 k))[i]? = some d := by
        simp only [descendCaller, Option.bind_eq_some_iff, Option.some.injEq] at hd
        obtain ⟨e, he, rfl⟩ := hd
        exact he
      have h2 : δ * P ≤ d.disk.filling.1 := by
        refine le_trans ?_ (perim_le d (Encodable.encode [i]) (unit := unit) hP)
        gcongr
      obtain ⟨h3, h4⟩ := child_place h1 h2
      refine ⟨(S48.callerSplit (J.sample,X.2) (queryStart J X.2 k),
        S48.callerSteps (J.sample,X.2) (queryStart J X.2 k)), ?_, h4⟩
      unfold nodeRecord
      rw [hJ]
      simp [descendCaller, h3]
  cases hJ : joinedDisk X.1.2 with
  | none =>
    exfalso
    have : diskTree X.1 X.2 P unit k [i] = .inl () := by
      cases k <;> simp [diskTree, diskFreshTree, diskQueryTree, hJ, S12.emptyPrimary]
    rw [this] at h
    exact absurd h (not_le.2 hδ)
  | some J =>
    refine key J _ hJ ?_ h
    cases k <;> simp only [diskTree, diskFreshTree, diskQueryTree, hJ, queryStart] <;>
      (split <;> rename_i h9 <;> rw [h9])

/-- **Few large children of the root of a query**, uniformly in the perimeter of the disk. -/
theorem query_children (P : ℕ → ℝ) (hP : ∀ j, 0 < P j) (hl : Tendsto P atTop atTop) (K : ℝ) (k : ℕ)
    {δ : ℝ} (hδ : 0 < δ) {η : ℝ≥0∞} (hη : 0 < η) : ∃ N : ℕ, ∀ᶠ j in atTop, ∀ n : ℕ, (n:ℝ) ≤ K * P j →
      S48.fanLaw n {X | ∃ i ≥ N, δ ≤ nodePerim
        (diskTree X.1 X.2 (P j) (pairAreaUnit (P j)) k [i])} ≤ η := by
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  obtain ⟨M, L, h3⟩ := P1663.Gap3_of k [] (η/2) hη2
  obtain ⟨C, hC, h2⟩ := P1662.Gap2_of k [] M
  let R : ℝ := L * (|K| + 1)
  have hθ : 0 < η / 2 / (C+1) := ENNReal.div_pos hη2.ne' (by finiteness)
  obtain ⟨N, h1⟩ := words_few P hP hl R L hδ hθ
  refine ⟨N + 1, ?_⟩
  filter_upwards [h1, hl.eventually_gt_atTop 1] with j hj hj1 n hn
  let A : Set (S08.SideLengths × List Step) :=
    {r | ((r.1.perimeter:ℝ) ≤ R * P j ∧ ∀ s, r.1.perimeter ≤ L * (r.1.get s + 1)) ∧
      N < (bigSteps (δ * P j) r.2).card}
  have hA := h2 n A (η / 2 / (C+1)) fun b => by
    by_cases hb : (b.perimeter:ℝ) ≤ R * P j ∧ ∀ s, b.perimeter ≤ L * (b.get s + 1)
    · exact (measure_mono fun s hs => hs.2).trans (hj b hb.1 hb.2)
    · have : {s : S08.PeelingSequence | (b,S48.stopWord s) ∈ A} = ∅ :=
        eq_empty_of_forall_notMem fun s hs => hb hs.1
      rw [this, measure_empty]
      exact zero_le
  refine (measure_mono (t := _ ∪ _) fun X hX => ?_).trans ((measure_union_le _ _).trans
    ((add_le_add (h3 n) (hA.trans ?_)).trans (ENNReal.add_halves η).le))
  · by_cases hg : SurvivorAbove X k [] M ∨ ∃ t r, nodeRecord X k [] = some (t,r) ∧
        (L * (n+1) < r.1.perimeter ∨ t = true ∧ ∃ s, L * (r.1.get s + 1) < r.1.perimeter)
    · exact Or.inl hg
    · push Not at hg
      right
      obtain ⟨i, hi, hle⟩ := hX
      obtain ⟨r, hr, hc⟩ := query_place hj1 hδ hle
      have g1 := (hg.2 true r hr).1
      have hsize : (r.1.perimeter:ℝ) ≤ R * P j := by
        have e1 : (r.1.perimeter:ℝ) ≤ L * (n+1) := by exact_mod_cast g1
        refine e1.trans ?_
        have e2 : (n:ℝ) + 1 ≤ (|K| + 1) * P j := by
          nlinarith [le_abs_self K, hP j]
        calc (L:ℝ) * (n+1) ≤ L * ((|K| + 1) * P j) := by gcongr
          _ = R * P j := by ring
      exact ⟨hg.1, r, ⟨⟨hsize, (hg.2 true r hr).2 rfl⟩, by omega⟩, hr⟩
  · calc C * (η / 2 / (C+1)) ≤ (C+1) * (η / 2 / (C+1)) := by gcongr; exact le_self_add
      _ = η / 2 := ENNReal.mul_div_cancel (by positivity) (by finiteness)

end CriticalFK.P1560
