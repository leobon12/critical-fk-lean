import CriticalFK.P1663Aims
import CriticalFK.P910Trace
import CriticalFK.P874Reserve
import CriticalFK.P658Probability
import CriticalFK.P967Disks

/-! P1663: what the paths in the unit 2 say about the records of the nodes: split perimeters, sides, last survivors. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1663
open I01 P967

theorem route_total (r : S08.SideLengths × List F14.Step) (t : ℝ≥0) :
    total (routePath 2 r) t = ((S08.runLengths r.1 (r.2.take ⌊t / P163.clockMesh 2⌋₊)).getD r.1).perimeter := total_sides _ t

theorem route_zero (r : S08.SideLengths × List F14.Step) : total (routePath 2 r) 0 = r.1.perimeter := by
  rw [route_total]; simp [S08.runLengths]

theorem route_side (r : S08.SideLengths × List F14.Step) : 2 * routePath 2 r 0 0 = r.1.left ∧ 2 * routePath 2 r 0 1 = r.1.right := by
  have h0 := (side_root (r.1, r.2)).1
  have h1 := (side_root (r.1, r.2)).2
  change routePath 2 r 0 0 = _ at h0
  change routePath 2 r 0 1 = _ at h1
  rw [h0, h1]; constructor <;> ring

/-- In the end the path is constant. -/
theorem route_end (r : S08.SideLengths × List F14.Step) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    total (routePath 2 r) n = ((S08.runLengths r.1 r.2).getD r.1).perimeter := by
  have hm : 0 < P163.clockMesh 2 := P163.clockMesh_pos (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_ge ((r.2.length : ℝ≥0) * P163.clockMesh 2)
  refine ⟨N, fun n hn => ?_⟩
  have h1 : r.2.length ≤ ⌊(n : ℝ≥0) / P163.clockMesh 2⌋₊ := by
    refine Nat.le_floor ?_
    rw [le_div_iff₀ hm]
    exact hN.trans (by exact_mod_cast hn)
  rw [route_total, List.take_of_length_le h1]

theorem rest_total (t : ℝ≥0) : total restPath t = 2 := by
  have h : ∀ s, restPath t s = 0 := fun s => by
    unfold restPath GMCTilings.stepPath
    split_ifs <;> rfl
  unfold total; rw [h, h]; ring

variable {n : ℕ} {x : FiniteSample n}

theorem split_bounds (c : FanCaller (ST1.representative x.1.1)) :
    c.disk.filling.1 ≤ (S48.callerSplit x c).perimeter ∧ (S48.callerSplit x c).perimeter ≤ c.disk.filling.1 + 2 := by
  have h := P874.frame_lengths c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf ((c.target x).getD c.active))
  rw [P656.boundary_length] at h
  unfold S48.callerSplit S08.SideLengths.perimeter
  omega

/-- The last survivor is not larger than the end of the path. -/
theorem survivor_le {c d : FanCaller (ST1.representative x.1.1)} (hd : terminalCaller x c = some d) :
    d.disk.filling.1 ≤ ((S08.runLengths (S48.callerSplit x c) (S48.callerSteps x c)).getD (S48.callerSplit x c)).perimeter := by
  by_cases hne : callerTrace x c = []
  · have h1 : S48.callerSteps x c = [] := by simp [S48.callerSteps, hne]
    have h2 : d.disk = c.disk := by
      unfold terminalCaller at hd
      cases ht : c.target x with
      | none => simp [ht] at hd
      | some t =>
        simp only [ht, hne, Option.bind_eq_bind, Option.bind_some, List.getLast?_nil, Option.map_none, Option.getD_none] at hd
        split_ifs at hd
        rw [← Option.some.inj hd]
    rw [h1, h2]
    simpa [S08.runLengths] using (split_bounds c).1
  · have h := P910.terminal_perimeter hd hne
    cases hr : S08.runLengths (S48.callerSplit x c) (S48.callerSteps x c) with
    | none => rw [hr] at h; simp at h; omega
    | some b => rw [hr] at h; simpa using h.symm.le

/-- Without a target nothing is below the caller. -/
theorem no_children {c : FanCaller (ST1.representative x.1.1)} (h : c.target x = none) : callerChildren x c = [] := by
  have h1 : callerTrace x c = [] := by unfold callerTrace; rw [h]
  have h2 : terminalCaller x c = none := by unfold terminalCaller; rw [h]; rfl
  unfold callerChildren
  rw [h1, h2]; simp

theorem descend_append (a b : S12.Address) : ∀ c : FanCaller (ST1.representative x.1.1),
    descendCaller x c (a ++ b) = (descendCaller x c a).bind fun d => descendCaller x d b := by
  induction a with
  | nil => intro c; rfl
  | cons i a ih =>
    intro c
    simp only [List.cons_append, descendCaller]
    cases (callerChildren x c)[i]? with
    | none => rfl
    | some d => exact ih d

/-- The records of a survivor on the way and of its parent. -/
theorem survivor_records {x : S48.FanInput} {k : ℕ} {a : S12.Address} {M : ℕ} (h : SurvivorAbove x k a M) :
    ∃ (b : S12.Address) (i : ℕ), b ++ [i] <+: a ∧ ∃ t r t' r', nodeRecord x k b = some (t, r) ∧ nodeRecord x k (b ++ [i]) = some (t', r') ∧
      M < ((S08.runLengths r.1 r.2).getD r.1).perimeter ∧ r'.1.perimeter ≤ ((S08.runLengths r.1 r.2).getD r.1).perimeter + 2 := by
  obtain ⟨J, hJ, b, i, r, rfl, d, e, hd, he, hi, hM⟩ := h
  have h1 := survivor_le he
  have h2 := (split_bounds e).2
  refine ⟨b, i, ⟨r, by simp⟩, (d.target (J.sample,x.2)).isSome, (S48.callerSplit (J.sample,x.2) d, S48.callerSteps (J.sample,x.2) d), (e.target (J.sample,x.2)).isSome,
    (S48.callerSplit (J.sample,x.2) e, S48.callerSteps (J.sample,x.2) e), ?_, ?_, hM.trans_le h1, h2.trans (Nat.add_le_add_right h1 2)⟩
  · simp only [nodeRecord, hJ, hd, Option.map_some]
  · have h3 : descendCaller (J.sample,x.2) (queryStart J x.2 k) (b ++ [i]) = some e := by
      rw [descend_append, hd]
      simp only [Option.bind_some, descendCaller, hi]
    simp only [nodeRecord, hJ, h3, Option.map_some]

/-- The path of a node with a record. -/
theorem path_record {x : S48.FanInput} {k : ℕ} {a : S12.Address} {t r} (h : nodeRecord x k a = some (t, r)) :
    nodePath (diskTree x.1 x.2 2 (pairAreaUnit 2) k a) = routePath 2 r := by rw [diskTree_path, h]; rfl

/-- **A sound node is good.** -/
theorem sound_good {ρ : ℝ} {m k : ℕ} {a : S12.Address} {x : S48.FanInput}
    (h : Sound ρ m (paths (diskTree x.1 x.2 2 (pairAreaUnit 2) k)) a) (M : ℕ) : ¬ SurvivorAbove x k a M ∧
    ∀ t r, nodeRecord x k a = some (t, r) → ρ * r.1.perimeter ≤ m ∧ ∀ s, ρ * r.1.perimeter ≤ r.1.get s + 1 := by
  rw [sound_iff] at h
  obtain ⟨-, ⟨-, -, h2, h3⟩, h4⟩ := h
  constructor
  · intro hs
    obtain ⟨b, i, hb, t, r, t', r', e1, e2, -, e4⟩ := survivor_records hs
    obtain ⟨-, -, N, hN⟩ := h4 b i hb
    obtain ⟨N', hN'⟩ := route_end r
    have h5 := hN (max N N') (le_max_left _ _)
    rw [path_record e1, path_record e2, hN' _ (le_max_right _ _), route_zero] at h5
    have h6 : (r'.1.perimeter : ℝ) ≤ ((S08.runLengths r.1 r.2).getD r.1).perimeter + 2 := by exact_mod_cast e4
    linarith
  · intro t r hr
    rw [path_record hr, route_zero] at h2 h3
    refine ⟨h2, fun s => ?_⟩
    cases s
    · have := h3 0
      rw [(route_side r).1] at this
      exact this
    · have := h3 1
      rw [(route_side r).2] at this
      exact this

/-- The bad event of `P967.SizesGood`. -/
def Bad (k : ℕ) (a : S12.Address) (n M L : ℕ) : Set S48.FanInput :=
  {x | SurvivorAbove x k a M ∨ ∃ t r, nodeRecord x k a = some (t,r) ∧
      (L * (n+1) < r.1.perimeter ∨ t = true ∧ ∃ s, L * (r.1.get s + 1) < r.1.perimeter)}

theorem bad_mono {k : ℕ} {a : S12.Address} {n M M' L L' : ℕ} (hM : M ≤ M') (hL : L ≤ L') : Bad k a n M' L' ⊆ Bad k a n M L := by
  rintro x (⟨J, hJ, b, i, r, h1, d, e, h2, h3, h4, h5⟩ | ⟨t, r, h1, h2⟩)
  · exact .inl ⟨J, hJ, b, i, r, h1, d, e, h2, h3, h4, hM.trans_lt h5⟩
  · refine .inr ⟨t, r, h1, h2.imp (fun h => ?_) fun ⟨h, s, h'⟩ => ⟨h, s, ?_⟩⟩
    · exact (Nat.mul_le_mul_right _ hL).trans_lt h
    · exact (Nat.mul_le_mul_right _ hL).trans_lt h'

/-- One fixed perimeter: the numbers are finite. -/
theorem small_one (k : ℕ) (a : S12.Address) (n : ℕ) {η : ℝ≥0∞} (hη : 0 < η) : ∃ M : ℕ, S48.fanLaw n (Bad k a n M M) ≤ η := by
  have : IsProbabilityMeasure (S48.fanLaw n) := fan_prob n
  let T : S48.FanInput → S12.PrimaryInput := fun x => diskTree x.1 x.2 2 (pairAreaUnit 2) k
  have hT : Measurable T := diskTree_measurable _ _ _
  let V : ℕ → Set S48.FanInput := fun M => {x | (M:ℝ) < total (nodePath (T x a)) 0 ∨ ∃ j : ℕ, ∃ N : ℕ, ∀ m : ℕ, N ≤ m → (M:ℝ) < total (nodePath (T x (a.take j))) m ∧ j ≤ a.length}
  have hsub : ∀ M, Bad k a n M M ⊆ V M := by
    rintro M x (h | ⟨t, r, h1, h2⟩)
    · obtain ⟨b, i, hb, t, r, t', r', e1, e2, e3, -⟩ := survivor_records h
      obtain ⟨N, hN⟩ := route_end r
      have h5 : b <+: a := (List.prefix_append b [i]).trans hb
      refine .inr ⟨b.length, N, fun m hm => ⟨?_, h5.length_le⟩⟩
      rw [← List.prefix_iff_eq_take.1 h5, path_record e1, hN m hm]
      exact_mod_cast e3
    · refine .inl ?_
      rw [path_record h1, route_zero]
      have h3 : M < r.1.perimeter := by
        rcases h2 with h2 | ⟨-, s, h2⟩ <;> nlinarith
      exact_mod_cast h3
  have hmeas : ∀ M, MeasurableSet (V M) := fun M => by
    refine MeasurableSet.union (s₁ := {x | (M:ℝ) < total (nodePath (T x a)) 0}) ?_ ?_
    · exact measurableSet_lt measurable_const ((total_measurable a 0).comp hT)
    · exact mex fun j => mex fun N => mall fun m => mall fun _ =>
        mand (measurableSet_lt measurable_const ((total_measurable (a.take j) m).comp hT)) (.const _)
  have hanti : Antitone V := fun M M' h x hx => by
    have h' : (M:ℝ) ≤ M' := by exact_mod_cast h
    exact hx.imp (fun h1 => h'.trans_lt h1) fun ⟨j, N, h1⟩ => ⟨j, N, fun m hm => ⟨h'.trans_lt (h1 m hm).1, (h1 m hm).2⟩⟩
  have hempty : ⋂ M, V M = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    -- each path is constant in the end
    have hc : ∀ b, ∃ N c : ℕ, ∀ m : ℕ, N ≤ m → total (nodePath (T x b)) m = c := fun b => by
      cases hr : nodeRecord x k b with
      | none =>
        refine ⟨0, 2, fun m _ => ?_⟩
        have : nodePath (T x b) = restPath := by simp only [T, diskTree_path, hr]; rfl
        rw [this, rest_total]; norm_num
      | some z =>
        obtain ⟨N, hN⟩ := route_end z.2
        exact ⟨N, _, fun m hm => by rw [show nodePath (T x b) = _ from path_record (t := z.1) (r := z.2) hr]; exact hN m hm⟩
    choose N c hc using hc
    obtain ⟨m, hm⟩ := exists_nat_ge (total (nodePath (T x a)) 0)
    let C := ∑ j ∈ Finset.range (a.length + 1), c (a.take j)
    rcases mem_iInter.1 hx (m + C) with h | ⟨j, N', h⟩
    · push_cast at h; have : (0:ℝ) ≤ C := Nat.cast_nonneg _; linarith
    · obtain ⟨h1, h2⟩ := h (max N' (N (a.take j))) (le_max_left _ _)
      rw [hc _ _ (le_max_right _ _)] at h1
      have h3 : c (a.take j) ≤ C := Finset.single_le_sum (f := fun j => c (a.take j)) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
      have h4 : m + C < c (a.take j) := by exact_mod_cast h1
      omega
  have hlim := tendsto_measure_iInter_atTop (μ := S48.fanLaw n) (fun M => (hmeas M).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  rw [hempty, measure_empty] at hlim
  obtain ⟨M, hM⟩ := (hlim.eventually (ge_mem_nhds hη)).exists
  exact ⟨M, (measure_mono (hsub M)).trans hM⟩

/-- A query without a positive slot has only its root. -/
theorem no_aim {n k : ℕ} (hn : 2 ≤ n) (h : ∀ t ∈ aims n k, t = 0) {x : S48.FanInput} (hx : x.1.1 = n) (a : S12.Address) (M : ℕ) {L : ℕ} (hL : 2 ≤ L) :
    x ∉ Bad k a n M L := by
  cases k with
  | zero => exact absurd (h 1 (show 1 < n by omega)) one_ne_zero
  | succ j =>
    -- the root has no target
    have hroot : ∀ J : JoinedDisk x.1.1 x.1.2, (diskQueryCaller J x.2 (diskEntryQuery j)).target (J.sample, x.2) = none := by
      intro J
      set c := diskQueryCaller J x.2 (diskEntryQuery j) with hc
      unfold FanCaller.target
      split_ifs with hex
      · exfalso
        obtain ⟨-, t, -, ht, hne⟩ := hex
        have hb : J.interior.boundary.length = n := (P656.boundary_length _).trans hx
        obtain ⟨h1, h2⟩ := List.mem_filter.1 (show t ∈ J.interior.boundary.filter _ from ht)
        have h3 : (diskEntryQuery j).Asks ((J.interior.boundary.idxOf t : ℝ) / x.1.1) := by simpa using h2
        have hy : J.interior.boundary.idxOf t < n := by rw [← hb]; exact List.idxOf_lt_length_iff.2 h1
        have hs : c.sourceIndex < n := by
          change ((cyclicSlot x.1.1 (diskEntryQuery j).1).map Fin.val).getD 0 < n
          rw [hx]
          cases hcs : cyclicSlot n (diskEntryQuery j).1 with
          | none => simp; omega
          | some z => simpa using z.2
        have hs' : c.sourceIndex = ((cyclicSlot n (diskEntryQuery j).1).map Fin.val).getD 0 := by rw [← hx]; rfl
        have hxr : (x.1.1 : ℝ) = n := by exact_mod_cast hx
        rw [hxr] at h3
        have hys : J.interior.boundary.idxOf t ≠ c.sourceIndex := fun h5 => by
          refine hne ?_
          have h6 : c.active = J.interior.boundary[c.sourceIndex]?.getD 0 := rfl
          rw [h6, ← h5, List.getElem?_eq_getElem (by rw [hb]; exact hy), Option.getD_some, List.getElem_idxOf]
        set y := J.interior.boundary.idxOf t
        have key : ∀ z, z < n → (z + c.sourceIndex) % n = y → z = 0 := fun z hz h5 => h z ⟨hz, by rw [← hs', h5]; exact h3⟩
        rcases lt_or_ge y c.sourceIndex with h5 | h5
        · have := key (y + n - c.sourceIndex) (by omega) (by
            rw [show y + n - c.sourceIndex + c.sourceIndex = y + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hy])
          omega
        · have := key (y - c.sourceIndex) (by omega) (by
            rw [show y - c.sourceIndex + c.sourceIndex = y by omega, Nat.mod_eq_of_lt hy])
          omega
      · rfl
    have hdesc : ∀ (J : JoinedDisk x.1.1 x.1.2) (i : ℕ) (b : S12.Address), descendCaller (J.sample, x.2) (queryStart J x.2 (j+1)) (i :: b) = none :=
      fun J i b => by
        simp only [descendCaller, queryStart, no_children (hroot J)]; rfl
    rintro (⟨J, hJ, b, i, r, rfl, d, e, h1, h2, h3, h4⟩ | ⟨t, r, h1, h2⟩)
    · cases b with
      | nil =>
        obtain rfl : queryStart J x.2 (j+1) = d := Option.some.inj h1
        rw [show callerChildren (J.sample, x.2) (queryStart J x.2 (j+1)) = [] from no_children (hroot J)] at h3
        simp at h3
      | cons l b => rw [hdesc] at h1; cases h1
    · unfold nodeRecord at h1
      cases hJ : joinedDisk x.1.2 with
      | none => simp [hJ] at h1
      | some J =>
        simp only [hJ] at h1
        cases a with
        | cons i b => rw [hdesc] at h1; simp at h1
        | nil =>
          simp only [descendCaller, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
          obtain ⟨h5, h6⟩ := h1
          have h7 : t = false := by rw [← h5]; simp [queryStart, hroot J]
          rcases h2 with h2 | ⟨h2, -⟩
          · have h8 := (split_bounds (x := (J.sample, x.2)) (queryStart J x.2 (j+1))).2
            have h9 : (queryStart J x.2 (j+1)).disk.filling.1 = n := hx
            rw [← h6] at h2
            dsimp only at h2
            nlinarith
          · rw [h7] at h2; cases h2

end CriticalFK.P1663
