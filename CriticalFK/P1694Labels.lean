import CriticalFK.P1694Place
import CriticalFK.P1694Fresh

/-! P1694: all labels and orders of the first node of an entry. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1694
open S08 I01 P1153 P1159 P1163 P560 P1696

section
variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {m : ℕ → MosaicMarks} {t : S12.PrimaryInput} {C : ChartCut c}
  {i : ℕ} {e a : S12.Address} {s : MosaicTime} {v : S12.PrimaryNode} {b : Option (Fin c.blocks)} {ι : ℕ} {θ : ℝ≥0}

theorem slots_all {k : ℕ} {y : FiniteSample k} {d : FanCaller (ST1.representative y.1.1)} {j : ℕ} {u : ℕ} (h : d.targetAt y j = some u) (l : ℕ) :
    ∃ u', d.targetAt y l = some u' := by
  unfold FanCaller.targetAt at h ⊢
  have hp : 0 < d.originalRim.length := by
    by_contra hp
    simp [cyclicSlot, hp] at h
  simp only [cyclicSlot, dite_eq_left hp, Option.bind_eq_bind, Option.bind_some]
  exact ⟨_, List.getElem?_eq_getElem (Nat.mod_lt _ hp)⟩

/-- **All labels and orders of the first node.** -/
theorem Site.labels (K : Site c P x m t C i e s a v b ι θ) {w} (hw : C.2.2 b ι [] = .inr w)
    (hu : 0 < path w 0 0 + path w 0 1) :
    (∀ j, w.2.2.2.2.2.2.2.1 j = .inr (if Keeps t a (After c P x m e s a) j then place t a v (path w 0) j else 1)) ∧
    ∀ q, w.2.2.2.2.2.2.2.2 q = .inr (if Keeps t a (After c P x m e s a) q.unpair.2 ∧ (Keeps t a (After c P x m e s a) q.unpair.1 →
      place t a v (path w 0) q.unpair.2 < place t a v (path w 0) q.unpair.1) then 1 else 0) := by
  obtain ⟨ca, z, hs, hl⟩ := K.nodes
  have hl := hl w hw
  set A := After c P x m e s a
  have hL := K.ctx.run.fine.extra.labels
  -- slots
  have hslot : ∀ᶠ n in (V : Filter ℕ), ∀ j, ∃ u, (P1291.stopped (x := (x n).2.1) (ca n) (z n)).targetAt (x n).2.1 j = some u := by
    filter_upwards [hs, along K.ctx.spot, along K.marks.aim] with n q1 q2 q3 j
    obtain ⟨u, -, q4⟩ := q3 _ q1.1
    exact slots_all (d := P1291.stopped (x := (x n).2.1) (ca n) (z n)) (j := aim t a) q4 j
  have hin : ∀ j, ∀ᶠ n in (V : Filter ℕ), ∀ u, (P1291.stopped (x := (x n).2.1) (ca n) (z n)).targetAt (x n).2.1 j = some u →
      (u ∈ (z n).pointedDisk.boundary ↔ Keeps t a A j) := fun j => by
    filter_upwards [hs, stay K j] with n q1 q2 u hu
    exact q2 _ _ u q1 hu
  have l1 : ∀ j, Tendsto (fun n => (rootAt P x n (P1291.stopped (x := (x n).2.1) (ca n) (z n))).2.2.2.2.2.2.2.1 j) V (𝓝 (w.2.2.2.2.2.2.2.1 j)) :=
    fun j => ((show Continuous fun w : S12.PrimaryNode => w.2.2.2.2.2.2.2.1 j by fun_prop).tendsto w).comp hl
  have l2 : ∀ q, Tendsto (fun n => (rootAt P x n (P1291.stopped (x := (x n).2.1) (ca n) (z n))).2.2.2.2.2.2.2.2 q) V (𝓝 (w.2.2.2.2.2.2.2.2 q)) :=
    fun q => ((show Continuous fun w : S12.PrimaryNode => w.2.2.2.2.2.2.2.2 q by fun_prop).tendsto w).comp hl
  have hpos : ∀ᶠ n in (V : Filter ℕ), 0 < (z n).pointedDisk.filling.1 := by
    filter_upwards [stay K (aim t a), hs, along K.marks.aim] with n q1 q2 q3
    obtain ⟨u, -, q3⟩ := q3 _ q2.1
    have hu := (q1 _ _ u q2 q3).2 ⟨(aim_spec hL a).1, fun k k1 k2 => absurd k2 ((aim_spec hL a).2.2.1 k k1)⟩
    rw [← P656.boundary_length]
    exact List.length_pos_of_mem hu
  -- position of a slot in finite maps
  have e1 : ∀ᶠ n in (V : Filter ℕ), ∀ j u, (P1291.stopped (x := (x n).2.1) (ca n) (z n)).targetAt (x n).2.1 j = some u →
      (rootAt P x n (P1291.stopped (x := (x n).2.1) (ca n) (z n))).2.2.2.2.2.2.2.1 j =
        .inr (((z n).pointedDisk.boundary.idxOf u : ℝ) / (z n).pointedDisk.filling.1) := .of_forall fun n j u h => by
    simp only [rootAt, callerNode, h]; rfl
  have lab : ∀ j, w.2.2.2.2.2.2.2.1 j = .inr (if Keeps t a A j then place t a v (path w 0) j else 1) := fun j => by
    split_ifs with hk
    · exact spots K hw hu hk
    · refine tendsto_nhds_unique (l1 j) (tendsto_const_nhds.congr' ?_)
      filter_upwards [hslot, hin j, hpos, e1] with n q1 q2 q3 q4
      obtain ⟨u, hu⟩ := q1 j
      rw [q4 j u hu, List.idxOf_of_notMem fun h => hk ((q2 u hu).1 h), P656.boundary_length, div_self (by exact_mod_cast q3.ne')]
  refine ⟨lab, fun q => ?_⟩
  refine tendsto_nhds_unique (l2 q) (tendsto_const_nhds.congr' ?_)
  set j := q.unpair.1
  set l := q.unpair.2
  -- the two positions are in the order of their limits
  have cmp : Keeps t a A j → Keeps t a A l → j ≠ l → ∀ᶠ n in (V : Filter ℕ), ∀ u u', (P1291.stopped (x := (x n).2.1) (ca n) (z n)).targetAt (x n).2.1 j = some u →
      (P1291.stopped (x := (x n).2.1) (ca n) (z n)).targetAt (x n).2.1 l = some u' →
      ((z n).pointedDisk.boundary.idxOf u ≤ (z n).pointedDisk.boundary.idxOf u' ↔ ¬ place t a v (path w 0) l < place t a v (path w 0) j) := by
    intro hj hl' hne
    have hd : place t a v (path w 0) j ≠ place t a v (path w 0) l := fun h =>
      hne (place_inj hL (by obtain ⟨v', h1, -, h2, -⟩ := K.ctx.run.fine.good.node a; cases h1.symm.trans K.ctx.node; exact h2) hu hj.1 hl'.1 h)
    obtain ⟨f, hf, hfr⟩ : ∃ f : Unit ⊕ ℝ → ℝ, Continuous f ∧ ∀ y, f (.inr y) = y :=
      ⟨Sum.elim (fun _ => 0) id, continuous_const.sumElim continuous_id, fun _ => rfl⟩
    have m1 := (hf.tendsto _).comp (l1 j)
    have m2 := (hf.tendsto _).comp (l1 l)
    rw [lab j, ite_eq_left hj, hfr] at m1
    rw [lab l, ite_eq_left hl', hfr] at m2
    rcases lt_or_gt_of_ne hd with h | h
    · filter_upwards [m1.eventually_lt m2 h, e1, hpos] with n q1 q2 q3 u u' hu hu'
      simp only [Function.comp, q2 j u hu, q2 l u' hu', hfr] at q1
      have q3 : (0 : ℝ) < (z n).pointedDisk.filling.1 := by exact_mod_cast q3
      have := (div_lt_div_iff_of_pos_right q3).1 q1
      have : (z n).pointedDisk.boundary.idxOf u < (z n).pointedDisk.boundary.idxOf u' := by exact_mod_cast this
      exact ⟨fun _ => not_lt.2 h.le, fun _ => this.le⟩
    · filter_upwards [m2.eventually_lt m1 h, e1, hpos] with n q1 q2 q3 u u' hu hu'
      simp only [Function.comp, q2 j u hu, q2 l u' hu', hfr] at q1
      have q3 : (0 : ℝ) < (z n).pointedDisk.filling.1 := by exact_mod_cast q3
      have := (div_lt_div_iff_of_pos_right q3).1 q1
      have : (z n).pointedDisk.boundary.idxOf u' < (z n).pointedDisk.boundary.idxOf u := by exact_mod_cast this
      exact ⟨fun h' => absurd this (not_lt.2 h'), fun h' => absurd h h'⟩
  have e2 : ∀ᶠ n in (V : Filter ℕ), ∀ u u', (P1291.stopped (x := (x n).2.1) (ca n) (z n)).targetAt (x n).2.1 j = some u →
      (P1291.stopped (x := (x n).2.1) (ca n) (z n)).targetAt (x n).2.1 l = some u' →
      (rootAt P x n (P1291.stopped (x := (x n).2.1) (ca n) (z n))).2.2.2.2.2.2.2.2 q =
        .inr (if (z n).pointedDisk.boundary.idxOf u ≤ (z n).pointedDisk.boundary.idxOf u' then 0 else 1) := .of_forall fun n u u' h h' => by
    simp only [rootAt, callerNode]
    change (match (P1291.stopped (x := (x n).2.1) (ca n) (z n)).targetAt (x n).2.1 j, (P1291.stopped (x := (x n).2.1) (ca n) (z n)).targetAt (x n).2.1 l with
      | some s, some t => _ | _, _ => _) = _
    rw [h, h']; rfl
  have goal : ∀ᶠ n in (V : Filter ℕ), ∀ u u', (P1291.stopped (x := (x n).2.1) (ca n) (z n)).targetAt (x n).2.1 j = some u →
      (P1291.stopped (x := (x n).2.1) (ca n) (z n)).targetAt (x n).2.1 l = some u' →
      ((z n).pointedDisk.boundary.idxOf u ≤ (z n).pointedDisk.boundary.idxOf u' ↔
        ¬ (Keeps t a A l ∧ (Keeps t a A j → place t a v (path w 0) l < place t a v (path w 0) j))) := by
    by_cases hkl : Keeps t a A l
    · by_cases hkj : Keeps t a A j
      · by_cases hne : j = l
        · refine .of_forall fun n u u' h h' => ?_
          have : u = u' := by rw [hne] at h; exact Option.some.inj (h.symm.trans h')
          subst this
          simp [hne]
        · filter_upwards [cmp hkj hkl hne] with n q1 u u' h h'
          rw [q1 u u' h h']; simp [hkl, hkj]
      · filter_upwards [hin j, hin l] with n q1 q2 u u' h h'
        have k1 : u ∉ (z n).pointedDisk.boundary := fun h1 => hkj ((q1 u h).1 h1)
        have k2 := List.idxOf_lt_length_iff.2 ((q2 u' h').2 hkl)
        rw [List.idxOf_of_notMem k1]
        simp only [hkl, hkj, false_imp_iff, and_true, not_true_eq_false, iff_false, not_le]
        exact k2
    · filter_upwards [hin l] with n q2 u u' h h'
      have k1 : u' ∉ (z n).pointedDisk.boundary := fun h1 => hkl ((q2 u' h').1 h1)
      rw [List.idxOf_of_notMem k1]
      simp only [hkl, false_and, not_false_eq_true, iff_true]
      exact List.idxOf_le_length
  filter_upwards [hslot, e2, goal] with n q1 q2 q3
  obtain ⟨u, hu⟩ := q1 j
  obtain ⟨u', hu'⟩ := q1 l
  rw [q2 u u' hu hu']
  by_cases hb : Keeps t a A l ∧ (Keeps t a A j → place t a v (path w 0) l < place t a v (path w 0) j)
  · rw [ite_eq_left hb, ite_eq_right fun h => (q3 u u' hu hu').1 h hb]
  · rw [ite_eq_right hb, ite_eq_left ((q3 u u' hu hu').2 hb)]
end

end CriticalFK.P1694
#print axioms CriticalFK.P1694.Site.labels
