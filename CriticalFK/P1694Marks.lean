import CriticalFK.P1694Slots
import CriticalFK.P1694Form
import CriticalFK.P1697Route

/-! P1694: labels of a named caller at finite size and in the limit. Slot number j is on the rim exactly if the label j is present in the limit, and the
target is the first label which is present. Induction on the name. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1694
open S08 I01 P1153 P1159 P1163 P560 P1696

/-- Labels at finite size are the labels of the limit. -/
structure Marks (x : ℕ → PalmSample) (t : S12.PrimaryInput) (e a : S12.Address) : Prop where
  rim : ∀ j, ∀ᶠ n in atTop, ∀ d u, mosaicCaller (x n) e = some d → d.targetAt (x n).2.1 j = some u → (u ∈ d.disk.boundary ↔ Present t a j)
  aim : ∀ᶠ n in atTop, ∀ d, mosaicCaller (x n) e = some d → ∃ u, d.target (x n).2.1 = some u ∧ d.targetAt (x n).2.1 (aim t a) = some u

section
variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {m : ℕ → MosaicMarks} {t : S12.PrimaryInput} {C : ChartCut c} {e a : S12.Address}

/-- A label which is present in the limit is on the rim. -/
theorem present_rim (h : Run c P x m t C) {j : ℕ} (hj : Present t a j) : ∀ᶠ n in atTop, ∀ d u, finiteCaller (x n) a = some d →
    d.targetAt (x n).2.1 j = some u → u ∈ d.disk.boundary := by
  filter_upwards [(P1697.label_lim h a j).eventually_lt_const hj, P1697.caller_ev h a] with n h1 ⟨d', q1, q2, _⟩ d u hd hu
  cases q1.symm.trans hd
  have h1 : labelAt (finitePrimary (x n) (P n) (pairAreaUnit (P n))) a j < 1 := h1
  rw [P1697.label_fin hd hu, div_lt_one (by exact_mod_cast q2)] at h1
  rw [← List.idxOf_lt_length_iff, P656.boundary_length]
  exact_mod_cast h1

/-- The source shows whether a caller is fresh. -/
theorem fresh_ev (h : Run c P x m t C) (a : S12.Address) : ∀ᶠ n in atTop, ∀ d, finiteCaller (x n) a = some d → (d.fresh = true ↔ sourceOf (t a) ≠ 0) := by
  have hs : Tendsto (fun j => sourceOf (finitePrimary (x j) (P j) (pairAreaUnit (P j)) a)) atTop (𝓝 (sourceOf (t a))) := P1697.source_lim h a
  by_cases h0 : sourceOf (t a) = 0
  · obtain ⟨δ, hδ, hgap⟩ := h.seeds a
    rw [h0] at hs
    filter_upwards [P1697.caller_ev h a, hgap, hs.eventually_lt_const hδ] with j ⟨d', q3, q4, _⟩ q5 q6 d hd
    obtain rfl : d = d' := Option.some.inj (hd.symm.trans q3)
    refine ⟨fun hf => ?_, fun h => absurd h0 h⟩
    have q7 := q5 d q3 hf
    simp only [sourceOf, finitePrimary, q3, Sum.elim_inr, callerNode, hf, true_and, ite_eq_left q4] at q6
    linarith
  · filter_upwards [hs.eventually_ne h0] with j q6 d hd
    refine ⟨fun _ => h0, fun _ => ?_⟩
    by_contra hf
    refine q6 ?_
    simp only [sourceOf, finitePrimary, hd, Sum.elim_inr, callerNode, hf, false_and, ite_false]

theorem source_nonneg (h : Run c P x m t C) (a : S12.Address) (h0 : sourceOf (t a) ≠ 0) : 0 < sourceOf (t a) := by
  obtain ⟨δ, hδ, hgap⟩ := h.seeds a
  refine hδ.trans_le (ge_of_tendsto (P1697.source_lim h a) ?_)
  filter_upwards [P1697.caller_ev h a, hgap, fresh_ev h a] with j ⟨d, q3, q4, _⟩ q5 q6
  have hf := (q6 d q3).2 h0
  simp only [sourceOf, P1697.fin, finitePrimary, q3, Sum.elim_inr, callerNode, hf, true_and, ite_eq_left q4]
  exact q5 d q3 hf

/-- The parent of a named caller, in the tree. -/
theorem parent (h : Run c P x m t C) {n : S12.Address} {s : ℕ} (hf : ∀ᶠ j in atTop, mosaicCaller (x j) (P873.child n s) = finiteCaller (x j) a) :
    ∃ a' v' k, t a' = .inr v' ∧ a = P873.child a' k ∧ ∀ᶠ j in atTop, mosaicCaller (x j) n = finiteCaller (x j) a' := by
  obtain ⟨H, g, hF⟩ := h.base
  have alive : ∀ᶠ j in atTop, ∃ d d' ev, mosaicCaller (x j) n = some d ∧ finiteCaller (x j) a = some d' ∧ ev ∈ callerTrace (x j).2.1 d ∧
      d' = detachedCaller (x j).2.1 d ev := by
    filter_upwards [hf, P1697.caller_ev h a] with j h1 ⟨d', h2, _⟩
    obtain ⟨d, h3, ev, h4, h5⟩ := P964.child_call (h1.trans h2)
    exact ⟨d, d', ev, h3, h2, h4, h5⟩
  obtain ⟨a', v', hv', hf'⟩ := P1374.follow g n (alive.mono fun j ⟨d, _, _, h, _⟩ => ⟨d, h⟩)
  have hf' : ∀ᶠ j in atTop, mosaicCaller (x j) n = finiteCaller (x j) a' := hf'
  have hv' : t a' = .inr v' := hv'
  have hp : 0 < P594.perimOf (t a) := by
    obtain ⟨w, h1, -, h2, -⟩ := h.fine.good.node a
    rw [h1]; exact h2
  obtain ⟨B, hB⟩ := kids_bounded g hv' (half_pos hp)
  obtain ⟨k, -, hk⟩ := pick_le (N := B) (q := fun k j => ∃ d, finiteCaller (x j) (P873.child a' k) = some d ∧ finiteCaller (x j) a = some d) (by
    filter_upwards [along alive, along hf', along hB, along ((perim_lim g h.fine a).eventually_const_lt (half_lt_self hp)),
      along (h.seq.scale.eventually_gt_atTop 0)] with j ⟨d, d', ev, h1, h2, h3, h4⟩ h5 h6 h7 h8
    have hmem : d' ∈ callerChildren (x j).2.1 d := by
      simp only [callerChildren, List.mem_mergeSort]
      exact List.mem_append_left _ (h4 ▸ List.mem_map_of_mem h3)
    simp only [P594.diskPerimeter, h2] at h7
    obtain ⟨k, hk, h9⟩ := h6 d d' (h5.symm.trans h1) hmem ((lt_div_iff₀ h8).1 h7).le
    exact ⟨k, hk, d', h9, h2⟩)
  refine ⟨a', v', k, hv', (same_address h.fine ?_).symm, hf'⟩
  refine tendsto_nhds_unique_of_eventuallyEq ((perim_lim g h.fine (P873.child a' k)).mono_left V_le) ((perim_lim g h.fine a).mono_left V_le) ?_
  filter_upwards [hk] with j ⟨d, h1, h2⟩
  simp only [P594.diskPerimeter, h1, h2]

/-- The target is the first label which is present. -/
theorem aim_ev (h : Run c P x m t C) (hp : Proper t) (hf : ∀ᶠ n in atTop, mosaicCaller (x n) e = finiteCaller (x n) a)
    (hR : ∀ j, ∀ᶠ n in atTop, ∀ d u, mosaicCaller (x n) e = some d → d.targetAt (x n).2.1 j = some u → (u ∈ d.disk.boundary ↔ Present t a j)) :
    ∀ᶠ n in atTop, ∀ d, mosaicCaller (x n) e = some d → ∃ u, d.target (x n).2.1 = some u ∧ d.targetAt (x n).2.1 (aim t a) = some u := by
  have hL := h.fine.extra.labels
  obtain ⟨p1, p2, p3, p4⟩ := aim_spec hL a
  set i := aim t a
  -- the slot of the first present label is not the active slot
  have hact : ∀ᶠ n in atTop, ∀ d u, mosaicCaller (x n) e = some d → d.targetAt (x n).2.1 i = some u → u ≠ d.active := by
    by_cases h0 : sourceOf (t a) = 0
    · filter_upwards [hf, P1697.caller_ev h a, fresh_ev h a, (P1697.label_lim h a i).eventually_const_lt (hL.pos a i p1), hR i] with n q1 ⟨d', q2, q3, _⟩ q4 q5 q6 d u hd hu hua
      have hda := q1.symm.trans hd
      obtain rfl : d = d' := Option.some.inj (hda.symm.trans q2)
      have hnf : d.fresh ≠ true := fun h' => (q4 d hda).1 h' h0
      have hs := ((P964.clear_mosaic e hd).shape.resolve_left fun h => hnf h.1).2
      have q5 : 0 < labelAt (finitePrimary (x n) (P n) (pairAreaUnit (P n))) a i := q5
      rw [P1697.label_fin hda hu] at q5
      have hmem := (q6 d u hd hu).2 p1
      have h1 : d.disk.boundary.idxOf u = 0 := by
        have h2 : 0 < d.disk.boundary.length := List.length_pos_of_mem hmem
        have h3 : u = d.disk.boundary[0] := by
          rw [hua, FanCaller.active, hs, List.getElem?_eq_getElem h2, Option.getD_some]
        rw [h3]; exact (P656.boundary_nodup d.disk (P964.clear_mosaic e hd).inj).idxOf_getElem 0 h2
      rw [h1, Nat.cast_zero, zero_div] at q5
      exact lt_irrefl _ q5
    · have hs := source_nonneg h a h0
      have hall := hp.full a hs
      have hi : i = 0 := by by_contra h1; exact p2 0 (Nat.pos_of_ne_zero h1) (hall 0)
      obtain ⟨k, ⟨k1, k2⟩, -⟩ := p4 1 (by rw [hi]; exact one_ne_zero) (hall 1)
      obtain ⟨H, g, hF⟩ := h.base
      obtain ⟨v, hv, -⟩ := h.fine.good.node a
      obtain ⟨I, -, -, -, hI⟩ := P1483.kid_step g hF hv k
      have hne : ∀ᶠ n in atTop, labelAt (P1697.fin P x n) a 1 ≠ labelAt (P1697.fin P x n) a 0 := by
        have h1 := (P1697.label_lim h a 1).sub (P1697.label_lim h a 0)
        have h2 : labelAt t a 1 - labelAt t a 0 ≠ 0 := fun h' => one_ne_zero (hL.inj a 1 0 (hall 1) (by linarith))
        exact (h1.eventually_ne h2).mono fun n hn h' => hn (by rw [h', sub_self])
      filter_upwards [hf, hne, hR 0, hR 1, P1697.kid_label h hf k1 k2 hI] with n q1 q2 q3 q4 ⟨d', _, u', ev, r1, r2, _, r4, _, _, r7, r8, r9, r10, _⟩ d u hd hu hua
      obtain rfl : d = d' := Option.some.inj (hd.symm.trans r2)
      have hda := q1.symm.trans hd
      rw [hi] at hu
      -- then label 1 would be the target
      have h1 : u' ≠ u := by
        rintro rfl
        refine q2 ?_
        change labelAt (finitePrimary (x n) (P n) (pairAreaUnit (P n))) a 1 = labelAt (finitePrimary (x n) (P n) (pairAreaUnit (P n))) a 0
        rw [P1697.label_fin hda r10, P1697.label_fin hda hu]
      have hel : u' ∈ d.eligible := ((P964.clear_mosaic e hd).el u').2 ⟨r8, (q4 d u' hd r10).2 (hall 1)⟩
      have hex : ∃ j, ∃ t, d.targetAt (x n).2.1 j = some t ∧ t ∈ d.eligible ∧ t ≠ d.active := ⟨1, u', r10, hel, hua ▸ h1⟩
      have hfind : Nat.find hex = 1 := (Nat.find_eq_iff hex).2 ⟨⟨u', r10, hel, hua ▸ h1⟩, fun j hj => by
        obtain rfl : j = 0 := by omega
        rintro ⟨w, h2, -, h3⟩
        cases hu.symm.trans h2
        exact h3 hua⟩
      refine kid_target hd r4 r7 r8 r9 ?_
      unfold FanCaller.target
      rw [dite_eq_left hex, hfind]; exact r10
  have hfirst : ∀ᶠ n in atTop, ∀ j ≤ i, ∀ d u, mosaicCaller (x n) e = some d → d.targetAt (x n).2.1 j = some u → (u ∈ d.disk.boundary ↔ Present t a j) :=
    (Filter.eventually_all_finite (finite_Iic i)).2 fun j _ => hR j
  filter_upwards [hf, P1697.caller_ev h a, hact, hfirst] with n q1 ⟨d', q2, q3, q4, u₀, q5⟩ q6 q7 d hd
  obtain rfl : d = d' := Option.some.inj ((q1.symm.trans hd).symm.trans q2)
  obtain ⟨u, hu, hur⟩ := P1697.all_targets (x := x n) q4 i
  have K := P964.clear_mosaic e hd
  have hel : u ∈ d.eligible := (K.el u).2 ⟨hur, (q7 i le_rfl d u hd hu).2 p1⟩
  have hex : ∃ j, ∃ t, d.targetAt (x n).2.1 j = some t ∧ t ∈ d.eligible ∧ t ≠ d.active := ⟨i, u, hu, hel, q6 d u hd hu⟩
  have hfind : Nat.find hex = i := (Nat.find_eq_iff hex).2 ⟨⟨u, hu, hel, q6 d u hd hu⟩, fun j hj => by
    rintro ⟨w, h2, h3, -⟩
    exact p2 j hj ((q7 j hj.le d w hd h2).1 ((K.el w).1 h3).2)⟩
  refine ⟨u, ?_, hu⟩
  unfold FanCaller.target
  rw [dite_eq_left hex, hfind]; exact hu

/-- **Labels of a named caller.** -/
theorem marks (h : Run c P x m t C) (hp : Proper t) (e : S12.Address) : ∀ a, (∀ᶠ n in atTop, mosaicCaller (x n) e = finiteCaller (x n) a) → Marks x t e a := by
  have hL := h.fine.extra.labels
  -- it is enough to treat labels which are not present
  have finish : ∀ {e a}, (∀ᶠ n in atTop, mosaicCaller (x n) e = finiteCaller (x n) a) → (∀ j, ¬ Present t a j → ∀ᶠ n in atTop, ∀ d u,
      mosaicCaller (x n) e = some d → d.targetAt (x n).2.1 j = some u → u ∉ d.disk.boundary) → Marks x t e a := by
    intro e a hf hN
    have hR : ∀ j, ∀ᶠ n in atTop, ∀ d u, mosaicCaller (x n) e = some d → d.targetAt (x n).2.1 j = some u → (u ∈ d.disk.boundary ↔ Present t a j) := fun j => by
      by_cases hj : Present t a j
      · filter_upwards [hf, present_rim h hj] with n q1 q2 d u hd hu using ⟨fun _ => hj, fun _ => q2 d u (q1.symm.trans hd) hu⟩
      · filter_upwards [hN j hj] with n q1 d u hd hu using ⟨fun h' => absurd h' (q1 d u hd hu), fun h' => absurd h' hj⟩
    exact ⟨hR, aim_ev h hp hf hR⟩
  have fresh : ∀ {e a}, (∀ᶠ n in atTop, mosaicCaller (x n) e = finiteCaller (x n) a) → sourceOf (t a) ≠ 0 → Marks x t e a := fun hf h0 =>
    finish hf fun j hj => absurd (hp.full _ (source_nonneg h _ h0) j) hj
  have root : ∀ {e a}, (e = [] ∨ e = [0]) → (∀ᶠ n in atTop, mosaicCaller (x n) e = finiteCaller (x n) a) → Marks x t e a := by
    intro e a he hf
    refine fresh hf ?_
    obtain ⟨n, q1, ⟨d, q2, -⟩, q3⟩ := (hf.and ((P1697.caller_ev h a).and (fresh_ev h a))).exists
    refine (q3 d q2).1 ?_
    obtain ⟨D, b, -, rfl⟩ := P964.root_call he (q1.trans q2)
    rfl
  induction e using P964.name_induction with
  | h0 => exact fun a hf => root (.inl rfl) hf
  | h1 => exact fun a hf => root (.inr rfl) hf
  | h2 n s ih =>
    intro a hf
    by_cases h0 : sourceOf (t a) ≠ 0
    · exact fresh hf h0
    have h0 : sourceOf (t a) = 0 := not_not.1 h0
    refine finish hf fun j hj => ?_
    obtain ⟨a', v', k, hv', rfl, hf'⟩ := parent h hf
    have M := ih a' hf'
    obtain ⟨H, g, hF⟩ := h.base
    have hinh : Inherits t (P873.child a' k) := ⟨by obtain ⟨w, hw, -⟩ := h.fine.good.node (P873.child a' k); rw [hw]; rfl, h0⟩
    obtain ⟨I, -, -, -, hI⟩ := P1483.kid_step g hF hv' k
    have hI : Cuts x a' k I := hI
    -- the disk, seen from the parent
    have data : ∀ᶠ r in atTop, ∀ d u, mosaicCaller (x r) (P873.child n s) = some d → d.targetAt (x r).2.1 j = some u → u ∈ d.disk.boundary →
        ∃ ca ev, mosaicCaller (x r) n = some ca ∧ (mosaicTrace (x r) n)[I r]? = some ev ∧ finiteCaller (x r) (P873.child a' k) = some (detachedCaller (x r).2.1 ca ev) ∧
          (detachedCaller (x r).2.1 ca ev).fresh = false ∧ u ∈ ca.originalRim ∧ u ∈ ev.child.boundary ∧ ca.targetAt (x r).2.1 j = some u := by
      filter_upwards [hf, hf', hI, fresh_ev h (P873.child a' k)] with r q1 q2 ⟨ev, ca, r1, r2, r3⟩ q4 d u hd hu hub
      cases (q1.symm.trans hd).symm.trans r3
      have hfr : (detachedCaller (x r).2.1 ca ev).fresh = false := by
        by_contra h'
        exact (q4 _ r3).1 (by simpa using h') h0
      have hsame : (detachedCaller (x r).2.1 ca ev).poolKey = ca.poolKey ∧ (detachedCaller (x r).2.1 ca ev).originalRim = ca.originalRim := by
        rcases P957.detached_shape (x r).2.1 ca ev with ⟨pos, h7⟩ | ⟨-, h7⟩
        · rw [h7] at hfr; cases hfr
        · rw [h7]; exact ⟨rfl, rfl⟩
      rw [P505.detachedCaller_disk] at hub
      exact ⟨ca, ev, q2.trans r2, by rw [P1374.trace_same q2]; exact r1, r3, hfr, hsame.2 ▸ P964.rim_of_target hu, hub, (P1337.targetAt_congr hsame.1 hsame.2 j) ▸ hu⟩
    by_cases hj' : Present t a' j
    swap
    · filter_upwards [data, M.rim j] with r q1 q2 d u hd hu hub
      obtain ⟨ca, ev, r1, r2, -, r4, r5, r6, r7⟩ := q1 d u hd hu hub
      obtain ⟨z, s', h', -, -, -, r8, -⟩ := kid_slot r1 r2 r4 r5 r6
      exact hj' ((q2 ca u r1 r7).1 r8)
    by_cases hi : j = aim t a'
    · filter_upwards [data, M.aim] with r q1 q2 d u hd hu hub
      obtain ⟨ca, ev, r1, r2, -, r4, r5, r6, r7⟩ := q1 d u hd hu hub
      obtain ⟨u', h1, h2⟩ := q2 ca r1
      rw [← hi, r7] at h2
      cases h2
      exact kid_target r1 r2 r4 r5 r6 h1
    · obtain ⟨k', ⟨k1, k2⟩, -⟩ := (aim_spec hL a').2.2.2 j hi hj'
      have hkk : k' ≠ k := by rintro rfl; exact hj k2
      obtain ⟨I', -, -, -, hI'⟩ := P1483.kid_step g hF hv' k'
      have hne : ∀ᶠ r in atTop, (P594.diskPerimeter (P873.child a' k') (x r) : ℝ) / P r - (P594.diskPerimeter (P873.child a' k) (x r) : ℝ) / P r ≠ 0 :=
        ((perim_lim g h.fine (P873.child a' k')).sub (perim_lim g h.fine (P873.child a' k))).eventually_ne
          (sub_ne_zero.2 ((perims_anti g hF h.fine a').injective.ne hkk))
      filter_upwards [data, P1697.kid_label h hf' k1 k2 hI', hne] with r q1 ⟨d₁, d₂, u', ev', _, s2, s3, s4, s5, _, s7, s8, s9, s10, _⟩ q3 d u hd hu hub
      obtain ⟨ca, ev, r1, r2, r3, r4, r5, r6, r7⟩ := q1 d u hd hu hub
      cases s2.symm.trans r1
      cases s10.symm.trans r7
      have h1 := kid_once r1 r2 s4 r4 s7 r5 r6 s9
      rw [h1] at r2
      cases r2.symm.trans s4
      refine q3 (sub_eq_zero.2 ?_)
      have h2 : finiteCaller (x r) (P873.child a' k') = some d₂ := s3
      simp only [P594.diskPerimeter, r3, h2, Option.map_some, Option.getD_some, P505.detachedCaller_disk, s5]

end
end CriticalFK.P1694
#print axioms CriticalFK.P1694.marks
