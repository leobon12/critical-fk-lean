import CriticalFK.P1825Query

/-! P1825: the labels of the entry d and of a question which fits it, as slots. The first windows of the question belong to the
first labels of d on its rim; the target of a firm caller and the target of the question on the same disk are in one window. -/
noncomputable section
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1825
open I01 S03 S08 P656 P659
open P1294 (nodeLabels)

variable {k : ℕ} {x : FiniteSample k}

theorem place_inr {p : ℕ} {o : Option ℕ} {y : ℝ} (h : place p o = .inr y) : ∃ s, o = some s ∧ (s : ℝ) / p = y := by
  cases o with
  | none => cases h
  | some s => exact ⟨s, rfl, Sum.inr.inj h⟩

/-- The label j of the pool of D as a slot. -/
def poolSlot (x : FiniteSample k) (D : EmbeddedDisk (ST1.representative x.1.1)) (j : ℕ) : Option ℕ :=
  (P1295.mapQuery x D (diskEntryQuery (windowsCode []))).targetAt x j

theorem query_targetAt (D : EmbeddedDisk (ST1.representative x.1.1)) (q q' : DiskEntry) (j : ℕ) :
    (P1295.mapQuery x D q).targetAt x j = (P1295.mapQuery x D q').targetAt x j := by
  unfold FanCaller.targetAt P1295.mapQuery
  rfl

theorem poolSlot_eq (D : EmbeddedDisk (ST1.representative x.1.1)) (w : Plan) (j : ℕ) :
    (mapAsked x D w).targetAt x j = poolSlot x D j := query_targetAt _ _ _ _

theorem poolLabels_eq (D : EmbeddedDisk (ST1.representative x.1.1)) (j : ℕ) :
    poolLabels x D j = place D.filling.1 ((poolSlot x D j).map (D.boundary.idxOf ·)) := labels_place _ _ _ _ _ _

/-- The slot u of D lies in the window s. -/
def InWin (D : EmbeddedDisk (ST1.representative x.1.1)) (s : (ℚ × ℚ) × ℕ × ℕ) (u : ℕ) : Prop :=
  (s.1.1 : ℝ) ≤ (D.boundary.idxOf u : ℝ) / D.filling.1 ∧ (D.boundary.idxOf u : ℝ) / D.filling.1 ≤ s.1.2

/-- Everything about the labels which is used below. -/
structure Aimed (x : FiniteSample k) (d : FanCaller (ST1.representative x.1.1)) (ε : ℝ) (N : ℕ) (w : Plan) : Prop where
  spot : ∀ s ∈ w, s.2.1 < N ∧ ∃ t t', d.targetAt x s.2.1 = some t ∧ t ∈ d.disk.boundary ∧ poolSlot x d.disk s.2.2 = some t' ∧
    t' ∈ d.disk.boundary ∧ InWin d.disk s t' ∧ ∀ u, InWin d.disk s u → Close x ε d.disk u t
  hit : ∀ s ∈ w, ∀ s' ∈ w, (s.2.1 < s'.2.1 → s.2.2 < s'.2.2) ∧ (s.2.1 = s'.2.1 → s = s')
  first : ∀ s ∈ w, ∀ j < s.2.2, ∀ u, poolSlot x d.disk j = some u → ¬ InWin d.disk s u
  elig : ∀ u, u ∈ (mapAsked x d.disk w).eligible ↔ u ∈ d.disk.boundary ∧ ∃ s ∈ w, InWin d.disk s u
  mem : ∀ n t, d.targetAt x n = some t → t ∈ d.disk.boundary →
    ((Finset.range n).filter fun m => ∃ s, d.targetAt x m = some s ∧ s ∈ d.disk.boundary).card < w.length → ∃ s ∈ w, s.2.1 = n

theorem pairwise_hit {w : Plan} (h1 : (w.map (·.2.1)).Pairwise (· < ·)) (h2 : (w.map (·.2.2)).Pairwise (· < ·)) :
    ∀ s ∈ w, ∀ s' ∈ w, (s.2.1 < s'.2.1 → s.2.2 < s'.2.2) ∧ (s.2.1 = s'.2.1 → s = s') := by
  rw [List.pairwise_map] at h1 h2
  intro s hs s' hs'
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs'
  rcases lt_trichotomy i j with h | rfl | h
  · have a := List.pairwise_iff_getElem.1 h1 i j hi hj h
    have b := List.pairwise_iff_getElem.1 h2 i j hi hj h
    exact ⟨fun _ => b, fun e => absurd e a.ne⟩
  · exact ⟨fun h => absurd h (lt_irrefl _), fun _ => rfl⟩
  · have a := List.pairwise_iff_getElem.1 h1 j i hj hi h
    exact ⟨fun e => absurd e a.asymm, fun e => absurd e a.ne'⟩

theorem aimed {P κ ε ρ : ℝ} {K N : ℕ} {d : FanCaller (ST1.representative x.1.1)} {a : List ℕ} {w : Plan} (hK : w.length = K)
    (hc : Clear x P κ ε ρ K N d a) (hw : Fit ε (nodeLabels (callerNode x d 0 1 1)) (poolLabels x d.disk) w) :
    Aimed x d ε N w := by
  have hlen : d.disk.boundary.length = d.disk.filling.1 := boundary_length d.disk
  have hin {u : ℕ} {r : ℝ} (hr : r ≤ 1) (h : (d.disk.boundary.idxOf u : ℝ) / d.disk.filling.1 < r) : u ∈ d.disk.boundary ∨ d.disk.filling.1 = 0 := by
    rcases Nat.eq_zero_or_pos d.disk.filling.1 with hp | hp
    · exact .inr hp
    · left
      rw [← List.idxOf_lt_length_iff, hlen]
      have := (div_lt_iff₀ (by exact_mod_cast hp)).1 (h.trans_le hr)
      rw [one_mul] at this
      exact_mod_cast this
  -- labels of d
  have lab (m : ℕ) : nodeLabels (callerNode x d 0 1 1) m = place d.disk.filling.1 ((d.targetAt x m).map (d.disk.boundary.idxOf ·)) :=
    labels_place _ _ _ _ _ _
  have spot0 : ∀ s ∈ w, 0 < d.disk.filling.1 ∧ ∃ t t', d.targetAt x s.2.1 = some t ∧ t ∈ d.disk.boundary ∧ poolSlot x d.disk s.2.2 = some t' ∧
      t' ∈ d.disk.boundary ∧ InWin d.disk s t' ∧ ∀ u, InWin d.disk s u → Close x ε d.disk u t := by
    intro s hs
    obtain ⟨h1, h2, h3, ⟨y, hy, y1, y2⟩, z, hz, z1, z2⟩ := hw.win s hs
    rw [lab] at hy
    rw [poolLabels_eq] at hz
    obtain ⟨i, hi, rfl⟩ := place_inr hy
    obtain ⟨j, hj, rfl⟩ := place_inr hz
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hi
    obtain ⟨t', ht', rfl⟩ := Option.map_eq_some_iff.1 hj
    have hp : 0 < d.disk.filling.1 := by
      rcases Nat.eq_zero_or_pos d.disk.filling.1 with hp | hp
      · rw [hp, Nat.cast_zero, div_zero] at y1; linarith
      · exact hp
    have hp' : (0 : ℝ) < d.disk.filling.1 := by exact_mod_cast hp
    refine ⟨hp, t, t', ht, (hin h2 y2).resolve_right hp.ne', ht', (hin h2 z2).resolve_right hp.ne', ⟨z1.le, z2.le⟩, fun u hu => ?_⟩
    obtain ⟨u1, u2⟩ := hu
    unfold Close
    have : |(d.disk.boundary.idxOf u : ℝ) / d.disk.filling.1 - (d.disk.boundary.idxOf t : ℝ) / d.disk.filling.1| ≤ ε := by
      rw [abs_le]; constructor <;> linarith
    rwa [← sub_div, abs_div, abs_of_pos hp', div_le_iff₀ hp'] at this
  -- a label on the rim before a label of the plan belongs to the plan
  have back : ∀ s ∈ w, ∀ m < s.2.1, m < N → (∃ t, d.targetAt x m = some t ∧ t ∈ d.disk.boundary) → ∃ s' ∈ w, s'.2.1 = m := by
    rintro s hs m hm hN ⟨t, ht, htD⟩
    by_contra hno
    push Not at hno
    obtain ⟨y, hy, hy'⟩ := hw.rest s hs m hm hno
    rw [lab, ht] at hy
    obtain rfl := Sum.inr.inj hy
    have hp' : (0 : ℝ) < d.disk.filling.1 := by exact_mod_cast (spot0 s hs).1
    obtain ⟨-, h2, -⟩ := hc.inner m hN t htD ht
    have := (div_le_iff₀ hp').2 h2
    have := hc.fine
    linarith
  have hnd : ((w.map (·.2.1)).toFinset).card = K := by
    rw [List.toFinset_card_of_nodup (hw.raw.imp fun h => h.ne), List.length_map, hK]
  have low : ∀ s ∈ w, s.2.1 < N := by
    intro s hs
    by_contra hN
    push Not at hN
    have hsub : insert s.2.1 ((Finset.range N).filter fun m => ∃ s, d.targetAt x m = some s ∧ s ∈ d.disk.boundary) ⊆
        (w.map (·.2.1)).toFinset := by
      intro m hm
      rw [List.mem_toFinset, List.mem_map]
      rcases Finset.mem_insert.1 hm with rfl | hm
      · exact ⟨s, hs, rfl⟩
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hm
        have h1 := Finset.mem_range.1 h1
        exact back s hs m (by omega) h1 h2
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp; omega), hnd] at this
    have := hc.many
    omega
  refine ⟨fun s hs => ⟨low s hs, (spot0 s hs).2⟩, pairwise_hit hw.raw hw.hit, ?_, ?_, ?_⟩
  · intro s hs j hj u hu hn
    obtain ⟨y, hy, h⟩ := hw.first s hs j hj
    rw [poolLabels_eq, hu] at hy
    obtain rfl := Sum.inr.inj hy
    obtain ⟨h1, h2⟩ := hn
    rcases h with h | h <;> linarith
  · intro u
    change u ∈ d.disk.boundary.filter _ ↔ _
    rw [List.mem_filter, diskEntryQuery_windowsCode]
    simp only [decide_eq_true_eq, DiskEntry.Asks, List.mem_map, List.map_map]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨-, ⟨s, hs, rfl⟩, -, -, -, h1, h2⟩
      exact ⟨s, hs, h1, h2⟩
    · rintro ⟨s, hs, h1, h2⟩
      obtain ⟨w1, w2, -, ⟨y, -, y1, y2⟩, -⟩ := hw.win s hs
      exact ⟨_, ⟨s, hs, rfl⟩, w1, y1.trans y2, w2, h1, h2⟩
  · intro n t ht htD hcard
    have hn : n < N := by
      by_contra hN
      push Not at hN
      have := Finset.card_le_card (Finset.filter_subset_filter (fun m => ∃ s, d.targetAt x m = some s ∧ s ∈ d.disk.boundary)
        (Finset.range_mono hN))
      have := hc.many
      omega
    by_contra hno
    push Not at hno
    have hsub : (w.map (·.2.1)).toFinset ⊆ (Finset.range n).filter fun m => ∃ s, d.targetAt x m = some s ∧ s ∈ d.disk.boundary := by
      intro m hm
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hm)
      obtain ⟨-, t1, -, h1, h2, -⟩ := spot0 s hs
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, t1, h1, h2⟩
      rcases lt_trichotomy s.2.1 n with h | h | h
      · exact h
      · exact absurd h (hno s hs)
      · obtain ⟨s', hs', e⟩ := back s hs n h hn ⟨t, ht, htD⟩
        exact absurd e (hno s' hs')
    have := Finset.card_le_card hsub
    omega
end CriticalFK.P1825
