import CriticalFK.P1693
import CriticalFK.P1619Block
import CriticalFK.P1696Tree

/-! P1772: along a run, the entries of a block which one of its sweeps cuts off, and the addresses of the limit tree where they stand.
An entry with a rank stands at one fixed address (`P1693.rank_ev`); it belongs to the sweep whose limit path has a jump of its size; every
such address is reached once. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1772
open I01 S08 P1153 P1159 P594 P560 P1693

/-! ### One sample -/

section sample
variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

theorem layout_rank (hR : c.Realized x P m) {b : Fin c.blocks} {s : ℕ} (hs : s ∈ (compiledLayout c b).sweeps) : IsRank c s := by
  obtain ⟨-, -, j, -, q, hq, hsw, rfl⟩ := P1619.sweep_group hR (P1118.layout_sweep hs)
  cases q <;> simp only [MosaicRequest.isSweep, Bool.false_eq_true] at hsw
  exact ⟨j, _, _, _, hq, rfl⟩

theorem disk_split (b : Fin c.blocks) : blockDisks (actualBlockAtom c b x P m) =
    (List.ofFn fun i : Fin (compiledLayout c b).terminals.length => (((actualBlockAtom c b x P m).2 i, (false, i.val, 0)) : BlockDisk)) ++
      (rawDisks c b x P m).mergeSort fun x y => decide (x.1.1 ≥ y.1.1) := rfl

/-- Terminals have the flag `false`. -/
theorem flag_term (b : Fin c.blocks) {i : ℕ} (h : (blockDiskAt (actualBlockAtom c b x P m) i).2.1 = true) :
    (compiledLayout c b).terminals.length ≤ i := by
  by_contra hi
  rw [blockDiskAt, disk_split, List.getElem?_append_left (by rw [List.length_ofFn]; omega), List.getElem?_ofFn, dite_eq_left (not_le.1 hi)] at h
  simp at h

/-- The sweep behind an entry which is there. -/
theorem flag_sweep (hR : c.Realized x P m) (b : Fin c.blocks) {i : ℕ} (hi : (compiledLayout c b).terminals.length ≤ i) {d}
    (hd : cutEntry c x P m (some b) i = some d) : (blockDiskAt (actualBlockAtom c b x P m) i).2.1 = true ∧
      ∃ s, (compiledLayout c b).sweeps[(blockDiskAt (actualBlockAtom c b x P m) i).2.2.1]? = some s ∧
        some d ∈ entries x P c.key.requests m s := by
  simp only [cutEntry, blockEntry] at hd
  split_ifs at hd with h1 h2
  · refine ⟨h2, ?_⟩
    obtain ⟨s, h3, h4⟩ := Option.bind_eq_some_iff.1 hd
    obtain ⟨p, h5, h6⟩ := Option.bind_eq_some_iff.1 h4
    refine ⟨s, h3, ?_⟩
    obtain ⟨ca, h7, h8⟩ := Option.bind_eq_some_iff.1 h6
    obtain ⟨e, h9, -⟩ := Option.bind_eq_some_iff.1 h8
    rw [entries, h5, Option.map_some, Option.getD_some]
    exact List.mem_map.2 ⟨_, List.mem_range.2 (List.getElem?_eq_some_iff.1 h9).1, h6⟩
  · exfalso
    refine h2 ?_
    rw [not_le] at h1
    have h3 : blockDiskAt (actualBlockAtom c b x P m) i ∈ rawDisks c b x P m := by
      refine (List.mergeSort_perm _ fun x y => decide (x.1.1 ≥ y.1.1)).mem_iff.1 (List.mem_of_getElem? (i := i - (compiledLayout c b).terminals.length) ?_)
      have h4 := List.getElem?_eq_getElem h1
      rw [blockDiskAt, h4, Option.getD_some, ← h4, disk_split, List.getElem?_append_right (by rw [List.length_ofFn]; exact hi), List.length_ofFn]
    exact ((raw_spec hR b).2 _ h3).1

/-- One disk belongs to one sweep only. -/
theorem one_sweep (hR : c.Realized x P m) {s s' : ℕ} {o} (h : o ∈ entries x P c.key.requests m s) (h' : o ∈ entries x P c.key.requests m s')
    (h0 : 0 < osz o) : s = s' := by
  have get : ∀ {s}, o ∈ entries x P c.key.requests m s → ∃ p e, pieceWithSweep (finiteMosaicPieces x P c.key.requests m) s = some p ∧
      e ∈ p.events ∧ ∃ d, o = some d ∧ d.disk = e.child := by
    intro s h
    cases hp : pieceWithSweep (finiteMosaicPieces x P c.key.requests m) s with
    | none => rw [entries, hp] at h; simp at h
    | some p =>
      rw [entries, hp, Option.map_some, Option.getD_some] at h
      obtain ⟨k, hk, h1⟩ := List.mem_map.1 h
      have h2 := List.getElem?_eq_getElem (List.mem_range.1 hk)
      obtain ⟨d, h3, h4⟩ := entry_some hR hp h2
      exact ⟨p, _, rfl, List.mem_of_getElem? h2, d, h1.symm.trans h3, h4⟩
  obtain ⟨p, e, h1, h2, d, rfl, h3⟩ := get h
  obtain ⟨p', e', h1', h2', d', h4, h3'⟩ := get h'
  cases h4
  by_contra hne
  have hdis : ((finiteMosaicPieces x P c.key.requests m).filter fun p => p.request.isSweep).Pairwise
      fun p q => Disjoint p.ownedDarts q.ownedDarts := (hR.1.2.2.2.2.2.2.2.2.1 : PiecesDisjoint x P c.key.requests m).1.filter _
  have own : ∀ {s p} {e : PeelEvent _}, pieceWithSweep (finiteMosaicPieces x P c.key.requests m) s = some p → e ∈ p.events →
      range e.child.dart ⊆ p.ownedDarts := fun {s p e} hp he => by
    obtain ⟨-, -, a, t, u, hr, -⟩ := P1118.sweep_piece hp
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 he
    exact P1118.sweep_darts hr hk
  obtain ⟨l1, g1⟩ := List.getElem?_eq_some_iff.1 (show _ = some p from h1)
  obtain ⟨l2, g2⟩ := List.getElem?_eq_some_iff.1 (show _ = some p' from h1')
  have hD : Disjoint p.ownedDarts p'.ownedDarts := by
    rw [← g1, ← g2]
    rcases lt_or_gt_of_ne hne with h | h
    · exact List.pairwise_iff_getElem.1 hdis _ _ l1 l2 h
    · exact (List.pairwise_iff_getElem.1 hdis _ _ l2 l1 h).symm
  have h5 := hD.mono (own h1 h2) (own h1' h2')
  rw [← h3, ← h3'] at h5
  exact P874.key_ne_of_disjoint (show 0 < d.disk.filling.1 from h0) h5 rfl

end sample

/-! ### Along a run -/

variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {m : ℕ → MosaicMarks} {t : S12.PrimaryInput} {C : ChartCut c} {b : Fin c.blocks}

/-- The entry i of the block b has a rank, and the disk with this rank stands at l. -/
def Stands (t : S12.PrimaryInput) (C : ChartCut c) (b : Fin c.blocks) (i : ℕ) (l : S12.Address) : Prop :=
  (compiledLayout c b).terminals.length ≤ i ∧ ∃ κ : ℚ, 0 < κ ∧
    (ranks t C.1.2.2 (compiledLayout c b).sweeps κ)[i - (compiledLayout c b).terminals.length]? = some l

/-- The entry i belongs to the sweep number k of the block, from some size on. -/
def Owned (P : ℕ → ℝ) (x : ℕ → PalmSample) (m : ℕ → MosaicMarks) (b : Fin c.blocks) (k i : ℕ) : Prop :=
  ∀ᶠ j in atTop, (blockDiskAt (actualBlockAtom c b (x j) (P j) (m j)) i).2.1 = true ∧
    (blockDiskAt (actualBlockAtom c b (x j) (P j) (m j)) i).2.2.1 = k

theorem run_ranks (h : Run c P x m t C) (b : Fin c.blocks) : ∀ s ∈ (compiledLayout c b).sweeps, IsRank c s :=
  fun _ hs => layout_rank (h.real 0) hs

theorem size_pos (h : Run c P x m t C) (l : S12.Address) : 0 < perimOf (t l) := per_pos h.fine.good l

theorem there (h : Run c P x m t C) (l : S12.Address) : ∀ᶠ j in atTop, 0 < osz (finiteCaller (x j) l) := by
  obtain ⟨H, -, -⟩ := h.base
  filter_upwards [(per_ev h.fine.good h.seq H l).eventually_const_lt (size_pos h l)] with j hj
  by_contra h0
  rw [Nat.eq_zero_of_not_pos h0] at hj
  simp at hj

theorem same (h : Run c P x m t C) {l l' : S12.Address} (e : ∃ᶠ j in atTop, finiteCaller (x j) l = finiteCaller (x j) l') : l = l' := by
  obtain ⟨H, g, hF⟩ := h.base
  obtain ⟨j, h1, h2, d, h3, -⟩ := (e.and_eventually ((P1483.names_ev hF l').and (hF l'))).exists
  have h3 : finiteCaller (x j) l' = some d := h3
  exact h2 l d h3 (h1.trans h3)

theorem Stands.at_ (h : Run c P x m t C) {i l} (hi : Stands t C b i l) :
    ∀ᶠ j in atTop, cutEntry c (x j) (P j) (m j) (some b) i = finiteCaller (x j) l := by
  obtain ⟨h1, κ, hκ, h2⟩ := hi
  filter_upwards [rank_ev h (run_ranks h b) hκ h2] with j hj
  rw [(block_entry (h.real j) b h1).1]
  exact congrArg Option.join hj

theorem Stands.unique (h : Run c P x m t C) {i l l'} (hi : Stands t C b i l) (hi' : Stands t C b i l') : l = l' :=
  same h (((hi.at_ h).and (hi'.at_ h)).mono fun _ hj => hj.1.symm.trans hj.2).frequently

/-- The entry is the branch of the limit tree at its address. -/
theorem Stands.tree (h : Run c P x m t C) {i l} (hi : Stands t C b i l) : C.2.2 (some b) i = P1163.subtree l t :=
  (entry_at h (hi.at_ h) (.of_forall fun j => (block_entry (h.real j) b hi.1).2)).2

/-- Large disks of a sweep are entries of it. -/
theorem own_entry (h : Run c P x m t C) {s : ℕ} (hs : IsRank c s) {l} (hl : l ∈ Own t (C.1.2.2 s)) :
    ∀ᶠ j in atTop, finiteCaller (x j) l ∈ entries (x j) (P j) c.key.requests (m j) s := by
  obtain ⟨κ, h1, h2⟩ := exists_rat_btwn (size_pos h l)
  obtain ⟨⟨F, h3, h4⟩, h5⟩ := large_ev h (κ := κ) (by exact_mod_cast h1) hs
  filter_upwards [h5] with j hj
  exact (List.mem_filter.1 (hj.mem_iff.2 (List.mem_map_of_mem (by rw [h4, Finset.mem_toList, h3]; exact ⟨hl, h2⟩)))).1

theorem own_one (h : Run c P x m t C) {s s' : ℕ} (hs : IsRank c s) (hs' : IsRank c s') {l} (hl : l ∈ Own t (C.1.2.2 s))
    (hl' : l ∈ Own t (C.1.2.2 s')) : s = s' := by
  obtain ⟨j, h1, h2, h3⟩ := ((own_entry h hs hl).and ((own_entry h hs' hl').and (there h l))).exists
  exact one_sweep (h.real j) h1 h2 h3

/-- **The sweep of an entry** is the one which owns its address. -/
theorem Stands.flag (h : Run c P x m t C) {i l} (hi : Stands t C b i l) :
    ∀ᶠ j in atTop, (blockDiskAt (actualBlockAtom c b (x j) (P j) (m j)) i).2.1 = true ∧
      ∃ s, (compiledLayout c b).sweeps[(blockDiskAt (actualBlockAtom c b (x j) (P j) (m j)) i).2.2.1]? = some s ∧ l ∈ Own t (C.1.2.2 s) := by
  obtain ⟨H, g, hF⟩ := h.base
  obtain ⟨κ, h1, h2⟩ := exists_rat_btwn (size_pos h l)
  have hκ : 0 < κ := by exact_mod_cast h1
  have h3 : ∀ᶠ j in atTop, ∀ s ∈ (compiledLayout c b).sweeps.toFinset, ((entries (x j) (P j) c.key.requests (m j) s).filter
      fun o => decide (κ * P j < osz o)).Perm ((large t κ (C.1.2.2 s)).map fun l => finiteCaller (x j) l) :=
    (Filter.eventually_all_finset _).2 fun s hs => (large_ev h hκ (run_ranks h b s (List.mem_toFinset.1 hs))).2
  filter_upwards [hi.at_ h, h3, P1483.names_ev hF l, hF l, (per_ev h.fine.good h.seq H l).eventually_const_lt h2] with j q1 q2 q3 ⟨d, q4, _⟩ q5
  have q4 : finiteCaller (x j) l = some d := q4
  obtain ⟨r1, s, r2, r3⟩ := flag_sweep (h.real j) b hi.1 (q1.trans q4)
  refine ⟨r1, s, r2, ?_⟩
  have r4 : some d ∈ (entries (x j) (P j) c.key.requests (m j) s).filter fun o => decide (κ * P j < osz o) := by
    refine List.mem_filter.2 ⟨r3, ?_⟩
    rw [decide_eq_true_eq, ← q4]
    exact (lt_div_iff₀ (zero_lt_one.trans (h.big j))).1 q5
  obtain ⟨l', r5, r6⟩ := List.mem_map.1 ((q2 s (List.mem_toFinset.2 (List.mem_of_getElem? r2))).mem_iff.1 r4)
  obtain rfl : l' = l := q3 l' d q4 r6
  exact mem_large r5

theorem owned_iff (h : Run c P x m t C) {k s : ℕ} (hk : (compiledLayout c b).sweeps[k]? = some s) {i l} (hi : Stands t C b i l) :
    Owned P x m b k i ↔ l ∈ Own t (C.1.2.2 s) := by
  constructor
  · intro ho
    obtain ⟨j, h1, -, s', h2, h3⟩ := (ho.and (hi.flag h)).exists
    rw [h1.2, hk] at h2
    cases h2
    exact h3
  · intro hl
    filter_upwards [hi.flag h] with j ⟨h1, s', h2, h3⟩
    refine ⟨h1, ?_⟩
    have hs := List.mem_of_getElem? hk
    obtain rfl := own_one h (run_ranks h b _ hs) (run_ranks h b _ (List.mem_of_getElem? h2)) hl h3
    exact (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.1 h2).1 (List.nodup_dedup _)).1 (h2.trans hk.symm)

theorem owned_stands (h : Run c P x m t C) {k s : ℕ} (hk : (compiledLayout c b).sweeps[k]? = some s) {i} (ho : Owned P x m b k i) :
    ∃ l, Stands t C b i l := by
  obtain ⟨j, hj, -⟩ := ho.exists
  obtain ⟨κ, l, h1, h2⟩ := ranks_long h (run_ranks h b) (List.ne_nil_of_mem (List.mem_of_getElem? hk)) (i - (compiledLayout c b).terminals.length)
  exact ⟨l, flag_term b hj, κ, h1, h2⟩

/-- Every address which a sweep of the block owns carries an entry. -/
theorem own_stands (h : Run c P x m t C) {s : ℕ} (hs : s ∈ (compiledLayout c b).sweeps) {l} (hl : l ∈ Own t (C.1.2.2 s)) : ∃ i, Stands t C b i l := by
  obtain ⟨κ, h1, h2⟩ := exists_rat_btwn (size_pos h l)
  have hκ : 0 < κ := by exact_mod_cast h1
  obtain ⟨⟨F, h3, h4⟩, -⟩ := large_ev h hκ (run_ranks h b s hs)
  have h5 : l ∈ ranks t C.1.2.2 (compiledLayout c b).sweeps κ :=
    (List.mergeSort_perm _ _).mem_iff.2 (List.mem_flatMap.2 ⟨s, hs, by rw [h4, Finset.mem_toList, h3]; exact ⟨hl, h2⟩⟩)
  obtain ⟨r, hr⟩ := List.mem_iff_getElem?.1 h5
  exact ⟨r + (compiledLayout c b).terminals.length, Nat.le_add_left _ _, κ, hκ, by rw [Nat.add_sub_cancel]; exact hr⟩

theorem ranks_nodup (h : Run c P x m t C) (b : Fin c.blocks) {κ : ℚ} (hκ : 0 < κ) : (ranks t C.1.2.2 (compiledLayout c b).sweeps κ).Nodup := by
  refine (List.mergeSort_perm _ _).nodup_iff.2 (List.nodup_flatMap.2 ⟨fun s hs => ?_, ?_⟩)
  · obtain ⟨⟨F, h3, h4⟩, -⟩ := large_ev h hκ (run_ranks h b s hs)
    rw [h4]; exact F.nodup_toList
  · have hn : (compiledLayout c b).sweeps.Nodup := List.nodup_dedup _
    refine List.Pairwise.imp_of_mem (fun {s s'} hs hs' hne => ?_) hn
    intro l hl hl'
    exact hne (own_one h (run_ranks h b _ hs) (run_ranks h b _ hs') (mem_large hl) (mem_large hl'))

theorem ranks_mono (h : Run c P x m t C) (b : Fin c.blocks) {κ κ' : ℚ} (hκ : 0 < κ) (hle : κ ≤ κ') :
    (ranks t C.1.2.2 (compiledLayout c b).sweeps κ').length ≤ (ranks t C.1.2.2 (compiledLayout c b).sweeps κ).length := by
  refine ((ranks_nodup h b (hκ.trans_le hle)).subperm fun l hl => ?_).length_le
  obtain ⟨s, hs, h1⟩ := List.mem_flatMap.1 ((List.mergeSort_perm _ _).mem_iff.1 hl)
  refine (List.mergeSort_perm _ _).mem_iff.2 (List.mem_flatMap.2 ⟨s, hs, ?_⟩)
  obtain ⟨⟨F, h3, h4⟩, -⟩ := large_ev h (hκ.trans_le hle) (run_ranks h b s hs)
  obtain ⟨⟨F', h3', h4'⟩, -⟩ := large_ev h hκ (run_ranks h b s hs)
  rw [h4, Finset.mem_toList, h3] at h1
  rw [h4', Finset.mem_toList, h3']
  exact ⟨h1.1, lt_of_le_of_lt (by exact_mod_cast hle) h1.2⟩

/-- Different entries stand at different addresses. -/
theorem Stands.inj (h : Run c P x m t C) {i i' l} (hi : Stands t C b i l) (hi' : Stands t C b i' l) : i = i' := by
  have key : ∀ {i i'}, Stands t C b i l → Stands t C b i' l → ∀ κ κ' : ℚ, 0 < κ → κ ≤ κ' →
      (ranks t C.1.2.2 (compiledLayout c b).sweeps κ)[i - (compiledLayout c b).terminals.length]? = some l →
      (ranks t C.1.2.2 (compiledLayout c b).sweeps κ')[i' - (compiledLayout c b).terminals.length]? = some l → i = i' := by
    intro i i' hi hi' κ κ' hκ hle h1 h2
    have h3 := ((List.getElem?_eq_some_iff.1 h2).1).trans_le (ranks_mono h b hκ hle)
    have h4 := List.getElem?_eq_getElem h3
    have h5 := Stands.unique h hi' ⟨hi'.1, κ, hκ, h4⟩
    rw [← h5] at h4
    have h6 := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.1 h1).1 (ranks_nodup h b hκ)).1 (h1.trans h4.symm)
    have h7 := hi.1
    have h8 := hi'.1
    omega
  obtain ⟨-, κ, h1, h2⟩ := id hi
  obtain ⟨-, κ', h3, h4⟩ := id hi'
  rcases le_total κ κ' with hle | hle
  · exact key hi hi' κ κ' h1 hle h2 h4
  · exact (key hi' hi κ' κ h3 hle h4 h2).symm

end CriticalFK.P1772
#print axioms CriticalFK.P1772.Stands.inj
#print axioms CriticalFK.P1772.owned_iff
