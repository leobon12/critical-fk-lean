import CriticalFK.P1471Term
import CriticalFK.P1693

/-! P1471: where the entries of the sweeps stand. This is `P1693Rank` for a line instead of a run: the limits of the axes come from
`P1819.Track.limit`, the positive durations of the sweeps from `P1692.sweep_long`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1471
open I01 S08 P1153 P1159 P594 P560 P1693

/-- The limiting paths of the sweeps. -/
def Words (c : FiniteChartCode) (P : ℕ → ℝ) (x : ℕ → PalmSample) (m : MosaicMarks) (W : ℕ → S12.SidePath) : Prop :=
  ∀ s, Tendsto (fun j => (finiteScales c (x j) (P j) m).2.2 s) atTop (𝓝 (W s))

variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {t : S12.PrimaryInput} {H : ∀ j, Placement (x j)} {m : MosaicMarks}
  {W : ℕ → S12.SidePath}

theorem Line.words (h : Line c P x t H m) : ∃ W, Words c P x m W := by
  obtain ⟨w, hw⟩ := h.track.limit
  exact ⟨w.2.2, fun s => tendsto_pi_nhds.1 hw.snd_nhds.snd_nhds s⟩

theorem Line.seq (h : Line c P x t H m) : Seq P x t := ⟨h.track.scale, h.track.node, h.track.ring⟩

theorem Line.sweeps (h : Line c P x t H m) {i : ℕ} {n y z} (hr : (mosaicRequests c.key.requests)[i]? = some (.sweep n y z)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, δ ≤ (finiteScales c (x j) (P j) m).2.1 (sweepRank (mosaicRequests c.key.requests) i) := by
  obtain ⟨δ, h1, h2⟩ := P1692.sweep_long h.good.base h.vals h.off h.legal (.of_forall fun j => (h.real j).1.2.2.1) hr
  refine ⟨δ, h1, h2.mono fun j hj => ?_⟩
  have h3 := elapsed_eq (P := P) (x := x) (m := fun _ => m) hr j
  exact hj.trans_eq h3.symm

/-- The large entries of one sweep along a run. -/
theorem large_ev (h : Line c P x t H m) (hW : Words c P x m W) {κ : ℚ} (hκ : 0 < κ) {s : ℕ} (hs : IsRank c s) :
    (∃ F : Finset S12.Address, (∀ l, l ∈ F ↔ l ∈ Own t (W s) ∧ (κ : ℝ) < perimOf (t l)) ∧ large t κ (W s) = F.toList) ∧
      ∀ᶠ j in atTop, ((entries (x j) (P j) c.key.requests m s).filter
        fun o => decide (κ * P j < osz o)).Perm ((large t κ (W s)).map fun l => finiteCaller (x j) l) := by
  have g := h.good.base
  have hF := h.good.full
  obtain ⟨i, n, y, z, hr, rfl⟩ := hs
  obtain ⟨a, v, ha, hf⟩ := follow_at g (m := fun _ => m) h.real hr
  obtain ⟨F, h1, h2⟩ := sweep_large (m := fun _ => m) h.good.fine.good h.good.fine.extra h.seq g hF hr ha hf (hW _) hκ
  have h3 := large_eq h1
  exact ⟨⟨F, h1, h3⟩, by rw [h3]; exact h2⟩

/-- **The entry with rank r stands at a fixed address.** -/
theorem rank_ev (h : Line c P x t H m) (hW : Words c P x m W) {ss : List ℕ} (hs : ∀ s ∈ ss, IsRank c s) {κ : ℚ} (hκ : 0 < κ) {r : ℕ} {l : S12.Address}
    (hr : (ranks t W ss κ)[r]? = some l) :
    ∀ᶠ j in atTop, (sorted c (x j) (P j) m ss)[r]? = some (finiteCaller (x j) l) := by
  set L := ranks t W ss κ with hL
  have hsort : L.Pairwise fun a b => perimOf (t a) ≥ perimOf (t b) := by
    have h1 := List.pairwise_mergeSort (le := fun a b => decide (perimOf (t a) ≥ perimOf (t b)))
      (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; linarith)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _) (ss.flatMap fun s => large t κ (W s))
    exact h1.imp fun h => by simpa using h
  have hmem : ∀ a ∈ L, ∃ b k, a = P873.child b k := by
    intro a ha
    obtain ⟨s, -, h1⟩ := List.mem_flatMap.1 ((List.mergeSort_perm _ _).mem_iff.1 ha)
    exact (mem_large h1).1
  have h1 : ∀ᶠ j in atTop, ∀ a ∈ L.toFinset, ∀ b ∈ L.toFinset, perimOf (t b) < perimOf (t a) →
      osz (finiteCaller (x j) b) < osz (finiteCaller (x j) a) := by
    refine (Filter.eventually_all_finset _).2 fun a _ => (Filter.eventually_all_finset _).2 fun b _ => ?_
    by_cases hab : perimOf (t b) < perimOf (t a)
    · filter_upwards [(per_ev h.good.fine.good h.seq H b).eventually_lt (per_ev h.good.fine.good h.seq H a) hab] with j h2 _
      have := (div_lt_div_iff_of_pos_right (zero_lt_one.trans (h.good.big j))).1 h2
      exact_mod_cast this
    · exact .of_forall fun _ h' => absurd h' hab
  have h2 : ∀ᶠ j in atTop, ∀ s ∈ ss.toFinset, ((entries (x j) (P j) c.key.requests m s).filter
      fun o => decide (κ * P j < osz o)).Perm ((large t κ (W s)).map fun l => finiteCaller (x j) l) :=
    (Filter.eventually_all_finset _).2 fun s hs' => (large_ev h hW hκ (hs s (List.mem_toFinset.1 hs'))).2
  filter_upwards [h1, h2] with j q1 q2
  have hp : ((ss.flatMap (entries (x j) (P j) c.key.requests m)).filter fun o => decide (κ * P j < osz o)).Perm
      (L.map fun l => finiteCaller (x j) l) := by
    rw [List.filter_flatMap]
    refine (perm_flatMap ss _ _ fun s hs' => q2 s (List.mem_toFinset.2 hs')).trans ?_
    rw [← List.map_flatMap]
    exact ((List.mergeSort_perm _ _).symm).map _
  have hk : (L.map fun l => finiteCaller (x j) l).Pairwise fun a b => a = b ∨ osz a > osz b := by
    rw [List.pairwise_map]
    refine hsort.imp_of_mem fun {a b} ha hb h3 => ?_
    rcases h3.lt_or_eq with h4 | h4
    · exact Or.inr (q1 a (List.mem_toFinset.2 ha) b (List.mem_toFinset.2 hb) h4)
    · obtain ⟨a', k, rfl⟩ := hmem a ha
      obtain ⟨b', k', rfl⟩ := hmem b hb
      exact Or.inl (by rw [child_apart h.good.fine.extra h4])
  have h3 := rank_eq osz (κ * P j) hp hk (r := r) (by rw [List.length_map]; exact (List.getElem?_eq_some_iff.1 hr).1)
  rw [List.getElem?_map, hr] at h3
  exact h3

/-- **There are entries with every rank.** -/
theorem ranks_long (h : Line c P x t H m) (hW : Words c P x m W) {ss : List ℕ} (hs : ∀ s ∈ ss, IsRank c s) (hne : ss ≠ []) (r : ℕ) :
    ∃ (κ : ℚ) (l : S12.Address), 0 < κ ∧ (ranks t W ss κ)[r]? = some l := by
  obtain ⟨s, hs'⟩ := List.exists_mem_of_ne_nil _ hne
  have hinf : (Own t (W s)).Infinite := by
    have g := h.good.base
    have hF := h.good.full
    obtain ⟨i, n, y, z, hr, rfl⟩ := hs s hs'
    obtain ⟨a, v, ha, hf⟩ := follow_at g (m := fun _ => m) h.real hr
    obtain ⟨δ, hδ, hl⟩ := h.sweeps hr
    exact own_infinite h.good.fine.good (h.good.fine.nice a) h.seq g (m := fun _ => m) h.real hr ha hf (hW _) hδ
      hl
  obtain ⟨F, h1, h2⟩ := hinf.exists_subset_card_eq (r + 1)
  obtain ⟨μ, h3, h4⟩ := margin F fun l => perimOf (t l)
  obtain ⟨κ, h5, h6⟩ := exists_rat_btwn h3
  have hκ : 0 < κ := by exact_mod_cast h5
  obtain ⟨⟨F', q1, q2⟩, -⟩ := large_ev h hW hκ (hs s hs')
  have h7 : F ⊆ F' := fun l hl => (q1 l).2 ⟨h1 hl, h6.trans (h4 l hl (per_pos h.good.fine.good l))⟩
  have h8 : r < (ranks t W ss κ).length := by
    rw [ranks, (List.mergeSort_perm _ _).length_eq, List.length_flatMap]
    have h9 : (large t κ (W s)).length ≤ (ss.map fun s => (large t κ (W s)).length).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem hs')
    have h10 := Finset.card_le_card h7
    rw [q2, Finset.length_toList] at h9
    omega
  exact ⟨κ, _, hκ, List.getElem?_eq_getElem h8⟩


/-- **The entry of a sweep**, or no entry. -/
theorem sweep_stand (h : Line c P x t H m) {b : Option (Fin c.blocks)} {i : ℕ} (hT : ¬ TermIndex c b i) :
    (∀ᶠ j in atTop, cutEntry c (x j) (P j) m b i = none) ∨ ∃ l, ∀ᶠ j in atTop, cutEntry c (x j) (P j) m b i = finiteCaller (x j) l := by
  rcases index_cases c b i hT with ⟨ss, r, hs⟩ | hs
  swap
  · exact .inl (.of_forall fun j => (hs _ _ _ (h.real j)).1)
  set ss' := ss.filter fun s => decide (IsRank c s) with hss
  have hs' : ∀ s ∈ ss', IsRank c s := fun s hs => by simpa using (List.mem_filter.1 hs).2
  have hsort : ∀ j, cutEntry c (x j) (P j) m b i = (sorted c (x j) (P j) m ss')[r]?.join := fun j => by
    have h1 := (hs _ _ _ (h.real j)).1
    rw [flatMap_ranks] at h1
    exact h1
  by_cases hne : ss' = []
  · refine .inl (.of_forall fun j => ?_)
    rw [hsort, hne, sorted, List.flatMap_nil, List.mergeSort_nil]; rfl
  · obtain ⟨W, hW⟩ := h.words
    obtain ⟨κ, l, hκ, hl⟩ := ranks_long h hW hs' hne r
    exact .inr ⟨l, (rank_ev h hW hs' hκ hl).mono fun j hj => by rw [hsort, hj]; rfl⟩

end CriticalFK.P1471
#print axioms CriticalFK.P1471.sweep_stand
