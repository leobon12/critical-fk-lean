import CriticalFK.P1693Dense
import CriticalFK.P1693Mode

/-! P1693: along a run, the entry with a given rank among the entries of some sweeps stands at a fixed address, which is read from
the limit tree and the limiting paths of the sweeps. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1693
open I01 S08 P1153 P1159 P594 P560

/-- The sweep number s is there. -/
def IsRank (c : FiniteChartCode) (s : ℕ) : Prop :=
  ∃ i n y z, (mosaicRequests c.key.requests)[i]? = some (.sweep n y z) ∧ sweepRank (mosaicRequests c.key.requests) i = s

/-- The addresses with a perimeter above κ which the sweep owns. -/
def large (t : S12.PrimaryInput) (κ : ℚ) (w : S12.SidePath) : List S12.Address :=
  if h : {l | l ∈ Own t w ∧ (κ : ℝ) < perimOf (t l)}.Finite then h.toFinset.toList else []

/-- All of them, for a list of sweeps, sorted. -/
def ranks (t : S12.PrimaryInput) (W : ℕ → S12.SidePath) (ss : List ℕ) (κ : ℚ) : List S12.Address :=
  (ss.flatMap fun s => large t κ (W s)).mergeSort fun a b => decide (perimOf (t a) ≥ perimOf (t b))

/-- The sorted entries of a list of sweeps at one sample. -/
def sorted (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (ss : List ℕ) : List (Option (FanCaller (ST1.representative x.2.1.1.1))) :=
  (ss.flatMap (entries x P c.key.requests m)).mergeSort fun a b => decide (osz a ≥ osz b)

theorem large_eq {t : S12.PrimaryInput} {κ : ℚ} {w : S12.SidePath} {F : Finset S12.Address}
    (h : ∀ l, l ∈ F ↔ l ∈ Own t w ∧ (κ : ℝ) < perimOf (t l)) : large t κ w = F.toList := by
  have h1 : {l | l ∈ Own t w ∧ (κ : ℝ) < perimOf (t l)} = ↑F := by ext l; exact (h l).symm
  have h2 : {l | l ∈ Own t w ∧ (κ : ℝ) < perimOf (t l)}.Finite := h1 ▸ F.finite_toSet
  rw [large, dif_pos h2]
  congr 1
  ext l
  rw [Set.Finite.mem_toFinset]
  exact (h l).symm

theorem mem_large {t : S12.PrimaryInput} {κ : ℚ} {w : S12.SidePath} {l} (h : l ∈ large t κ w) : l ∈ Own t w := by
  unfold large at h
  split_ifs at h with h1
  · exact ((Set.Finite.mem_toFinset h1).1 (Finset.mem_toList.1 h)).1
  · simp at h

theorem perm_flatMap {A B : Type*} (L : List A) (f g : A → List B) (h : ∀ a ∈ L, (f a).Perm (g a)) : (L.flatMap f).Perm (L.flatMap g) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.flatMap_cons]
    exact (h a List.mem_cons_self).append (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {m : ℕ → MosaicMarks} {t : S12.PrimaryInput} {C : ChartCut c}

theorem word_tendsto (h : Run c P x m t C) (s : ℕ) :
    Tendsto (fun j => (finiteScales c (x j) (P j) (m j)).2.2 s) atTop (𝓝 (C.1.2.2 s)) :=
  tendsto_pi_nhds.1 h.cut.fst_nhds.snd_nhds.snd_nhds s

/-- The large entries of one sweep along a run. -/
theorem large_ev (h : Run c P x m t C) {κ : ℚ} (hκ : 0 < κ) {s : ℕ} (hs : IsRank c s) :
    (∃ F : Finset S12.Address, (∀ l, l ∈ F ↔ l ∈ Own t (C.1.2.2 s) ∧ (κ : ℝ) < perimOf (t l)) ∧ large t κ (C.1.2.2 s) = F.toList) ∧
      ∀ᶠ j in atTop, ((entries (x j) (P j) c.key.requests (m j) s).filter
        fun o => decide (κ * P j < osz o)).Perm ((large t κ (C.1.2.2 s)).map fun l => finiteCaller (x j) l) := by
  obtain ⟨H, g, hF⟩ := h.base
  obtain ⟨i, n, y, z, hr, rfl⟩ := hs
  obtain ⟨a, v, ha, hf⟩ := follow_at g h.real hr
  obtain ⟨F, h1, h2⟩ := sweep_large h.fine.good h.fine.extra h.seq g hF hr ha hf (word_tendsto h _) hκ
  have h3 := large_eq h1
  exact ⟨⟨F, h1, h3⟩, by rw [h3]; exact h2⟩

/-- **The entry with rank r stands at a fixed address.** -/
theorem rank_ev (h : Run c P x m t C) {ss : List ℕ} (hs : ∀ s ∈ ss, IsRank c s) {κ : ℚ} (hκ : 0 < κ) {r : ℕ} {l : S12.Address}
    (hr : (ranks t C.1.2.2 ss κ)[r]? = some l) :
    ∀ᶠ j in atTop, (sorted c (x j) (P j) (m j) ss)[r]? = some (finiteCaller (x j) l) := by
  set L := ranks t C.1.2.2 ss κ with hL
  have hsort : L.Pairwise fun a b => perimOf (t a) ≥ perimOf (t b) := by
    have h1 := List.pairwise_mergeSort (le := fun a b => decide (perimOf (t a) ≥ perimOf (t b)))
      (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; linarith)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _) (ss.flatMap fun s => large t κ (C.1.2.2 s))
    exact h1.imp fun h => by simpa using h
  have hmem : ∀ a ∈ L, ∃ b k, a = P873.child b k := by
    intro a ha
    obtain ⟨s, -, h1⟩ := List.mem_flatMap.1 ((List.mergeSort_perm _ _).mem_iff.1 ha)
    exact (mem_large h1).1
  obtain ⟨H, -⟩ := h.base
  have h1 : ∀ᶠ j in atTop, ∀ a ∈ L.toFinset, ∀ b ∈ L.toFinset, perimOf (t b) < perimOf (t a) →
      osz (finiteCaller (x j) b) < osz (finiteCaller (x j) a) := by
    refine (Filter.eventually_all_finset _).2 fun a _ => (Filter.eventually_all_finset _).2 fun b _ => ?_
    by_cases hab : perimOf (t b) < perimOf (t a)
    · filter_upwards [(per_ev h.fine.good h.seq H b).eventually_lt (per_ev h.fine.good h.seq H a) hab] with j h2 _
      have := (div_lt_div_iff_of_pos_right (zero_lt_one.trans (h.big j))).1 h2
      exact_mod_cast this
    · exact .of_forall fun _ h' => absurd h' hab
  have h2 : ∀ᶠ j in atTop, ∀ s ∈ ss.toFinset, ((entries (x j) (P j) c.key.requests (m j) s).filter
      fun o => decide (κ * P j < osz o)).Perm ((large t κ (C.1.2.2 s)).map fun l => finiteCaller (x j) l) :=
    (Filter.eventually_all_finset _).2 fun s hs' => (large_ev h hκ (hs s (List.mem_toFinset.1 hs'))).2
  filter_upwards [h1, h2] with j q1 q2
  have hp : ((ss.flatMap (entries (x j) (P j) c.key.requests (m j))).filter fun o => decide (κ * P j < osz o)).Perm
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
      exact Or.inl (by rw [child_apart h.fine.extra h4])
  have h3 := rank_eq osz (κ * P j) hp hk (r := r) (by rw [List.length_map]; exact (List.getElem?_eq_some_iff.1 hr).1)
  rw [List.getElem?_map, hr] at h3
  exact h3

/-- **There are entries with every rank.** -/
theorem ranks_long (h : Run c P x m t C) {ss : List ℕ} (hs : ∀ s ∈ ss, IsRank c s) (hne : ss ≠ []) (r : ℕ) :
    ∃ (κ : ℚ) (l : S12.Address), 0 < κ ∧ (ranks t C.1.2.2 ss κ)[r]? = some l := by
  obtain ⟨s, hs'⟩ := List.exists_mem_of_ne_nil _ hne
  have hinf : (Own t (C.1.2.2 s)).Infinite := by
    obtain ⟨H, g, hF⟩ := h.base
    obtain ⟨i, n, y, z, hr, rfl⟩ := hs s hs'
    obtain ⟨a, v, ha, hf⟩ := follow_at g h.real hr
    obtain ⟨δ, hδ, hl⟩ := h.long
    exact own_infinite h.fine.good (h.fine.nice a) h.seq g h.real hr ha hf (word_tendsto h _) hδ
      (hl.mono fun j hj => hj.1 _ (sweepRank_lt hr rfl))
  obtain ⟨F, h1, h2⟩ := hinf.exists_subset_card_eq (r + 1)
  obtain ⟨μ, h3, h4⟩ := margin F fun l => perimOf (t l)
  obtain ⟨κ, h5, h6⟩ := exists_rat_btwn h3
  have hκ : 0 < κ := by exact_mod_cast h5
  obtain ⟨⟨F', q1, q2⟩, -⟩ := large_ev h hκ (hs s hs')
  have h7 : F ⊆ F' := fun l hl => (q1 l).2 ⟨h1 hl, h6.trans (h4 l hl (per_pos h.fine.good l))⟩
  have h8 : r < (ranks t C.1.2.2 ss κ).length := by
    rw [ranks, (List.mergeSort_perm _ _).length_eq, List.length_flatMap]
    have h9 : (large t κ (C.1.2.2 s)).length ≤ (ss.map fun s => (large t κ (C.1.2.2 s)).length).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem hs')
    have h10 := Finset.card_le_card h7
    rw [q2, Finset.length_toList] at h9
    omega
  exact ⟨κ, _, hκ, List.getElem?_eq_getElem h8⟩

end CriticalFK.P1693
#print axioms CriticalFK.P1693.rank_ev
#print axioms CriticalFK.P1693.ranks_long
