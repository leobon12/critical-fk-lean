import CriticalFK.P966Tight

/-! P966: the base coordinates of one block are tight as soon as finitely many readings of its atom are:
the rows, the durations, the outer counts, the two families of paths and the perimeters of the attached disks. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P966
open I01

variable {X : Type} [MeasurableSpace X] {μ : ℕ → Measure X}

/-- A uniform outer tail bound gives compact containment of a real reading. -/
theorem OT.of_tail {h : ℕ → X → ℝ}
    (H : ∀ ε : ℝ≥0∞, 0 < ε → ∃ C : ℝ, ∀ j, μ j {x | C < |h j x|} ≤ ε) : OT μ h := by
  intro ε hε
  obtain ⟨C, hC⟩ := H ε hε
  refine ⟨Icc (-C) C, isCompact_Icc, fun j => (measure_mono fun x hx => ?_).trans (hC j)⟩
  by_contra hn
  exact hx (abs_le.1 (not_lt.1 hn))

theorem OT.tail {h : ℕ → X → ℝ} (H : OT μ h) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ j, μ j {x | C < |h j x|} ≤ ε := by
  obtain ⟨K, hK, hj⟩ := H ε hε
  obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
  exact ⟨C, fun j => (measure_mono (t := {x | h j x ∉ K}) fun x (hx : C < |h j x|) (hx' : h j x ∈ K) =>
    absurd (hC _ hx') (not_le.2 hx)).trans (hj j)⟩

/-- A family of tails with finitely many labels. -/
theorem tail_iUnion {ι : Type} [Finite ι] {B : ι → ℕ → ℝ → Set X}
    (hm : ∀ i j, Antitone (B i j)) (H : ∀ i, ∀ ε : ℝ≥0∞, 0 < ε → ∃ C, ∀ j, μ j (B i j C) ≤ ε)
    {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ C, ∀ j, μ j (⋃ i, B i j C) ≤ ε := by
  obtain ⟨δ, hδ, hs⟩ := ENNReal.exists_pos_sum_of_countable hε.ne' ι
  choose C hC using fun i => H i (δ i) (by exact_mod_cast hδ i)
  obtain ⟨D, hD⟩ := (Set.finite_range C).bddAbove
  exact ⟨D, fun j => (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum fun i =>
    (measure_mono (hm i j (hD ⟨i, rfl⟩))).trans (hC i j)).trans hs.le)⟩

/-- Entries of a list whose length does not move. -/
theorem OT.ofFn {n : ℕ} {f : ℕ → X → Fin n → ℝ} (H : ∀ i, OT μ (fun j x => f j x i)) (i : ℕ) :
    OT μ (fun j x => (List.ofFn (f j x))[i]?.getD 0) := by
  by_cases h : i < n
  · simpa [List.getElem?_ofFn, h] using H ⟨i, h⟩
  · simpa [List.getElem?_ofFn, h] using OT.const (μ := μ) (0 : ℝ)

theorem OT.append {n : ℕ} {l k : ℕ → X → List ℝ} (hl : ∀ j x, (l j x).length = n)
    (H : ∀ i : ℕ, OT μ (fun j x => (l j x)[i]?.getD 0))
    (H' : ∀ i : ℕ, OT μ (fun j x => (k j x)[i]?.getD 0)) (i : ℕ) :
    OT μ (fun j x => (l j x ++ k j x)[i]?.getD 0) := by
  by_cases h : i < n
  · simpa [List.getElem?_append, hl, h] using H i
  · simpa [List.getElem?_append, hl, h] using H' (i - n)

variable {c : FiniteChartCode} {b : Fin c.blocks}

/-- What has to be proved about the atoms of one block. -/
structure BlockOT (μ : ℕ → Measure X) (a : ℕ → X → BlockAtom c b) (P : ℕ → ℝ) : Prop where
  rows : ∀ i, OT μ fun j x => ((a j x).1.2 i : ℝ) / P j
  time : ∀ i, OT μ fun j x => ((a j x).1.1.1.1 i : ℝ) / F05.peelingTime (P j)
  outer : ∀ i, OT μ fun j x => ((a j x).1.1.2.1 i : ℝ) / P j
  sweep : ∀ s, OT μ fun j x => blockSweepPath (a j x) (P j) s
  run : ∀ s, OT μ fun j x => blockRunPath (a j x) (P j) s
  child : ∀ i, ∀ ε : ℝ≥0∞, 0 < ε → ∃ C : ℝ, ∀ j,
    μ j {x | ∃ k, C < |(((a j x).1.1.1.2 i k).2.2.1 : ℝ) / P j|} ≤ ε
  terminal : ∀ i, OT μ fun j x => (((a j x).2 i).1 : ℝ) / P j

theorem blockDiskAt_cases (a : BlockAtom c b) (i : ℕ) :
    blockDiskAt a i = (⟨0, S03.pointDisk⟩, (false, 0, 0)) ∨
    (∃ t, blockDiskAt a i = (a.2 t, (false, t.val, 0))) ∨
    ∃ s k, blockDiskAt a i = ((a.1.1.1.2 s k).2.2, (true, s.val, k.val)) := by
  unfold blockDiskAt
  rcases h : (blockDisks a)[i]? with _ | d
  · exact .inl rfl
  · have hd := List.mem_of_getElem? h
    simp only [blockDisks, List.mem_append, List.mem_ofFn, List.mem_mergeSort, List.mem_flatMap,
      List.mem_finRange, true_and] at hd
    rcases hd with ⟨t, rfl⟩ | ⟨s, k, rfl⟩
    · exact .inr (.inl ⟨t, rfl⟩)
    · exact .inr (.inr ⟨s, k, rfl⟩)

theorem BlockOT.parameter {a : ℕ → X → BlockAtom c b} {P : ℕ → ℝ} (H : BlockOT μ a P) :
    OT μ fun j x => blockParameter (a j x) (P j) := by
  refine .prod (.pi fun i => ?_) (.pi H.sweep)
  refine .append (n := c.dim b + (compiledLayout c b).sweeps.length) (fun j x => by simp) (fun i => ?_)
    (fun i => .ofFn H.outer i) i
  exact .append (n := c.dim b) (fun j x => by simp) (fun i => .ofFn H.rows i) (fun i => .ofFn H.time i) i

theorem BlockOT.readout {a : ℕ → X → BlockAtom c b} {P : ℕ → ℝ} (H : BlockOT μ a P)
    (r : ℕ → X → ℕ → ℝ≥0∞) : OT μ fun j x => blockReadout (a j x) (P j) (r j x) := by
  refine .pi fun i => .prod ?_ (.prod (.of_compact univ isCompact_univ fun _ _ => mem_univ _)
    (.prod (.pi fun m => ?_) (.of_compact univ isCompact_univ fun _ _ => mem_univ _)))
  · by_cases hi : i % 2 = 0
    · simpa [hi] using H.sweep (i / 2)
    · simpa [hi] using H.run (i / 2)
  match m with
  | 0 =>
    refine .of_compact (Icc 0 1) isCompact_Icc fun j x => ?_
    split_ifs <;> simp
  | 1 =>
    refine .of_compact (Icc 0 ((compiledLayout c b).terminals.length + (compiledLayout c b).sweeps.length : ℝ))
      isCompact_Icc fun j x => ?_
    change ((blockDiskAt (a j x) i).2.2.1 : ℝ) ∈ _
    rcases blockDiskAt_cases (a j x) i with h | ⟨t, h⟩ | ⟨s, k, h⟩ <;> rw [h] <;>
      refine ⟨Nat.cast_nonneg _, ?_⟩ <;> dsimp only
    · simp only [Nat.cast_zero]; positivity
    · have : ((t : ℕ) : ℝ) ≤ (compiledLayout c b).terminals.length := by exact_mod_cast t.2.le
      linarith [(Nat.cast_nonneg (compiledLayout c b).sweeps.length : (0 : ℝ) ≤ _)]
    · have : ((s : ℕ) : ℝ) ≤ (compiledLayout c b).sweeps.length := by exact_mod_cast s.2.le
      linarith [(Nat.cast_nonneg (compiledLayout c b).terminals.length : (0 : ℝ) ≤ _)]
  | 2 =>
    refine .of_tail fun ε hε => ?_
    obtain ⟨C, hC⟩ := tail_iUnion (μ := μ)
      (B := fun s j C => {x | C < |((a j x).1.1.1.1 s : ℝ) / F05.peelingTime (P j)|})
      (fun s j C D h x hx => lt_of_le_of_lt h hx) (fun s ε hε => (H.time s).tail hε) hε
    refine ⟨max C 0, fun j => (measure_mono fun x hx => ?_).trans (hC j)⟩
    simp only [mem_ofPred_eq] at hx
    rcases blockDiskAt_cases (a j x) i with h | ⟨t, h⟩ | ⟨s, k, h⟩ <;> rw [h] at hx
    · simp at hx
    · simp at hx
    · refine mem_iUnion.2 ⟨s, lt_of_lt_of_le ((le_max_left _ _).trans_lt hx) ?_⟩
      rw [abs_div, abs_div, Nat.abs_cast, Nat.abs_cast]
      gcongr
      exact k.2.le
  | 3 =>
    refine .of_tail fun ε hε => ?_
    obtain ⟨C, hC⟩ := tail_iUnion (μ := μ)
      (B := fun s j C => {x | ∃ k, C < |(((a j x).1.1.1.2 s k).2.2.1 : ℝ) / P j|})
      (fun s j C D h x ⟨k, hx⟩ => ⟨k, lt_of_le_of_lt h hx⟩) H.child (ENNReal.half_pos hε.ne')
    obtain ⟨D, hD⟩ := tail_iUnion (μ := μ)
      (B := fun t j C => {x | C < |(((a j x).2 t).1 : ℝ) / P j|})
      (fun s j C D h x hx => lt_of_le_of_lt h hx) (fun t ε hε => (H.terminal t).tail hε) (ENNReal.half_pos hε.ne')
    refine ⟨max (max C D) 0, fun j => (measure_mono fun x hx => ?_).trans
      ((measure_union_le _ _).trans ((add_le_add (hC j) (hD j)).trans (ENNReal.add_halves ε).le))⟩
    simp only [mem_ofPred_eq] at hx
    rcases blockDiskAt_cases (a j x) i with h | ⟨t, h⟩ | ⟨s, k, h⟩ <;> rw [h] at hx
    · simp at hx
    · exact .inr (mem_iUnion.2 ⟨t, ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hx⟩)
    · exact .inl (mem_iUnion.2 ⟨s, k, ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hx⟩)
  | m + 4 => exact .const 0

/-- The base coordinates of a block. -/
theorem BlockOT.base {a : ℕ → X → BlockAtom c b} {P : ℕ → ℝ} (H : BlockOT μ a P)
    (r : ℕ → X → ℕ → ℝ≥0∞) :
    OT μ fun j x => (blockParameter (a j x) (P j), blockReadout (a j x) (P j) (r j x)) :=
  H.parameter.prod (H.readout r)

/-- The reference half, from the atoms of the reference law. -/
theorem referenceTight_of (H : ∀ (P : ℕ → ℝ), (∀ j, 0 < P j) → Tendsto P atTop atTop → ∀ c b,
    BlockOT (fun j => augmentedReferenceLaw c b (P j)) (fun _ z => z.1) P) : P551.ReferenceBaseTight := by
  intro P hP hP' F _ c b
  exact OT.tight_map (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    ((H P hP hP' c b).base fun j z => F j c b (z.1, z.2))

end CriticalFK.P966
