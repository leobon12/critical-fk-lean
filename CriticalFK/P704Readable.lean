import CriticalFK.P704Settled

/-! P704. Events which the bare maps read in the limit (`readSpace`), and the removal of the tree: a settled variable is
independent of every readable one given the label (`tree_removed`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P704
open I01

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}

/-- The event A is read, up to small probability, by the bare map of every late stage. -/
def ReadSet (x : RawSurfaceData Ω) (A : Set Ω) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∃ B : Set Bare, MeasurableSet B ∧
    x.primary.law (symmDiff A (bare x j ⁻¹' B)) ≤ ENNReal.ofReal ε

theorem read_union {A B : Set Ω} (hA : ReadSet x A) (hB : ReadSet x B) : ReadSet x (A ∪ B) := by
  intro ε hε
  filter_upwards [hA (ε / 2) (half_pos hε), hB (ε / 2) (half_pos hε)] with j ⟨C, hC, h⟩ ⟨D, hD, h'⟩
  refine ⟨C ∪ D, hC.union hD, ?_⟩
  have hs : symmDiff (A ∪ B) (bare x j ⁻¹' (C ∪ D)) ⊆ symmDiff A (bare x j ⁻¹' C) ∪ symmDiff B (bare x j ⁻¹' D) := by
    intro ω; simp only [Set.mem_symmDiff, mem_union, mem_preimage]; tauto
  refine (measure_mono hs).trans ((measure_union_le _ _).trans ((add_le_add h h').trans ?_))
  rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

theorem read_approx {A : Set Ω}
    (h : ∀ ε : ℝ, 0 < ε → ∃ B, ReadSet x B ∧ x.primary.law (symmDiff A B) ≤ ENNReal.ofReal ε) : ReadSet x A := by
  intro ε hε
  obtain ⟨B, hB, hm⟩ := h (ε / 2) (half_pos hε)
  filter_upwards [hB (ε / 2) (half_pos hε)] with j ⟨C, hC, h'⟩
  refine ⟨C, hC, (measure_symmDiff_le _ B _).trans ((add_le_add hm h').trans ?_)⟩
  rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

theorem read_iUnion [IsProbabilityMeasure x.primary.law] {A : ℕ → Set Ω}
    (hm : ∀ n, NullMeasurableSet (A n) x.primary.law) (h : ∀ n, ReadSet x (A n)) : ReadSet x (⋃ n, A n) := by
  have hacc (N : ℕ) : ReadSet x (accumulate A N) := by
    induction N with
    | zero => simpa [accumulate] using h 0
    | succ N ih => rw [accumulate_succ]; exact read_union ih (h _)
  refine read_approx fun ε hε => ?_
  have hs (N : ℕ) : accumulate A N ⊆ ⋃ n, A n := accumulate_subset_iUnion N
  have hn (N : ℕ) : NullMeasurableSet (accumulate A N) x.primary.law := by
    unfold accumulate
    exact NullMeasurableSet.iUnion fun n => NullMeasurableSet.iUnion fun _ => hm n
  have ht : Tendsto (fun N => x.primary.law (⋃ n, A n) - x.primary.law (accumulate A N)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.sub tendsto_const_nhds (tendsto_measure_iUnion_accumulate (μ := x.primary.law) (s := A))
      (Or.inl (measure_ne_top x.primary.law (⋃ n, A n)))
  obtain ⟨N, hN⟩ := (ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  refine ⟨_, hacc N, ?_⟩
  rw [symmDiff_of_ge (hs N), measure_sdiff (hs N) (hn N) (measure_ne_top _ _)]
  exact hN.le

/-- The sigma algebra of the readable events. -/
@[reducible] def readSpace (x : RawSurfaceData Ω) [IsProbabilityMeasure x.primary.law] : MeasurableSpace Ω where
  MeasurableSet' A := NullMeasurableSet A x.primary.law ∧ ReadSet x A
  measurableSet_empty := ⟨MeasurableSet.empty.nullMeasurableSet, fun ε _ => Eventually.of_forall fun j => ⟨∅, .empty, by simp⟩⟩
  measurableSet_compl A h := ⟨h.1.compl, fun ε hε => (h.2 ε hε).mono fun j ⟨B, hB, hj⟩ => ⟨Bᶜ, hB.compl, by
    rwa [preimage_compl, compl_symmDiff_compl]⟩⟩
  measurableSet_iUnion _ h := ⟨NullMeasurableSet.iUnion fun n => (h n).1, read_iUnion (fun n => (h n).1) fun n => (h n).2⟩

theorem read_congr [IsProbabilityMeasure x.primary.law] {E : Type} [MeasurableSpace E] {f k : Ω → E}
    (hf : Measurable[readSpace x] f) (e : k =ᵐ[x.primary.law] f) : Measurable[readSpace x] k := by
  intro B hB
  have he : (k ⁻¹' B : Set Ω) =ᵐ[x.primary.law] f ⁻¹' B := e.mono fun ω h => by
    change (k ω ∈ B) = (f ω ∈ B); rw [h]
  refine ⟨(hf hB).1.congr he.symm, read_approx fun ε _ => ⟨_, (hf hB).2, ?_⟩⟩
  rw [measure_symmDiff_eq_zero_iff.2 he]; exact bot_le

private theorem vanish {O : Type} [MeasurableSpace O] (μ : Measure O) [IsFiniteMeasure μ] {S : ℕ → Set O}
    (hm : ∀ j, MeasurableSet (S j)) (h : ∀ᵐ ω ∂μ, ∀ᶠ j in atTop, ω ∉ S j) : Tendsto (fun j => μ (S j)) atTop (𝓝 0) := by
  have := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := μ) (A := (∅ : Set O)) atTop .empty hm
    (h.mono fun ω hω => hω.mono fun j hj => by simp [hj])
  simpa using this

private theorem of_Ioi {O : Type} (m : MeasurableSpace O) {f : O → ℝ≥0∞} (h : ∀ c, MeasurableSet[m] (f ⁻¹' Ioi c)) :
    Measurable[m] f := measurable_of_Ioi h

/-- A limit of functions of the bare maps is readable. -/
theorem limit_read [IsProbabilityMeasure x.primary.law] (hb : ∀ j, Measurable (bare x j)) {V : Ω → ℝ≥0∞}
    {r : ℕ → Bare → ℝ≥0∞} (hr : ∀ j, Measurable (r j))
    (h : ∀ᵐ ω ∂x.primary.law, Tendsto (fun j => r j (bare x j ω)) atTop (𝓝 (V ω))) : Measurable[readSpace x] V := by
  have hV : AEMeasurable V x.primary.law :=
    aemeasurable_of_tendsto_metrizable_ae atTop (fun j => ((hr j).comp (hb j)).aemeasurable) h
  refine read_congr (f := hV.mk V) ?_ hV.ae_eq_mk
  have hW := hV.measurable_mk
  have h' : ∀ᵐ ω ∂x.primary.law, Tendsto (fun j => r j (bare x j ω)) atTop (𝓝 (hV.mk V ω)) := by
    filter_upwards [h, hV.ae_eq_mk] with ω a b; rwa [← b]
  generalize hV.mk V = W at hW h'
  refine of_Ioi _ fun c => ⟨(hW measurableSet_Ioi).nullMeasurableSet, ?_⟩
  by_cases hc : c = ∞
  · subst hc
    have : W ⁻¹' Ioi ∞ = ∅ := by ext ω; simp
    rw [this]; exact (@MeasurableSet.empty Ω (readSpace x)).2
  obtain ⟨d, hd, hd1, hd2⟩ := exists_seq_strictAnti_tendsto' (lt_top_iff_ne_top.2 hc)
  intro ε hε
  have hslab : Tendsto (fun n => x.primary.law (W ⁻¹' Ioc c (d n))) atTop (𝓝 0) :=
    vanish _ (fun n => hW measurableSet_Ioc) (Eventually.of_forall fun ω => by
      by_cases hw : c < W ω
      · exact (hd2.eventually (gt_mem_nhds hw)).mono fun n hn hm => absurd hm.2 (not_le.2 hn)
      · exact Eventually.of_forall fun n hm => hw hm.1)
  obtain ⟨n, hn⟩ := (hslab.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 (half_pos hε)))).exists
  let bad : ℕ → Set Ω := fun j => (W ⁻¹' Iic c ∩ {ω | d n < r j (bare x j ω)}) ∪
    (W ⁻¹' Ioi (d n) ∩ {ω | r j (bare x j ω) ≤ d n})
  have hR (j : ℕ) : Measurable fun ω => r j (bare x j ω) := (hr j).comp (hb j)
  have hbad := vanish x.primary.law (S := bad)
    (fun j => ((hW measurableSet_Iic).inter (measurableSet_lt measurable_const (hR j))).union
      ((hW measurableSet_Ioi).inter (measurableSet_le (hR j) measurable_const))) (h'.mono fun ω hω => by
      have hcd := (hd1 n).1
      by_cases hw : W ω ≤ c
      · filter_upwards [hω.eventually (gt_mem_nhds (hw.trans_lt hcd))] with j hj
        rintro (h1 | h1)
        · exact absurd hj (not_lt.2 (le_of_lt h1.2))
        · exact absurd h1.1 (not_lt.2 (hw.trans hcd.le))
      by_cases hw' : d n < W ω
      · filter_upwards [hω.eventually (lt_mem_nhds hw')] with j hj
        rintro (h1 | h1)
        · exact hw h1.1
        · exact absurd hj (not_lt.2 h1.2)
      · refine Eventually.of_forall fun j => ?_
        rintro (h1 | h1)
        · exact hw h1.1
        · exact hw' h1.1)
  filter_upwards [hbad.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 (half_pos hε)))] with j hj
  refine ⟨r j ⁻¹' Ioi (d n), hr j measurableSet_Ioi, ?_⟩
  have hs : symmDiff (W ⁻¹' Ioi c) (bare x j ⁻¹' (r j ⁻¹' Ioi (d n))) ⊆ W ⁻¹' Ioc c (d n) ∪ bad j := by
    intro ω hω
    simp only [Set.mem_symmDiff, mem_preimage, mem_Ioi, not_lt] at hω
    simp only [bad, mem_union, mem_preimage, mem_Ioc, mem_inter_iff, mem_Iic, mem_Ioi, mem_ofPred_eq]
    rcases hω with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · by_cases h3 : W ω ≤ d n
      · exact Or.inl ⟨h1, h3⟩
      · exact Or.inr (Or.inr ⟨not_le.1 h3, h2⟩)
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
  refine (measure_mono hs).trans ((measure_union_le _ _).trans ((add_le_add hn.le hj.le).trans ?_))
  rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

end CriticalFK.P704
