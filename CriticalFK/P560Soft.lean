import CriticalFK.P1295Limit
import CriticalFK.P1159Stable
import CriticalFK.P594Topology

/-! P560: almost every point of a stable limit is the limit of finite readings along a sequence of good samples.
Good means two things: classes K n j in which almost every sample lies from some size on (no measurability), and
classes Q κ r j whose complement has small mass for a large parameter r. The points reached form a Borel set. -/
open Set MeasureTheory Filter Topology
open scoped ENNReal
namespace CriticalFK.P560

section
variable {α X : Type} [MeasurableSpace α] {μ : Measure α} {E : ℕ → Set α} {S : Set α}
  [TopologicalSpace X]

/-- Points approached by readings at samples which are good up to n, for every n. -/
def reach (f : ℕ → α → X) (E : ℕ → Set α) (K : ℕ → ℕ → Set α) (Q : ℕ → ℕ → ℕ → Set α) (ρ : ℕ → ℕ) : Set X :=
  {x | ∀ U ∈ 𝓝 x, ∀ n, ∃ j ≥ n, ∃ w ∈ E j ∩ K n j, (∀ κ ≤ n, w ∈ Q κ (ρ κ) j) ∧ f j w ∈ U}

omit [MeasurableSpace α] in
theorem reach_closed (f : ℕ → α → X) (E K Q ρ) : IsClosed (reach f E K Q ρ) := by
  refine isClosed_of_closure_subset fun x hx U hU n => ?_
  obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.1 hU
  obtain ⟨y, hyV, hy⟩ := mem_closure_iff.1 hx V hV hxV
  obtain ⟨j, hj, w, h1, h2, h3⟩ := hy V (hV.mem_nhds hyV) n
  exact ⟨j, hj, w, h1, h2, hVU h3⟩

omit [MeasurableSpace α] in
/-- A point which is reached is the limit along a sequence. -/
theorem reach_seq [FirstCountableTopology X] {f : ℕ → α → X} {E K Q ρ} {x : X} (h : x ∈ reach f E K Q ρ) :
    ∃ (J : ℕ → ℕ) (w : ℕ → α), Tendsto J atTop atTop ∧ (∀ n, w n ∈ E (J n) ∩ K n (J n)) ∧
      (∀ κ, ∀ᶠ n in atTop, w n ∈ Q κ (ρ κ) (J n)) ∧ Tendsto (fun n => f (J n) (w n)) atTop (𝓝 x) := by
  obtain ⟨U, hU⟩ := (𝓝 x).exists_antitone_basis
  choose J hJ w h1 h2 h3 using fun n => h _ (hU.mem n) n
  exact ⟨J, w, tendsto_atTop_mono hJ tendsto_id, h1, fun κ => (eventually_ge_atTop κ).mono fun n hn => h2 n κ hn,
    hU.tendsto h3⟩

variable [MeasurableSpace X] [SecondCountableTopology X] [TopologicalSpace.PseudoMetrizableSpace X] [BorelSpace X]

/-- **Almost every point of the limit is reached.** -/
theorem reach_ae (hS : NullMeasurableSet S μ) (hSf : μ S ≠ ∞)
    (hSE : ∀ z ∈ S, ∀ᶠ j in atTop, z ∈ E j) (hm : Tendsto (fun j => μ (E j)) atTop (𝓝 (μ S)))
    {f : ℕ → α → X} {F : α → X} (hf : ∀ j, Measurable (f j)) (hF : Measurable F)
    (hw : S03.WeakLimit (fun j => (μ.restrict (E j)).map (f j)) ((μ.restrict S).map F))
    {K : ℕ → ℕ → Set α} (hK : ∀ n, ∀ᵐ z ∂μ.restrict S, ∀ᶠ j in atTop, z ∈ K n j)
    (hKm : ∀ n n' j, n ≤ n' → K n' j ⊆ K n j) {Q : ℕ → ℕ → ℕ → Set α}
    (hQ : ∀ κ, ∀ ε : ℝ≥0∞, 0 < ε → ∃ r, ∀ᶠ j in atTop, μ (E j \ Q κ r j) ≤ ε) :
    ∃ ρ : ℕ → ℕ → ℕ, ∀ᵐ z ∂μ.restrict S, F z ∈ ⋃ i, reach f E K Q (ρ i) := by
  have key : ∀ ε : ℝ≥0∞, 0 < ε → ε ≠ ∞ → ∃ ρ : ℕ → ℕ, (μ.restrict S).map F (reach f E K Q ρ)ᶜ ≤ ε + ε := by
    intro ε hε hεt
    obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ℕ
    choose ρ hρ using fun κ => hQ κ (δ κ) (hδ κ)
    refine ⟨ρ, ?_⟩
    have hx : ∀ x : ↥(reach f E K Q ρ)ᶜ, ∃ (U : Set X) (n : ℕ), IsOpen U ∧ x.1 ∈ U ∧
        ∀ j ≥ n, ∀ w ∈ E j ∩ K n j, (∀ κ ≤ n, w ∈ Q κ (ρ κ) j) → f j w ∉ U := by
      intro ⟨x, hx⟩
      simp only [reach, mem_compl_iff, mem_ofPred_eq, not_forall] at hx
      obtain ⟨U, hU, n, hn⟩ := hx
      obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.1 hU
      exact ⟨V, n, hV, hxV, fun j hj w h1 h2 h3 => hn ⟨j, hj, w, h1, h2, hVU h3⟩⟩
    choose U N hU hxU hbad using hx
    obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable U hU
    have hsub : (reach f E K Q ρ)ᶜ ⊆ ⋃ i ∈ T, U i := by
      rw [hTU]; exact fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hxU _⟩
    refine (measure_mono hsub).trans ?_
    rcases T.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨e, rfl⟩ := hT.exists_eq_range hne
    rw [biUnion_range, measure_iUnion_eq_iSup_accumulate]
    refine iSup_le fun M => ?_
    set V := accumulate (fun i => U (e i)) M with hV
    have hopen : IsOpen V := isOpen_biUnion fun i _ => hU (e i)
    refine P1295.open_le hw hopen (ENNReal.add_ne_top.2 ⟨hεt, hεt⟩) ?_
    set N' := (Finset.range (M + 1)).sup fun i => N (e i) with hN'
    have hN : ∀ i ≤ M, N (e i) ≤ N' := fun i hi =>
      Finset.le_sup (f := fun i => N (e i)) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
    -- the samples whose reading lies in V
    let B : ℕ → Set α := fun j => ⋃ κ ∈ Finset.range (N' + 1), toMeasurable μ (E j \ Q κ (ρ κ) j)
    have hBm : ∀ j, MeasurableSet (B j) := fun j => .biUnion (Finset.countable_toSet _) fun κ _ => measurableSet_toMeasurable _ _
    have hBs : ∀ᶠ j in atTop, μ (B j) ≤ ε := by
      have : ∀ᶠ j in atTop, ∀ κ ∈ Finset.range (N' + 1), μ (E j \ Q κ (ρ κ) j) ≤ δ κ :=
        (Finset.range (N' + 1)).eventually_all.2 fun κ _ => hρ κ
      filter_upwards [this] with j hj
      calc μ (B j) ≤ ∑ κ ∈ Finset.range (N' + 1), μ (toMeasurable μ (E j \ Q κ (ρ κ) j)) := measure_biUnion_finset_le _ _
        _ ≤ ∑ κ ∈ Finset.range (N' + 1), δ κ := Finset.sum_le_sum fun κ hκ => by rw [measure_toMeasurable]; exact hj κ hκ
        _ ≤ ∑' κ, δ κ := ENNReal.sum_le_tsum _
        _ ≤ ε := hsum.le
    let D : ℕ → Set α := fun j => f j ⁻¹' V \ B j
    have hDm : ∀ j, MeasurableSet (D j) := fun j => (hf j hopen.measurableSet).diff (hBm j)
    have hD0 : Tendsto (fun j => μ.restrict S (D j)) atTop (𝓝 0) := by
      have : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.2 hSf
      have h1 : ∀ᵐ z ∂μ.restrict S, ∀ᶠ j in atTop, z ∉ D j := by
        filter_upwards [hK N', ae_restrict_mem₀ hS] with z z1 z2
        filter_upwards [z1, hSE z z2, eventually_ge_atTop N'] with j j1 j2 j3 hj
        obtain ⟨i, hi, hz⟩ := mem_iUnion₂.1 hj.1
        refine hbad (e i) j ((hN i hi).trans j3) z ⟨j2, hKm _ _ _ (hN i hi) j1⟩ (fun κ hκ => ?_) hz
        by_contra hq
        exact hj.2 (mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le (hκ.trans (hN i hi)))))
          (subset_toMeasurable _ _ ⟨j2, hq⟩))
      have h2 := tendsto_lintegral_of_dominated_convergence (μ := μ.restrict S)
        (F := fun j => (D j).indicator (fun _ => (1 : ℝ≥0∞))) (f := fun _ => 0) (fun _ => 1)
        (fun j => measurable_const.indicator (hDm j)) (fun j => .of_forall fun z => indicator_le_self' (fun _ _ => bot_le) z)
        (by simpa using hSf) (h1.mono fun z hz => tendsto_const_nhds.congr' (hz.mono fun j hj => (indicator_of_notMem hj _).symm))
      simpa [lintegral_indicator (hDm _)] using h2
    have h3 := hD0.add (P1159.outside_small hSE hS hSf hm)
    rw [add_zero] at h3
    filter_upwards [hBs, h3.eventually_le_const hε] with j j1 j2
    rw [Measure.map_apply (hf j) hopen.measurableSet, Measure.restrict_apply (hf j hopen.measurableSet)]
    calc μ (f j ⁻¹' V ∩ E j) ≤ μ (B j ∪ (D j ∩ S ∪ E j \ S)) := by
          refine measure_mono fun z hz => ?_
          by_cases h1 : z ∈ B j
          · exact Or.inl h1
          · by_cases h2 : z ∈ S
            · exact Or.inr (Or.inl ⟨⟨hz.1, h1⟩, h2⟩)
            · exact Or.inr (Or.inr ⟨hz.2, h2⟩)
      _ ≤ μ (B j) + (μ (D j ∩ S) + μ (E j \ S)) := (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _)
      _ ≤ ε + ε := by
          rw [Measure.restrict_apply (hDm j)] at j2
          exact add_le_add j1 j2
  choose ρ hρ using fun i : ℕ => key ((i : ℝ≥0∞) + 1)⁻¹ (by simp) (by simp)
  refine ⟨ρ, ae_of_ae_map (p := fun x => x ∈ ⋃ i, reach f E K Q (ρ i)) hF.aemeasurable ?_⟩
  rw [ae_iff]
  refine le_antisymm (ge_of_tendsto' (x := atTop) (f := fun i : ℕ => ((i : ℝ≥0∞) + 1)⁻¹ + ((i : ℝ≥0∞) + 1)⁻¹) ?_ fun i => ?_) bot_le
  · have h1 : Tendsto (fun i : ℕ => ((i : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
      have := (ENNReal.tendsto_inv_nat_nhds_zero).comp (tendsto_add_atTop_nat 1)
      exact this.congr fun i => by simp
    simpa using h1.add h1
  · exact (measure_mono (show {x | x ∉ ⋃ i, reach f E K Q (ρ i)} ⊆ (reach f E K Q (ρ i))ᶜ from
      fun x hx h => hx (mem_iUnion.2 ⟨i, h⟩))).trans (hρ i)
end

/-- Almost sure quality gives quality in mass, for Borel classes. -/
theorem mass_of_ae {α : Type} [MeasurableSpace α] {μ : Measure α} {E : ℕ → Set α} {S : Set α}
    (hS : NullMeasurableSet S μ) (hSf : μ S ≠ ∞) (hSE : ∀ z ∈ S, ∀ᶠ j in atTop, z ∈ E j)
    (hm : Tendsto (fun j => μ (E j)) atTop (𝓝 (μ S))) {Q : ℕ → ℕ → Set α} (hQ : ∀ r j, MeasurableSet (Q r j))
    (hmono : ∀ r r' j, r ≤ r' → Q r j ⊆ Q r' j) (h : ∀ᵐ z ∂μ.restrict S, ∃ r, ∀ᶠ j in atTop, z ∈ Q r j)
    (ε : ℝ≥0∞) (hε : 0 < ε) : ∃ r, ∀ᶠ j in atTop, μ (E j \ Q r j) ≤ ε := by
  have : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.2 hSf
  let B : ℕ → Set α := fun r => ⋃ j ≥ r, (Q r j)ᶜ
  have hB : ∀ r, MeasurableSet (B r) := fun r => .iUnion fun j => .iUnion fun _ => (hQ r j).compl
  have hBa : Antitone B := fun r r' hr z hz => by
    obtain ⟨j, hj, h1⟩ := mem_iUnion₂.1 hz
    exact mem_iUnion₂.2 ⟨j, le_trans hr hj, fun h2 => h1 (hmono r r' j hr h2)⟩
  have h0 : μ.restrict S (⋂ r, B r) = 0 := by
    refine measure_mono_null (fun z hz => ?_) (ae_iff.1 h)
    rintro ⟨r, hr⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 hr
    obtain ⟨j, hj, h1⟩ := mem_iUnion₂.1 (mem_iInter.1 hz (max r N))
    exact h1 (hmono r _ j (le_max_left _ _) (hN j ((le_max_right _ _).trans hj)))
  have h1 := tendsto_measure_iInter_atTop (μ := μ.restrict S) (fun r => (hB r).nullMeasurableSet) hBa ⟨0, measure_ne_top _ _⟩
  rw [h0] at h1
  have h2 : (0 : ℝ≥0∞) < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨r, hr⟩ := (h1.eventually_le_const h2).exists
  refine ⟨r, ?_⟩
  filter_upwards [(P1159.outside_small hSE hS hSf hm).eventually_le_const h2, eventually_ge_atTop r] with j j1 j2
  calc μ (E j \ Q r j) ≤ μ (B r ∩ S ∪ E j \ S) := measure_mono fun z hz => by
        by_cases h : z ∈ S
        · exact Or.inl ⟨mem_iUnion₂.2 ⟨j, j2, hz.2⟩, h⟩
        · exact Or.inr ⟨hz.1, h⟩
    _ ≤ μ (B r ∩ S) + μ (E j \ S) := measure_union_le _ _
    _ ≤ ε / 2 + ε / 2 := by rw [Function.comp_apply, Measure.restrict_apply (hB r)] at hr; exact add_le_add hr j1
    _ = ε := ENNReal.add_halves ε

/-- **One Borel map**: a reading which is injective on a Borel set has a Borel inverse there. -/
theorem inverse_of_injOn {X A : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] [MeasurableSpace A]
    [StandardBorelSpace A] {R : Set X} (hR : MeasurableSet R) {a : X → A} (ha : Measurable a) (hi : InjOn a R) :
    ∃ g : A → X, Measurable g ∧ ∀ x ∈ R, g (a x) = x := by
  classical
  have := hR.standardBorel
  have hi' : Function.Injective fun p : R => a p.1 := fun p q h => Subtype.ext (hi p.2 q.2 h)
  have he : MeasurableEmbedding fun p : R => a p.1 := (ha.comp measurable_subtype_coe).measurableEmbedding hi'
  exact ⟨_, he.measurable_extend measurable_subtype_coe (measurable_const (a := Classical.arbitrary X)),
    fun x hx => hi'.extend_apply (fun p : R => p.1) _ ⟨x, hx⟩⟩

end CriticalFK.P560
#print axioms CriticalFK.P560.reach_ae
#print axioms CriticalFK.P560.mass_of_ae
#print axioms CriticalFK.P560.inverse_of_injOn
