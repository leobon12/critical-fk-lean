import CriticalFK.P595Stable

/-! P595: the two halves of the squeeze. `upper`: a finite reading below a number of the sample. `lower`: finite readings
above all numbers of a list, up to finer and finer codes. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P595

variable {Z R X : Type} [MeasurableSpace Z] [MeasurableSpace R] [TopologicalSpace X] [MeasurableSpace X]
  {ν : Measure Z} {E : ℕ → Set Z} {S : Set Z} {r : Z → R} {G : ℕ → Z → X} {F : Z → X}

omit [MeasurableSpace X] in
/-- Finitely many secure events, put together. -/
theorem boxes_of_secure {V : ℕ → Set Z} {B : ℕ → ℕ → Set Z} (O : ℕ → Set X) (hO : ∀ m, IsOpen (O m)) {A : Set R}
    (hA : MeasurableSet A) (M : ℕ) (h : ∀ m < M, Secure ν E S r G F (V m) (B m)) : ∀ ε : ℝ≥0∞, ε ≠ 0 →
    ∃ l : List (Set R × Set X), Boxes l ∧
      ν.restrict S ({z | ∃ m < M, z ∈ V m ∧ r z ∈ A ∧ F z ∈ O m} \ hits l r F) ≤ ε ∧
      ∀ᶠ j in atTop, ν.restrict (E j) (hits l r (G j) \ {z | ∃ m < M, r z ∈ A ∧ G j z ∈ O m ∧ z ∉ B m j}) ≤ ε := by
  induction M with
  | zero => exact fun ε _ => ⟨[], by simp [Boxes], by simp, by simp [hits]⟩
  | succ M ih =>
    intro ε hε
    have h2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε).ne'
    obtain ⟨l, hl, a1, a2⟩ := ih (fun m hm => h m (by omega)) _ h2
    obtain ⟨A', O', hA', hO', b1, b2⟩ := h M (by omega) _ h2
    refine ⟨(A' ∩ A, O' ∩ O M) :: l, List.forall_mem_cons.2 ⟨⟨hA'.inter hA, hO'.inter (hO M)⟩, hl⟩, ?_, ?_⟩
    · calc _ ≤ ν.restrict S (({z | ∃ m < M, z ∈ V m ∧ r z ∈ A ∧ F z ∈ O m} \ hits l r F) ∪
            (V M \ {z | r z ∈ A' ∧ F z ∈ O'})) := by
            refine measure_mono ?_
            rintro z ⟨⟨m, hm, h1, h3, h4⟩, hn⟩
            simp only [hits, List.mem_cons, exists_eq_or_imp, mem_ofPred_eq, not_or] at hn
            rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
            · exact Or.inl ⟨⟨m, hm, h1, h3, h4⟩, hn.2⟩
            · exact Or.inr ⟨h1, fun h5 => hn.1 ⟨⟨h5.1, h3⟩, h5.2, h4⟩⟩
        _ ≤ ε / 2 + ε / 2 := (measure_union_le _ _).trans (add_le_add a1 b1)
        _ = ε := ENNReal.add_halves ε
    · filter_upwards [a2, b2] with j c1 c2
      calc _ ≤ ν.restrict (E j) ((hits l r (G j) \ {z | ∃ m < M, r z ∈ A ∧ G j z ∈ O m ∧ z ∉ B m j}) ∪
            ({z | r z ∈ A' ∧ G j z ∈ O'} ∩ B M j)) := by
            refine measure_mono ?_
            rintro z ⟨hz, hn⟩
            simp only [hits, List.mem_cons, exists_eq_or_imp, mem_ofPred_eq] at hz
            rcases hz with ⟨h1, h3⟩ | hz
            · refine Or.inr ⟨⟨h1.1, h3.1⟩, by_contra fun hb => hn ⟨M, by omega, h1.2, h3.2, hb⟩⟩
            · exact Or.inl ⟨hz, fun ⟨m, hm, h4⟩ => hn ⟨m, by omega, h4⟩⟩
        _ ≤ ε / 2 + ε / 2 := (measure_union_le _ _).trans (add_le_add c1 c2)
        _ = ε := ENNReal.add_halves ε

theorem ae_le_of_rat {μ : Measure Z} {V : Set Z} {f g : Z → ℝ≥0∞}
    (h : ∀ q : ℝ≥0, μ {z | z ∈ V ∧ g z < q ∧ q < f z} = 0) : ∀ᵐ z ∂μ, z ∈ V → f z ≤ g z := by
  have h1 : ∀ᵐ z ∂μ, ∀ q : ℚ, ¬ (z ∈ V ∧ g z < (Real.toNNReal q : ℝ≥0) ∧ ((Real.toNNReal q : ℝ≥0) : ℝ≥0∞) < f z) :=
    ae_all_iff.2 fun q => by
      have := h (Real.toNNReal q)
      rw [ae_iff]
      simpa using this
  filter_upwards [h1] with z hz hV
  by_contra hn
  obtain ⟨q, -, h2, h3⟩ := ENNReal.lt_iff_exists_rat_btwn.1 (not_le.1 hn)
  exact hz q ⟨hV, h2, h3⟩

theorem liminf_aemeasurable {μ : Measure Z} {W : ℕ → Z → ℝ≥0∞} (hW : ∀ j, AEMeasurable (W j) μ) :
    AEMeasurable (fun z => liminf (fun j => W j z) atTop) μ := by
  refine ⟨_, Measurable.liminf fun j => (hW j).measurable_mk, ?_⟩
  filter_upwards [ae_all_iff.2 fun j => (hW j).ae_eq_mk] with z hz
  simp only [hz]

theorem null_of_le {a : ℝ≥0∞} (n : ℕ) (h : ∀ ε : ℝ≥0∞, ε ≠ 0 → ε ≠ ∞ → a ≤ n * ε) : a = 0 := by
  by_contra ha
  by_cases ht : a = ∞
  · have := h 1 one_ne_zero ENNReal.one_ne_top
    rw [ht, mul_one, top_le_iff] at this
    exact ENNReal.natCast_ne_top n this
  have h1 : a / (n + 1) ≠ 0 := ENNReal.div_ne_zero.2 ⟨ha, by finiteness⟩
  have h2 := h (a / (n + 1)) h1 (ENNReal.div_ne_top ht (by simp))
  have h3 : (n + 1 : ℝ≥0∞) * (a / (n + 1)) = a := ENNReal.mul_div_cancel (by simp) (by finiteness)
  have h4 : (n : ℝ≥0∞) * (a / (n + 1)) < a := by
    conv_rhs => rw [← h3]
    exact ENNReal.mul_lt_mul_left h1 (ENNReal.div_ne_top ht (by simp)) (by exact_mod_cast Nat.lt_succ_self n)
  exact absurd h2 (not_le.2 h4)

variable [BorelSpace X] [TopologicalSpace.PseudoMetrizableSpace X] (h : Stable ν E S r G F) {Y : R → ℝ≥0∞}
include h

theorem Stable.upper (hY : Measurable Y) {f : X → ℝ≥0∞} (hf : Continuous f) {W : ℕ → Z → ℝ≥0∞}
    (hW : ∀ j, AEMeasurable (W j) ν) {V : Set Z} (hV : Secure ν E S r G F V fun j => {z | W j z < f (G j z)})
    (hl : ∀ᵐ z ∂ν.restrict S, limsup (fun j => W j z) atTop ≤ Y (r z)) :
    ∀ᵐ z ∂ν.restrict S, z ∈ V → f (F z) ≤ Y (r z) := by
  refine ae_le_of_rat fun q => null_of_le 3 fun ε hε _ => ?_
  have hYr : AEMeasurable (fun z => Y (r z)) ν := hY.comp_aemeasurable h.read
  obtain ⟨l, hb, h1, h2⟩ := boxes_of_secure (V := fun _ => V) (B := fun _ j => {z | W j z < f (G j z)})
    (fun _ => f ⁻¹' Ioi (q : ℝ≥0∞)) (fun _ => isOpen_Ioi.preimage hf) (hY (measurableSet_Iio (a := (q : ℝ≥0∞)))) 1
    (fun _ _ => hV) ε hε
  have h3 := h.vanish (C := fun j => {z | Y (r z) < q} ∩ {z | (q : ℝ≥0∞) < W j z})
    (fun j => (hYr.nullMeasurableSet_preimage measurableSet_Iio).inter ((hW j).nullMeasurableSet_preimage measurableSet_Ioi))
    (by
      filter_upwards [hl] with z hz
      by_cases hq : Y (r z) < q
      · filter_upwards [eventually_lt_of_limsup_lt (hz.trans_lt hq)] with j hj hn
        exact absurd hn.2 (not_lt.2 hj.le)
      · exact Eventually.of_forall fun j hn => hq hn.1) hε
  have h4 : ν.restrict S (hits l r F) ≤ ε + ε := by
    refine h.hits_le hb ?_
    filter_upwards [h2, h3] with j a b
    refine (measure_mono (?_ : (_ : Set Z) ⊆ _ ∪ _)).trans ((measure_union_le _ _).trans (add_le_add a b))
    intro z hz
    by_cases hn : z ∈ {z | ∃ m < 1, r z ∈ Y ⁻¹' Iio (q : ℝ≥0∞) ∧ G j z ∈ f ⁻¹' Ioi (q : ℝ≥0∞) ∧
        z ∉ {z | W j z < f (G j z)}}
    · obtain ⟨_, _, a1, a2, a3⟩ := hn
      have a4 : (q : ℝ≥0∞) < W j z := lt_of_lt_of_le a2 (not_lt.1 a3)
      exact Or.inr ⟨a1, a4⟩
    · exact Or.inl ⟨hz, hn⟩
  calc _ ≤ ν.restrict S (({z | ∃ m < 1, z ∈ V ∧ r z ∈ Y ⁻¹' Iio (q : ℝ≥0∞) ∧ F z ∈ f ⁻¹' Ioi (q : ℝ≥0∞)} \ hits l r F) ∪
        hits l r F) := by
        refine measure_mono ?_
        rintro z ⟨a, b, c⟩
        by_cases hz : z ∈ hits l r F
        · exact Or.inr hz
        · exact Or.inl ⟨⟨0, one_pos, a, b, c⟩, hz⟩
    _ ≤ ε + (ε + ε) := (measure_union_le _ _).trans (add_le_add h1 h4)
    _ = (3 : ℕ) * ε := by push_cast; ring

theorem Stable.lower (hY : Measurable Y) {f : ℕ → X → ℝ≥0∞} (hf : ∀ m, Continuous (f m)) {W : ℕ → ℕ → Z → ℝ≥0∞}
    (hW : ∀ i j, AEMeasurable (W i j) ν) {V : ℕ → ℕ → Set Z} {Prot : Set Z}
    (hV : ∀ i, ∃ k₁, ∀ k ≥ k₁, ∀ m, Secure ν E S r G F (V m k) fun j => {z | f m (G j z) < W i j z})
    (hE : ∀ᵐ z ∂ν.restrict S, z ∈ Prot → ∃ k₀, ∀ k ≥ k₀, ∃ m, z ∈ V m k)
    (hl : ∀ᵐ z ∂ν.restrict S, Y (r z) ≤ ⨆ i, liminf (fun j => W i j z) atTop) :
    ∀ᵐ z ∂ν.restrict S, z ∈ Prot → Y (r z) ≤ ⨆ (k) (m) (_ : z ∈ V m k), f m (F z) := by
  have : IsFiniteMeasure (ν.restrict S) := isFiniteMeasure_restrict.2 h.fin
  choose k₁ hk₁ using hV
  have hac : ν.restrict S ≪ ν := Measure.restrict_le_self.absolutelyContinuous
  have hYr : AEMeasurable (fun z => Y (r z)) ν := hY.comp_aemeasurable h.read
  have hv (i : ℕ) : AEMeasurable (fun z => liminf (fun j => W i j z) atTop) ν := liminf_aemeasurable (hW i)
  refine ae_le_of_rat fun q => ?_
  -- the numbers of the list with index below n are small, but Y is large
  let N : ℕ → Set Z := fun n => {z | (q : ℝ≥0∞) < Y (r z)} ∩ ⋂ i, ⋂ (_ : i < n), {z | liminf (fun j => W i j z) atTop ≤ q}
  have hNm (n : ℕ) : NullMeasurableSet (N n) (ν.restrict S) :=
    ((hYr.nullMeasurableSet_preimage measurableSet_Ioi).inter (.iInter fun i => .iInter fun _ =>
      (hv i).nullMeasurableSet_preimage measurableSet_Iic)).mono_ac hac
  have hN0 : Tendsto (fun n => ν.restrict S (N n)) atTop (𝓝 0) := by
    have hanti : Antitone N := fun a b hab => inter_subset_inter_right _
      (iInter_mono fun i => iInter_mono' fun hi => ⟨lt_of_lt_of_le hi hab, subset_rfl⟩)
    have h1 := tendsto_measure_iInter_atTop (μ := ν.restrict S) hNm hanti ⟨0, measure_ne_top _ _⟩
    have h2 : ν.restrict S (⋂ n, N n) = 0 := by
      refine measure_mono_null ?_ hl
      intro z hz hn
      simp only [N, mem_iInter, mem_inter_iff, mem_ofPred_eq] at hz
      exact absurd (lt_of_lt_of_le (hz 0).1 hn) (not_lt.2 (iSup_le fun i => (hz (i+1)).2 i (Nat.lt_succ_self i)))
    rwa [h2] at h1
  -- points with codes of all finenesses from K on
  let H : ℕ → Set Z := fun K => {z | (⨆ (k) (m) (_ : z ∈ V m k), f m (F z)) < q ∧ (q : ℝ≥0∞) < Y (r z) ∧ ∀ k ≥ K, ∃ m, z ∈ V m k}
  have hH (K : ℕ) : ν.restrict S (H K) = 0 := by
    refine null_of_le 5 fun ε hε _ => ?_
    obtain ⟨n, hn⟩ := (hN0.eventually (ge_mem_nhds (pos_iff_ne_zero.2 hε))).exists
    let k := max K ((Finset.range n).sup k₁)
    have hkk (i : ℕ) (hi : i < n) : k₁ i ≤ k := (Finset.le_sup (Finset.mem_range.2 hi)).trans (le_max_right _ _)
    let P : ℕ → Set Z := fun M => {z | z ∈ H K ∧ ∃ m < M, z ∈ V m k}
    have hP : ⋃ M, P M = H K := by
      ext z
      simp only [mem_iUnion]
      refine ⟨fun ⟨_, hz⟩ => hz.1, fun hz => ?_⟩
      obtain ⟨m, hm⟩ := hz.2.2 k (le_max_left _ _)
      exact ⟨m + 1, hz, m, Nat.lt_succ_self m, hm⟩
    have hPm : Monotone P := fun a b hab z hz => ⟨hz.1, hz.2.imp fun m hm => ⟨hm.1.trans_le hab, hm.2⟩⟩
    rw [← hP, hPm.measure_iUnion]
    refine iSup_le fun M => ?_
    obtain ⟨l, hb, h1, h2⟩ := boxes_of_secure (V := fun m => V m k)
      (B := fun m j => {z | ∃ i < n, z ∈ {z | f m (G j z) < W i j z}}) (fun m => f m ⁻¹' Iio (q : ℝ≥0∞))
      (fun m => isOpen_Iio.preimage (hf m)) (hY (measurableSet_Ioi (a := (q : ℝ≥0∞)))) M
      (fun m _ => Secure.finite n fun i hi => hk₁ i k (hkk i hi) m) ε hε
    have h3 := h.vanish (C := fun j => ⋃ i, ⋃ (_ : i < n), {z | (q : ℝ≥0∞) < liminf (fun j => W i j z) atTop} ∩
        {z | W i j z < q})
      (fun j => .iUnion fun i => .iUnion fun _ => ((hv i).nullMeasurableSet_preimage measurableSet_Ioi).inter
        ((hW i j).nullMeasurableSet_preimage measurableSet_Iio))
      (Eventually.of_forall fun z => by
        have : ∀ᶠ j in atTop, ∀ i ∈ Finset.range n, (q : ℝ≥0∞) < liminf (fun j => W i j z) atTop → ¬ W i j z < q :=
          (Finset.eventually_all _).2 fun i _ => by
            by_cases hq : (q : ℝ≥0∞) < liminf (fun j => W i j z) atTop
            · filter_upwards [eventually_lt_of_lt_liminf hq] with j hj _ using not_lt.2 hj.le
            · exact Eventually.of_forall fun _ h => absurd h hq
        filter_upwards [this] with j hj hz
        simp only [mem_iUnion] at hz
        obtain ⟨i, hi, a, b⟩ := hz
        exact hj i (Finset.mem_range.2 hi) a b) hε
    have h4 : ν.restrict S (hits l r F) ≤ ε + ((ε + ε) + ε) := by
      refine h.hits_le hb ?_
      filter_upwards [h2, h3, h.outside.eventually (ge_mem_nhds (pos_iff_ne_zero.2 hε))] with j a b c
      refine (measure_mono (?_ : (_ : Set Z) ⊆ _ ∪ (N n ∪ _))).trans ((measure_union_le _ _).trans (add_le_add a
        ((measure_union_le _ _).trans (add_le_add ((h.stage_le j (N n)).trans (add_le_add hn c)) b))))
      intro z hz
      by_cases hg : z ∈ {z | ∃ m < M, r z ∈ Y ⁻¹' Ioi (q : ℝ≥0∞) ∧ G j z ∈ f m ⁻¹' Iio (q : ℝ≥0∞) ∧
          z ∉ {z | ∃ i < n, z ∈ {z | f m (G j z) < W i j z}}}
      · obtain ⟨m, _, a1, a2, a3⟩ := hg
        have a4 (i : ℕ) (hi : i < n) : W i j z < q :=
          (not_lt.1 fun hw => a3 ⟨i, hi, hw⟩).trans_lt a2
        by_cases hs : ∃ i < n, (q : ℝ≥0∞) < liminf (fun j => W i j z) atTop
        · obtain ⟨i, hi, hq⟩ := hs
          exact Or.inr (Or.inr (mem_iUnion₂.2 ⟨i, hi, hq, a4 i hi⟩))
        · push Not at hs
          exact Or.inr (Or.inl ⟨a1, mem_iInter₂.2 hs⟩)
      · exact Or.inl ⟨hz, hg⟩
    calc _ ≤ ν.restrict S (({z | ∃ m < M, z ∈ V m k ∧ r z ∈ Y ⁻¹' Ioi (q : ℝ≥0∞) ∧ F z ∈ f m ⁻¹' Iio (q : ℝ≥0∞)} \
          hits l r F) ∪ hits l r F) := by
          refine measure_mono ?_
          rintro z ⟨a, m, hm, b⟩
          by_cases hz : z ∈ hits l r F
          · exact Or.inr hz
          · exact Or.inl ⟨⟨m, hm, b, a.2.1, (le_iSup₂_of_le k m (le_iSup (fun _ : z ∈ V m k => f m (F z)) b)).trans_lt a.1⟩, hz⟩
      _ ≤ ε + (ε + ((ε + ε) + ε)) := (measure_union_le _ _).trans (add_le_add h1 h4)
      _ = (5 : ℕ) * ε := by push_cast; ring
  have hU : ν.restrict S (⋃ K, H K) = 0 := measure_iUnion_null hH
  refine measure_mono_null (t := {z | ¬ (z ∈ Prot → ∃ k₀, ∀ k ≥ k₀, ∃ m, z ∈ V m k)} ∪ ⋃ K, H K) ?_
    (measure_union_null hE hU)
  rintro z ⟨a, b, c⟩
  by_cases hz : z ∈ Prot → ∃ k₀, ∀ k ≥ k₀, ∃ m, z ∈ V m k
  · obtain ⟨K, hK⟩ := hz a
    exact Or.inr (mem_iUnion.2 ⟨K, b, c, hK⟩)
  · exact Or.inl hz

end CriticalFK.P595
