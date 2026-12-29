import CriticalFK.P574SeenTypical
import CriticalFK.P574Selection
import CriticalFK.P574Facts
import InteractingSLE.Foundations.Measure.Tightness

/-! Joint limits of all readings exist along subsequences. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P574
open I01 S08

/-! ### Uniform concentration of a sequence of observables -/

/-- For every error one compact set serves all indices. -/
def Conc {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X] (P : ℕ → Measure Ω)
    (f : ℕ → Ω → X) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ K, IsCompact K ∧ ∀ n, P n {ω | f n ω ∉ K} ≤ ε

section conc
variable {Ω : Type*} [MeasurableSpace Ω] {P : ℕ → Measure Ω}

lemma conc_compact {X : Type*} [TopologicalSpace X] [CompactSpace X] (f : ℕ → Ω → X) :
    Conc P f := fun ε _ => ⟨univ, isCompact_univ, fun n => by simp⟩

lemma conc_homeo {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    {f : ℕ → Ω → X} (h : Conc P fun n ω => e (f n ω)) : Conc P f := fun ε hε => by
  obtain ⟨K,hK,hKm⟩ := h ε hε
  exact ⟨e ⁻¹' K, e.isCompact_preimage.mpr hK, hKm⟩

lemma conc_prod {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : ℕ → Ω → X}
    {g : ℕ → Ω → Y} (hf : Conc P f) (hg : Conc P g) : Conc P fun n ω => (f n ω, g n ω) := by
  intro ε hε
  have hε2 := ENNReal.half_pos hε.ne'
  obtain ⟨K,hK,hKm⟩ := hf _ hε2
  obtain ⟨L,hL,hLm⟩ := hg _ hε2
  refine ⟨K ×ˢ L, hK.prod hL, fun n => ?_⟩
  have hs : {ω | (f n ω, g n ω) ∉ K ×ˢ L} ⊆ {ω | f n ω ∉ K} ∪ {ω | g n ω ∉ L} := by
    intro ω hω
    by_contra hc
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hc
    exact hω hc
  exact (measure_mono hs).trans ((measure_union_le _ _).trans
    ((add_le_add (hKm n) (hLm n)).trans (ENNReal.add_halves ε).le))

lemma conc_pi {ι : Type*} [Countable ι] {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    {f : ℕ → Ω → ∀ i, X i} (h : ∀ i, Conc P fun n ω => f n ω i) : Conc P f := by
  intro ε hε
  obtain ⟨δ,hδ,hδs⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ι
  choose K hK hKm using fun i => h i (δ i) (hδ i)
  refine ⟨univ.pi K, isCompact_univ_pi hK, fun n => ?_⟩
  have hs : {ω | f n ω ∉ univ.pi K} = ⋃ i, {ω | f n ω i ∉ K i} := by
    ext ω; simp
  rw [hs]
  exact (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum fun i => hKm i n).trans hδs.le)

lemma conc_cuts {f : ℕ → Ω → VectorPath} (h : ∀ κ, Conc P fun n ω => cut κ (f n ω)) :
    Conc P f := by
  intro ε hε
  obtain ⟨δ,hδ,hδs⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ℕ
  choose K hK hKm using fun i => h i (δ i) (hδ i)
  refine ⟨_, compact_of_cuts K hK, fun n => ?_⟩
  have hs : {ω | f n ω ∉ {x : VectorPath | ∀ κ, cut κ x ∈ K κ}} =
      ⋃ i, {ω | cut i (f n ω) ∉ K i} := by
    ext ω; simp
  rw [hs]
  exact (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum fun i => hKm i n).trans hδs.le)

/-- It is enough to have one compact set for all large indices. -/
lemma conc_eventually [∀ n, IsFiniteMeasure (P n)] {f : ℕ → Ω → VectorPath}
    (hf : ∀ n, Measurable (f n)) (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K, IsCompact K ∧
      ∀ᶠ n in atTop, P n {ω | f n ω ∉ K} ≤ ε) : Conc P f := by
  intro ε hε
  obtain ⟨K,hK,hKm⟩ := h ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp hKm
  have hone : ∀ n, ∃ C, IsCompact C ∧ P n {ω | f n ω ∉ C} ≤ ε := fun n => by
    obtain ⟨C,hC,hc⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (path_tight ((P n).map (f n))) ε hε
    exact ⟨C,hC,(Measure.le_map_apply (hf n).aemeasurable _).trans (hc _ rfl)⟩
  choose C hC hCm using hone
  refine ⟨K ∪ ⋃ n ∈ Finset.range N, C n,
    hK.union ((Finset.range N).isCompact_biUnion fun n _ => hC n), fun n => ?_⟩
  by_cases hn : N ≤ n
  · exact (measure_mono fun ω (hω : f n ω ∉ _) (h : f n ω ∈ K) => hω (Or.inl h)).trans (hN n hn)
  · refine (measure_mono fun ω (hω : f n ω ∉ _) (h : f n ω ∈ C n) => hω (Or.inr ?_)).trans (hCm n)
    exact mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr (not_le.mp hn))) h

end conc

/-! ### Windows of the helper records -/

abbrev zeroPath : VectorPath := GMCTilings.stepPath 1 (fun _ => 0)

lemma step_zero (t₀ : ℝ≥0) : (GMCTilings.stepPath t₀ (fun _ => 0) : VectorPath) = zeroPath := by
  refine path_ext fun t => ?_
  simp only [GMCTilings.stepPath]
  split_ifs <;> rfl

lemma cut_zero (κ : ℕ) : cut κ zeroPath = zeroPath := by
  refine path_ext fun t => ?_
  have : zeroPath t = 0 := by simp only [zeroPath, GMCTilings.stepPath]; split_ifs <;> rfl
  rw [cut_apply, this, smul_zero]

lemma path_walk (q : HelperRun) (tail : List RawMove) (t : ℤ) (a : Fin 2) :
    q.path tail t a = walk (q.increment tail) t.toNat a := rfl

lemma window_forward (q : HelperRun) (tail : List RawMove) {r : ℝ} (hr : 0 ≤ r) (P : ℝ) (j : ℕ) :
    (S20.observeTangent (q.path tail) 0 r P).windows j true =
      win r P (lowAt j r) (q.increment tail) := by
  have hw : 0 ≤ S20.windowInner j * r := by unfold S20.windowInner; positivity
  have hfl : ⌊S20.windowInner j * r⌋ = (lowAt j r : ℤ) := (Int.natCast_floor_eq_floor hw).symm
  simp only [S20.observeTangent, win, S20.directionSign, ite_true, one_mul, zero_add, hfl,
    path_walk]
  rfl

lemma window_backward (q : HelperRun) (tail : List RawMove) {r : ℝ} (hr : 0 ≤ r) (P : ℝ) (j : ℕ) :
    (S20.observeTangent (q.path tail) 0 r P).windows j false = zeroPath := by
  have hw : 0 ≤ S20.windowInner j * r := by unfold S20.windowInner; positivity
  have hfl : 0 ≤ ⌊S20.windowInner j * r⌋ := Int.floor_nonneg.mpr hw
  rw [← step_zero (Real.toNNReal (1 / r))]
  simp only [S20.observeTangent]
  congr 1
  funext k
  have h1 : ∀ m : ℤ, 0 ≤ m → (0 + S20.directionSign false * m).toNat = 0 := fun m hm => by
    simp [S20.directionSign, hm]
  simp only [path_walk, h1 _ hfl, h1 _ (add_nonneg hfl (Int.natCast_nonneg k)), sub_self]
  ext a
  simp

lemma record_cases {d : ℕ} (z : HelperSample) (t : Fin d → ℤ) (r P : ℝ) (a : Fin d)
    (coordinate : Fin 2) (past : Bool) (k : ℕ) :
    (helperReading z t r P a coordinate past k).record = S20.zeroTangent ∨
    ∃ q, chargeAt z t r a coordinate past k = some q ∧
      (helperReading z t r P a coordinate past k).record =
        S20.observeTangent (q.run.path q.tail) 0 r P := by
  unfold helperReading
  dsimp only
  split
  · exact Or.inl rfl
  · cases h : chargeAt z t r a coordinate past k with
    | none => exact Or.inl rfl
    | some q => exact Or.inr ⟨q,rfl,rfl⟩

section main
variable {c : S20.ScaleParameters} {buffers : S19.Buffers} {s : ℕ → S20.LargeParameters}
  {interval : ℕ → ℕ}

lemma typical_prob (hs : S20.AdmissibleSequence c s) (hl : LiftFacts c buffers s interval) :
    ∀ᶠ n in atTop,
      IsProbabilityMeasure (S20.typicalLaw c (helperExperiment c buffers s interval) n) := by
  obtain ⟨c₀,-,h⟩ := lifted_bound hs hl
  obtain ⟨-,hlog⟩ := log_ratio hs
  have hl0 : 0 < Real.log c.shellRatio := (Real.log_pos (by norm_num)).trans_le hlog
  have hc₁0 : 0 < (c.bMinus - c.aPlus) / Real.log c.shellRatio :=
    div_pos (sub_pos.mpr hs.1.2.2.1) hl0
  have hN : Tendsto (fun n => (c.bMinus - c.aPlus) / Real.log c.shellRatio * ((s n).N : ℝ))
      atTop atTop := (tendsto_natCast_atTop_atTop.comp hs.2.2.2.1).const_mul_atTop hc₁0
  filter_upwards [h, hN.eventually_gt_atTop 1] with n h1 h2
  have h3 := levels_lower c (s n)
  have h4 : (0:ℝ) < (S20.logLevels c (s n)).card := by linarith
  have h5 : (S20.logLevels c (s n)).Nonempty := Finset.card_pos.mp (by exact_mod_cast h4)
  have := h1.2.1
  have := P395.uniformOn_prob h5
  unfold S20.typicalLaw
  change IsProbabilityMeasure ((S20.liftedLaw c _ n).prod
    (S20.uniformOn (S20.logLevels c (s n))))
  infer_instance

/-- The windows of the helper records concentrate on compact sets. -/
lemma helper_conc (hs : S20.AdmissibleSequence c s) (hl : LiftFacts c buffers s interval)
    {C : ℝ≥0∞} (hC : C < ∞) {p₀ : ℕ} (hF : Fresh C p₀) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hP : ∀ n, IsProbabilityMeasure (S20.typicalLaw c (helperExperiment c buffers s interval) (φ n)))
    (h : ℤ) (a : Fin c.moment) (coordinate : Fin 2) (past : Bool) (k : Fin (2 * c.moment))
    (j : ℕ) (b : Bool) :
    Conc (fun n => S20.typicalLaw c (helperExperiment c buffers s interval) (φ n))
      (fun n x => (((passageReading c (s (φ n)) x h a).aperture coordinate past).helper k).record.windows
        j b) := by
  refine conc_cuts fun κ => conc_eventually (fun n => measurable_of_countable _) fun ε hε => ?_
  by_cases hε' : ε = ∞
  · exact ⟨∅, isCompact_empty, Eventually.of_forall fun n => hε' ▸ le_top⟩
  have hε0 : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε'
  obtain ⟨L,hL,hLm⟩ := seen_typical hs hl hC hF a coordinate past k h j κ hε0
  rw [ENNReal.ofReal_toReal hε'] at hLm
  refine ⟨L ∪ {zeroPath}, hL.union isCompact_singleton, ?_⟩
  filter_upwards [hφ.tendsto_atTop.eventually hLm] with n hn
  refine (measure_mono fun x hx => ?_).trans hn
  have hr : 0 ≤ unitAt c (s (φ n)) h x.2 :=
    mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
  have hrec : (((passageReading c (s (φ n)) x h a).aperture coordinate past).helper k).record =
      (helperReading x.1.1 x.1.2 (unitAt c (s (φ n)) h x.2) (perAt (unitAt c (s (φ n)) h x.2)) a
        coordinate past k).record := rfl
  simp only [mem_ofPred_eq, hrec, mem_union, mem_singleton_iff, not_or] at hx
  rcases record_cases x.1.1 x.1.2 (unitAt c (s (φ n)) h x.2) (perAt (unitAt c (s (φ n)) h x.2)) a
    coordinate past k with h0 | ⟨q,hq,h0⟩
  · rw [h0] at hx
    exact absurd (cut_zero κ) hx.2
  · rw [h0] at hx
    cases b with
    | false =>
      rw [window_backward _ _ hr] at hx
      exact absurd (cut_zero κ) hx.2
    | true =>
      rw [window_forward _ _ hr] at hx
      exact ⟨q,hq,hx.1⟩

/-- A weak limit of laws on the path space gives concentration. -/
lemma conc_of_weak {Ω : Type*} [MeasurableSpace Ω] {P : ℕ → Measure Ω}
    (hP : ∀ n, IsProbabilityMeasure (P n)) {f : ℕ → Ω → VectorPath} (hf : ∀ n, Measurable (f n))
    {ν : Measure VectorPath} (hν : IsProbabilityMeasure ν)
    (h : S03.WeakLimit (fun n => (P n).map (f n)) ν) : Conc P f := by
  have hPm : ∀ n, IsProbabilityMeasure ((P n).map (f n)) := fun n =>
    (Measure.isProbabilityMeasure_map_iff (hf n).aemeasurable).2 (hP n)
  let G : ℕ → ProbabilityMeasure VectorPath := fun n => ⟨_,hPm n⟩
  let ν' : ProbabilityMeasure VectorPath := ⟨ν,hν⟩
  have ht : Tendsto G cofinite (𝓝 ν') := by
    rw [Nat.cofinite_eq_atTop, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    exact h.2.2
  have hT := tight_of_tendsto' G ν' ht (fun n => path_tight _) (path_tight _)
  intro ε hε
  obtain ⟨K,hK,hKm⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hT ε hε
  exact ⟨K,hK,fun n => (Measure.le_map_apply (hf n).aemeasurable _).trans (hKm _ ⟨n,rfl⟩)⟩

lemma tangent_conc {Ω : Type*} [MeasurableSpace Ω] {P : ℕ → Measure Ω}
    {f : ℕ → Ω → S20.TangentRecord} (h : ∀ j b, Conc P fun n ω => (f n ω).windows j b) :
    Conc P f :=
  conc_homeo tangentHomeo (conc_prod (f := fun n ω => (f n ω).windows)
    (conc_pi fun j => conc_pi fun b => h j b) (conc_compact _))

lemma array_conc {Ω : Type*} [MeasurableSpace Ω] {P : ℕ → Measure Ω} {d : ℕ}
    {f : ℕ → Ω → PassageArray d}
    (h1 : ∀ h a j b, Conc P fun n ω => (f n ω h a).main.windows j b)
    (h2 : ∀ h a i past k j b, Conc P fun n ω =>
      (((f n ω h a).aperture i past).helper k).record.windows j b) : Conc P f := by
  refine conc_pi fun h => conc_pi fun a => conc_homeo (baseHomeo d) ?_
  refine conc_prod (f := fun n ω => (f n ω h a).main) (tangent_conc (h1 h a))
    (conc_pi fun i => conc_pi fun past => conc_homeo (apertureHomeo d) ?_)
  have hk : CompactSpace S20.TransferKind := Finite.compactSpace
  refine conc_prod (f := fun n ω => ((f n ω h a).aperture i past).kind) (conc_compact _) ?_
  refine conc_prod (f := fun n ω => ((f n ω h a).aperture i past).crossing) (conc_compact _) ?_
  refine conc_prod (f := fun n ω => ((f n ω h a).aperture i past).margin) (conc_compact _)
    (conc_pi fun k => conc_homeo helperHomeo ?_)
  exact conc_prod (f := fun n ω => (((f n ω h a).aperture i past).helper k).record)
    (tangent_conc (h2 h a i past k)) (conc_compact _)

lemma main_law (n : ℕ) :
    (passageArrayLaw c buffers s interval n).map (fun x h a => (x h a).main) =
      mainShiftLaw c buffers s interval n := by
  have hm : Measurable (fun (x : PassageArray c.moment) h a => (x h a).main) :=
    continuous_mainArray.measurable
  unfold passageArrayLaw mainShiftLaw
  rw [Measure.map_map hm (measurable_of_countable _), ← typical_marginal HelperLiftMarginal_of,
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  congr 1
  funext x h a
  simp only [Function.comp_apply, S20.shiftedTangentReading, S20.tangentReading,
    passageReading, observe_labelPath]
  rfl

end main

theorem PassageExtractionExists_of (h2 : CriticalFK.I01.U10_3_helpers_actual)
    (h3 : CriticalFK.I01.MainTangentExtractionExists) :
    CriticalFK.I01.PassageExtractionExists := by
  intro c buffers s interval _ hs hf φ hφ
  obtain ⟨C,p₀,hC,h2⟩ := h2
  have hF : Fresh C p₀ := fun d p t u hp k => (h2 d p t u hp k).2.2
  have hl : LiftFacts c buffers s interval := liftFacts c buffers s interval hs hf
  obtain ⟨ψ₀,μ,hψ₀,hμ⟩ := h3 c buffers s interval hs hf φ hφ
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((hφ.comp hψ₀).tendsto_atTop.eventually (typical_prob hs hl))
  set φ₁ : ℕ → ℕ := fun n => φ (ψ₀ (n + N)) with hφ₁
  have hφ₁m : StrictMono φ₁ := fun a b hab => hφ (hψ₀ (Nat.add_lt_add_right hab N))
  let P : ℕ → Measure ((HelperSample × (Fin c.moment → ℤ)) × ℤ) := fun n =>
    S20.typicalLaw c (helperExperiment c buffers s interval) (φ₁ n)
  have hP : ∀ n, IsProbabilityMeasure (P n) := fun n => hN (n+N) (Nat.le_add_left _ _)
  let f : ℕ → ((HelperSample × (Fin c.moment → ℤ)) × ℤ) → PassageArray c.moment := fun n =>
    passageReading c (s (φ₁ n))
  have hfm : ∀ n, Measurable (f n) := fun n => measurable_of_countable _
  have hconc : Conc P f := by
    refine array_conc (fun h a j b => ?_) fun h a i past k j b =>
      helper_conc hs hl hC hF hφ₁m hP h a i past k j b
    -- the windows of the main path converge
    let g : MainTangentArray c.moment → VectorPath := fun w => (w h a).windows j b
    have hg : Continuous g := (continuous_apply b).comp ((continuous_apply j).comp
      (continuous_fst.comp (tangentHomeo.continuous.comp
        ((continuous_apply a).comp (continuous_apply h)))))
    have hμP : IsProbabilityMeasure μ := hμ.2.1
    refine conc_of_weak hP (fun n => measurable_of_countable _) (ν := μ.map g)
      ((Measure.isProbabilityMeasure_map_iff hg.measurable.aemeasurable).2 hμP) ?_
    have hw := weak_map hμ.2.2 hg
    have he : ∀ n, (P n).map (fun ω => (f n ω h a).main.windows j b) =
        (mainShiftLaw c buffers s interval ((φ ∘ ψ₀) (n+N))).map g := by
      intro n
      rw [← main_law, Measure.map_map hg.measurable continuous_mainArray.measurable]
      unfold passageArrayLaw
      rw [Measure.map_map (hg.comp continuous_mainArray).measurable (measurable_of_countable _)]
      rfl
    simp_rw [he]
    exact ⟨fun n => hw.1 (n+N), hw.2.1, fun F => (hw.2.2 F).comp (tendsto_add_atTop_nat N)⟩
  have hPm : ∀ n, IsProbabilityMeasure ((P n).map (f n)) := fun n =>
    (Measure.isProbabilityMeasure_map_iff (hfm n).aemeasurable).2 (hP n)
  let G : ℕ → ProbabilityMeasure (PassageArray c.moment) := fun n => ⟨_,hPm n⟩
  have hT : IsTightMeasureSet (range fun n => (G n : Measure (PassageArray c.moment))) := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨K,hK,hKm⟩ := hconc ε hε
    refine ⟨K,hK,?_⟩
    rintro _ ⟨n,rfl⟩
    change (P n).map (f n) Kᶜ ≤ ε
    rw [Measure.map_apply (hfm n) hK.measurableSet.compl]
    exact hKm n
  obtain ⟨ν,ψ₁,hψ₁,hlim⟩ := InteractingSLE.Prokhorov.exists_subseq_tendsto_of_isTightMeasureSet G hT
  refine ⟨fun n => ψ₀ (ψ₁ n + N), (ν : Measure (PassageArray c.moment)),
    fun a b hab => hψ₀ (Nat.add_lt_add_right (hψ₁ hab) N), ?_, ν.2, ?_⟩
  · exact fun a b hab => hφ (hψ₀ (Nat.add_lt_add_right (hψ₁ hab) N))
  · rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at hlim
    exact ⟨fun n => (inferInstance : IsFiniteMeasure ((P (ψ₁ n)).map (f (ψ₁ n)))),
      inferInstance, hlim⟩

end CriticalFK.P574
