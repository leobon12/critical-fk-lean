import CriticalFK.P704Bare
import CriticalFK.P704Gauge

/-! P704. The profiles in the chart of the marks are readable by the bare maps, if the uniformized maps are near the limit in
probability and the values in the chart `sphere` converge (`profiles_read`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P704
open I01

variable {Ω : Type} [MeasurableSpace Ω]

private def φ (a : ℝ≥0∞) : ℝ := (ENNReal.orderIsoUnitIntervalBirational a : ℝ)

private theorem φ_cont : Continuous φ :=
  continuous_subtype_val.comp ENNReal.orderIsoUnitIntervalBirational.continuous
private theorem φ_mono : Monotone φ := fun _ _ h => ENNReal.orderIsoUnitIntervalBirational.monotone h

private theorem vanish' {O : Type} [MeasurableSpace O] (μ : Measure O) [IsFiniteMeasure μ] {S : ℕ → Set O}
    (hm : ∀ j, MeasurableSet (S j)) (h : ∀ᵐ ω ∂μ, ∀ᶠ j in atTop, ω ∉ S j) : Tendsto (fun j => μ (S j)) atTop (𝓝 0) := by
  have := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := μ) (A := (∅ : Set O)) atTop .empty hm
    (h.mono fun ω hω => hω.mono fun j hj => by simp [hj])
  simpa using this

private theorem of_Ioi' {O : Type} (m : MeasurableSpace O) {f : O → ℝ} (h : ∀ c, MeasurableSet[m] (f ⁻¹' Ioi c)) :
    Measurable[m] f := measurable_of_Ioi h

private theorem φ_back {O : Type} (m : MeasurableSpace O) {f : O → ℝ≥0∞} (h : Measurable[m] fun o => φ (f o)) :
    Measurable[m] f := by
  have h1 : Measurable[m] fun o => ENNReal.orderIsoUnitIntervalBirational (f o) := h.subtype_mk
  have := ENNReal.orderIsoUnitIntervalBirational.symm.continuous.measurable.comp h1
  simpa [Function.comp_def] using this

/-- A limit in probability of functions of the bare maps is readable. -/
private theorem near_read {x : RawSurfaceData Ω} [IsProbabilityMeasure x.primary.law] {V : Ω → ℝ≥0∞} (hV : Measurable V)
    (h : ∀ ε : ℝ, 0 < ε → ∃ r : ℕ → Bare → ℝ≥0∞, (∀ j, Measurable (r j)) ∧
      ∀ᶠ j in atTop, x.primary.law {ω | ε ≤ |φ (V ω) - φ (r j (bare x j ω))|} ≤ ENNReal.ofReal ε) :
    Measurable[readSpace x] V := by
  have hW : Measurable fun ω => φ (V ω) := φ_cont.measurable.comp hV
  refine φ_back _ (of_Ioi' _ fun c => ⟨(hW measurableSet_Ioi).nullMeasurableSet, fun ε hε => ?_⟩)
  have hslab : Tendsto (fun n : ℕ => x.primary.law ((fun ω => φ (V ω)) ⁻¹' Ioc c (c + 1 / ((n : ℝ) + 1)))) atTop (𝓝 0) :=
    vanish' _ (fun n => hW measurableSet_Ioc) (Eventually.of_forall fun ω => by
      by_cases hw : c < φ (V ω)
      · have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds (sub_pos.2 hw))
        exact ht.mono fun n hn hm => by have := hm.2; linarith
      · exact Eventually.of_forall fun n hm => hw hm.1)
  obtain ⟨n, hn⟩ := (hslab.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 (half_pos hε)))).exists
  have hd : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  set d : ℝ := 1 / ((n : ℝ) + 1)
  obtain ⟨r, hr, hj⟩ := h (min (ε / 2) (d / 2)) (lt_min (half_pos hε) (half_pos hd))
  filter_upwards [hj] with j hj
  refine ⟨r j ⁻¹' (φ ⁻¹' Ioi (c + d / 2)), hr j (φ_cont.measurable measurableSet_Ioi), ?_⟩
  have hs : symmDiff ((fun ω => φ (V ω)) ⁻¹' Ioi c) (bare x j ⁻¹' (r j ⁻¹' (φ ⁻¹' Ioi (c + d / 2)))) ⊆
      ((fun ω => φ (V ω)) ⁻¹' Ioc c (c + d)) ∪ {ω | min (ε / 2) (d / 2) ≤ |φ (V ω) - φ (r j (bare x j ω))|} := by
    intro ω hω
    simp only [Set.mem_symmDiff, mem_preimage, mem_Ioi, not_lt] at hω
    simp only [mem_union, mem_preimage, mem_Ioc, mem_ofPred_eq]
    rcases hω with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · by_cases h3 : φ (V ω) ≤ c + d
      · exact Or.inl ⟨h1, h3⟩
      · exact Or.inr ((min_le_right _ _).trans (le_trans (by linarith) (le_abs_self _)))
    · exact Or.inr ((min_le_right _ _).trans (le_trans (by linarith) (neg_le_abs _)))
  refine (measure_mono hs).trans ((measure_union_le _ _).trans ((add_le_add hn.le (hj.trans
    (ENNReal.ofReal_le_ofReal (min_le_left _ _)))).trans ?_))
  rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

private theorem low {u : ℕ → ℝ≥0∞} {t : ℝ} (h : t < φ (liminf u atTop)) : ∀ᶠ j in atTop, t < φ (u j) := by
  rw [liminf_eq_iSup_iInf_of_nat] at h
  have hm : Monotone fun n => ⨅ i, ⨅ _ : n ≤ i, u i := fun a b hab =>
    le_iInf₂ fun i hi => iInf₂_le i (hab.trans hi)
  obtain ⟨n, hn⟩ := (((φ_cont.tendsto _).comp (tendsto_atTop_iSup hm)).eventually (lt_mem_nhds h)).exists
  exact (eventually_ge_atTop n).mono fun j hj => lt_of_lt_of_le hn (φ_mono (iInf₂_le j hj))

private theorem high {u : ℕ → ℝ≥0∞} {t : ℝ} (h : φ (limsup u atTop) < t) : ∀ᶠ j in atTop, φ (u j) < t := by
  rw [limsup_eq_iInf_iSup_of_nat] at h
  have hm : Antitone fun n => ⨆ i, ⨆ _ : n ≤ i, u i := fun a b hab =>
    iSup₂_le fun i hi => le_iSup₂_of_le i (hab.trans hi) le_rfl
  obtain ⟨n, hn⟩ := (((φ_cont.tendsto _).comp (tendsto_atTop_iInf hm)).eventually (gt_mem_nhds h)).exists
  exact (eventually_ge_atTop n).mono fun j hj => lt_of_le_of_lt (φ_mono (le_iSup₂_of_le j hj le_rfl)) hn

private theorem sup_measurable' {O : Type} (m : MeasurableSpace O) {f k : O → ℕ → ℕ → ℝ≥0∞}
    (hf : ∀ a q, Measurable[m] fun o => f o a q) (hk : ∀ a q, Measurable[m] fun o => k o a q) :
    Measurable[m] fun o => (fun a q => ((f o a q,f o a q),(k o a q,k o a q)) : SurfaceProfiles) :=
  Measurable.of_eval fun a => Measurable.of_eval fun q => ((hf a q).prodMk (hf a q)).prodMk ((hk a q).prodMk (hk a q))

/-- Values W with buffers, and values r of the bare map which are squeezed between W with neighbouring buffers. -/
theorem squeeze_read {x : RawSurfaceData Ω} [IsProbabilityMeasure x.primary.law] {W : ℕ → ℕ → Ω → ℝ≥0∞}
    (hW : ∀ j k, Measurable (W j k)) (hm : ∀ j ω, Monotone fun k => W j k ω) {r : ℕ → ℕ → Bare → ℝ≥0∞}
    (hr : ∀ j k, Measurable (r j k))
    (hc : ∀ᵐ ω ∂x.primary.law, ∀ k, ∃ m, limsup (fun j => W j k ω) atTop ≤ liminf (fun j => W j m ω) atTop)
    (hn : ∀ k, Tendsto (fun j => x.primary.law
      {ω | ¬ (r j (k + 1) (bare x j ω) ≤ W j (k + 2) ω ∧ W j k ω ≤ r j (k + 1) (bare x j ω))}) atTop (𝓝 0)) :
    Measurable[readSpace x] fun ω => ⨆ k, liminf (fun j => W j k ω) atTop := by
  let L (k : ℕ) (ω : Ω) := liminf (fun j => W j k ω) atTop
  let P (ω : Ω) := ⨆ k, L k ω
  have hL (k : ℕ) : Measurable (L k) := Measurable.liminf fun j => hW j k
  have hP : Measurable P := Measurable.iSup hL
  have hφ {f : Ω → ℝ≥0∞} (hf : Measurable f) : Measurable fun ω => φ (f ω) := φ_cont.measurable.comp hf
  refine near_read hP fun ε hε => ?_
  have h3 : 0 < ENNReal.ofReal (ε / 3) := ENNReal.ofReal_pos.2 (by positivity)
  have hk := vanish' x.primary.law (S := fun k => {ω | φ (L k ω) ≤ φ (P ω) - ε})
    (fun k => measurableSet_le (hφ (hL k)) ((hφ hP).sub_const _)) (Eventually.of_forall fun ω => by
      have hmL : Monotone fun k => L k ω := fun a b hab => liminf_le_liminf (Eventually.of_forall fun j => hm j ω hab)
      have := ((φ_cont.tendsto _).comp (tendsto_atTop_iSup hmL)).eventually (lt_mem_nhds (sub_lt_self (φ (P ω)) hε))
      exact this.mono fun k h1 h2 => absurd h1 (not_lt.2 h2))
  obtain ⟨k, hk⟩ := (hk.eventually (gt_mem_nhds h3)).exists
  have hS := vanish' x.primary.law
    (S := fun j => {ω | φ (P ω) - ε < φ (L k ω)} ∩ {ω | φ (W j k ω) ≤ φ (P ω) - ε} ∪ {ω | φ (P ω) + ε ≤ φ (W j (k + 2) ω)})
    (fun j => ((measurableSet_lt ((hφ hP).sub_const _) (hφ (hL k))).inter
      (measurableSet_le (hφ (hW j k)) ((hφ hP).sub_const _))).union
      (measurableSet_le ((hφ hP).add_const _) (hφ (hW j _)))) (hc.mono fun ω h => by
      obtain ⟨m, h⟩ := h (k + 2)
      have h1 := high (t := φ (P ω) + ε) (lt_of_le_of_lt (φ_mono (h.trans (le_iSup (fun k => L k ω) m))) (by linarith))
      by_cases h0 : φ (P ω) - ε < φ (L k ω)
      · filter_upwards [h1, low h0] with j a b
        rintro (c | c)
        · exact absurd b (not_lt.2 c.2)
        · exact absurd a (not_lt.2 c)
      · filter_upwards [h1] with j a
        rintro (c | c)
        · exact h0 c.1
        · exact absurd a (not_lt.2 c))
  refine ⟨fun j => r j (k + 1), fun j => hr j _, ?_⟩
  filter_upwards [hS.eventually (gt_mem_nhds h3), (hn k).eventually (gt_mem_nhds h3)] with j h1 h2
  have hs : {ω | ε ≤ |φ (P ω) - φ (r j (k + 1) (bare x j ω))|} ⊆ {ω | φ (L k ω) ≤ φ (P ω) - ε} ∪
      (({ω | φ (P ω) - ε < φ (L k ω)} ∩ {ω | φ (W j k ω) ≤ φ (P ω) - ε} ∪ {ω | φ (P ω) + ε ≤ φ (W j (k + 2) ω)}) ∪
      {ω | ¬ (r j (k + 1) (bare x j ω) ≤ W j (k + 2) ω ∧ W j k ω ≤ r j (k + 1) (bare x j ω))}) := by
    intro ω hω
    by_contra hcon
    simp only [mem_union, mem_inter_iff, mem_ofPred_eq, not_or] at hcon
    obtain ⟨a, ⟨b, c⟩, h⟩ := hcon
    obtain ⟨d, e⟩ := not_not.1 h
    have a := not_le.1 a
    have b := not_le.1 fun h => b ⟨a, h⟩
    have c := not_le.1 c
    have d := φ_mono d
    have e := φ_mono e
    have key : |φ (P ω) - φ (r j (k + 1) (bare x j ω))| < ε := abs_lt.2 ⟨by linarith, by linarith⟩
    exact absurd hω (not_le.2 key)
  refine (measure_mono hs).trans ((measure_union_le _ _).trans ((add_le_add hk.le ((measure_union_le _ _).trans
    (add_le_add h1.le h2.le))).trans (le_of_eq ?_)))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

/-! The profiles. -/

/-- The uniformized finite maps, moved to the chart of the marks, are near the identity in probability. -/
def MarksNear (x : RawSurfaceData Ω) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun j => x.primary.law {ω | ∃ z, ε < dist (surfaceMap .marks x ω j z) z}) atTop (𝓝 0)

theorem region_near {A : ST1.Sphere → ST1.Sphere} {a b : ℝ} (h : ∀ z, dist (A z) z ≤ b - a) (r : RegionCode) :
    MapsTo A (region r a) (region r b) := by
  intro z hz
  obtain ⟨v, hv, hz⟩ := mem_iUnion₂.1 hz
  have hz' : dist z (rationalCenter v) < v.2.2 + a := hz
  refine mem_iUnion₂.2 ⟨v, hv, ?_⟩
  change dist (A z) (rationalCenter v) < v.2.2 + b
  linarith [dist_triangle (A z) z (rationalCenter v), h z]

theorem fits_near {A : ST1.Sphere → ST1.Sphere} {a b : ℝ} (h : ∀ z, dist (A z) z ≤ b - a) (c : TestCode) : Fits A c a c b :=
  ⟨List.forall₂_same.2 fun _ _ => region_near h _, region_near h _,
    List.forall₂_same.2 fun _ _ => ⟨rfl, rfl, region_near h _⟩⟩

private theorem gap_pos (k : ℕ) : (0 : ℝ) < 1 / ((k : ℝ) + 1) - 1 / (((k + 1 : ℕ) : ℝ) + 1) := by
  have : (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) < 1 / ((k : ℝ) + 1) := by
    apply one_div_lt_one_div_of_lt <;> push_cast <;> linarith [Nat.cast_nonneg (α := ℝ) k]
  linarith

theorem passage_fits (x : ℕ → Σ k : ℕ, FiniteSample k) (T : ℕ → ℝ) {q r k m : ℕ} {B : ST1.Sphere ≃ₜ ST1.Sphere}
    {g g' : ℕ → C(ST1.Sphere,ST1.Sphere)} {j : ℕ} (hg : ∀ z, g' j z = B (g j z))
    (h : Fits B (testCode q) (1 / ((k : ℝ) + 1)) (testCode r) (1 / ((m : ℝ) + 1))) :
    (placedPassage x g' T).value j r m ≤ (placedPassage x g T).value j q k := by
  refine le_iInf fun w => ?_
  refine iInf_le_of_le (⟨w.1, w.2.1, ?_⟩ : (placedPassage x g' T).test j r m) le_rfl
  have := fits_reads B h (p := fun t => g j (walkPoint (x j).2 w.1 t)) w.2.2
  simpa only [tests_slack, hg] using this

theorem length_fits (T : ℕ → ℝ) {q r k m : ℕ} {B : ST1.Sphere → ST1.Sphere} {g g' : ℕ → C(ST1.Sphere,ST1.Sphere)} {j : ℕ}
    (hg : ∀ z, g' j z = B (g j z))
    (h : Fits B (testCode q) (1 / ((k : ℝ) + 1)) (testCode r) (1 / ((m : ℝ) + 1))) :
    (placedLength g' T).value j r m ≤ (placedLength g T).value j q k := by
  refine P30.extremalLength_anti _ fun γ hγ => ?_
  have := fits_accepts h (p := S12.curveRead ((g j).comp γ)) hγ
  have e : (fun t => B (S12.curveRead ((g j).comp γ) t)) = S12.curveRead ((g' j).comp γ) := by
    funext t
    unfold S12.curveRead
    split_ifs <;> simp [hg]
  rwa [e] at this

/-- Tests moved by the change of chart are squeezed by tests of the list, whose values converge. -/
theorem buffers_close (x : RawSurfaceData Ω) (T : CostUnits) {ω : Ω} {v : StageValues}
    (h : Tendsto (fun j => surfaceValues .sphere x T j ω) atTop (𝓝 v)) (a q k : ℕ) : ∃ m,
    limsup (fun j => (surfaceValues .marks x T j ω a q k).1) atTop ≤ liminf (fun j => (surfaceValues .marks x T j ω a q m).1) atTop ∧
    limsup (fun j => (surfaceValues .marks x T j ω a q k).2) atTop ≤ liminf (fun j => (surfaceValues .marks x T j ω a q m).2) atTop := by
  let A := S16.prescribedNormalization (x.sphere ω).1.2
  have hA (j : ℕ) (z : ST1.Sphere) : surfaceMap .marks x ω j z = A (surfaceMap .sphere x ω j z) := by
    simp [surfaceMap, stageMap, gaugeMap, A]
  have hA' (j : ℕ) (z : ST1.Sphere) : surfaceMap .sphere x ω j z = A.symm (surfaceMap .marks x ω j z) := by rw [hA]; simp
  obtain ⟨d, h1, h2⟩ := fits_between A (testCode q) (a := 1 / (((k + 1 : ℕ) : ℝ) + 1)) (b := 1 / ((k : ℝ) + 1)) (by
    linarith [gap_pos k])
  have e : testCode (Encodable.encode d) = d := by simp [testCode]
  obtain ⟨m, hm⟩ := h2.exists
  have h1' : Fits A.symm (testCode q) (1 / (((k + 1 : ℕ) : ℝ) + 1)) (testCode (Encodable.encode d)) (1 / ((m : ℝ) + 1)) := by
    rw [e]
    have hk : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
    exact ⟨h1.1.imp fun _ _ h => h.mono_right (region_mono _ hk), h1.2.1.mono_right (region_mono _ hk),
      h1.2.2.imp fun _ _ h => ⟨h.1, h.2.1, h.2.2.mono_right (region_mono _ hk)⟩⟩
  rw [← e] at hm
  have hv := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h a) (Encodable.encode d)) m
  have l1 := (continuous_fst.tendsto _).comp hv
  have l2 := (continuous_snd.tendsto _).comp hv
  refine ⟨k + 1, ?_, ?_⟩
  · refine (limsup_le_limsup (Eventually.of_forall fun j => ?_)).trans (l1.limsup_eq.trans l1.liminf_eq.symm |>.le.trans
      (liminf_le_liminf (Eventually.of_forall fun j => ?_)))
    · exact passage_fits _ _ (hA j) hm
    · exact passage_fits _ _ (hA' j) h1'
  · refine (limsup_le_limsup (Eventually.of_forall fun j => ?_)).trans (l2.limsup_eq.trans l2.liminf_eq.symm |>.le.trans
      (liminf_le_liminf (Eventually.of_forall fun j => ?_)))
    · exact length_fits _ (hA j) hm
    · exact length_fits _ (hA' j) h1'

/-- The profiles in the chart of the marks are readable. -/
theorem profiles_read {x : RawSurfaceData Ω} [IsProbabilityMeasure x.primary.law]
    (hn : MarksNear x) {T : CostUnits} (hv : ∀ j, Measurable (surfaceValues .marks x T j))
    (hl : ∀ᵐ ω ∂x.primary.law, ∃ v : StageValues, Tendsto (fun j => surfaceValues .sphere x T j ω) atTop (𝓝 v)) :
    Measurable[readSpace x] (surfaceProfiles .marks x T) := by
  let A (ω : Ω) (j : ℕ) : ST1.Sphere ≃ₜ ST1.Sphere :=
    (primaryCoordinate x.primary ω j).symm.trans (gaugeMap .marks (x.sphere ω).1)
  have hA (ω : Ω) (j : ℕ) (z : ST1.Sphere) : surfaceMap .marks x ω j z = A ω j (surfaceMap .finite x ω j z) := by
    simp [surfaceMap, stageMap, A]
  have hA' (ω : Ω) (j : ℕ) (z : ST1.Sphere) : surfaceMap .finite x ω j z = (A ω j).symm (surfaceMap .marks x ω j z) := by
    rw [hA]; simp
  have near (k : ℕ) (ω : Ω) (j : ℕ)
      (h : ¬ ∃ z, 1 / ((k : ℝ) + 1) - 1 / (((k + 1 : ℕ) : ℝ) + 1) < dist (surfaceMap .marks x ω j z) z) :
      (∀ z, dist (A ω j z) z ≤ 1 / ((k : ℝ) + 1) - 1 / (((k + 1 : ℕ) : ℝ) + 1)) ∧
      ∀ z, dist ((A ω j).symm z) z ≤ 1 / ((k : ℝ) + 1) - 1 / (((k + 1 : ℕ) : ℝ) + 1) := by
    push Not at h
    have h1 (z : ST1.Sphere) : dist (A ω j z) z ≤ 1 / ((k : ℝ) + 1) - 1 / (((k + 1 : ℕ) : ℝ) + 1) := by
      have := h z
      rw [hA] at this
      simpa [surfaceMap, stageMap] using this
    refine ⟨h1, fun z => ?_⟩
    have := h1 ((A ω j).symm z)
    rwa [Homeomorph.apply_symm_apply, dist_comm] at this
  have bad (k : ℕ) {E : ℕ → Set Ω} (hE : ∀ j, ∀ ω ∈ E j,
      (∃ z, 1 / ((k : ℝ) + 1) - 1 / (((k + 1 : ℕ) : ℝ) + 1) < dist (surfaceMap .marks x ω j z) z) ∨
      ∃ z, 1 / (((k + 1 : ℕ) : ℝ) + 1) - 1 / (((k + 1 + 1 : ℕ) : ℝ) + 1) < dist (surfaceMap .marks x ω j z) z) :
      Tendsto (fun j => x.primary.law (E j)) atTop (𝓝 0) := by
    have := (hn _ (gap_pos k)).add (hn _ (gap_pos (k + 1)))
    rw [add_zero] at this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this (fun _ => bot_le) fun j =>
      (measure_mono (hE j)).trans (measure_union_le _ _)
  have hu : ∀ᵐ ω ∂x.primary.law, ∀ a q k, ∃ m, _ ∧ _ := hl.mono fun ω h a q k => h.elim fun v hv => buffers_close x T hv a q k
  have hz (z : ST1.Sphere) : dist (id z) z ≤ 0 := by simp
  have r1 (a q : ℕ) : Measurable[readSpace x] fun ω => ⨆ k, liminf (fun j => (surfaceValues .marks x T j ω a q k).1) atTop := by
    refine squeeze_read (W := fun j k ω => (surfaceValues .marks x T j ω a q k).1) (r := fun j k => barePassage (T.passage a j) q k)
      (fun j k => ?_) (fun j ω => monotone_nat_of_le_succ fun k => ?_) (fun j k => barePassage_measurable _ q k)
      (hu.mono fun ω h k => (h a q k).imp fun m h => h.1) fun k => bad k fun j ω hω => ?_
    · exact ((measurable_pi_apply k).comp ((measurable_pi_apply q).comp ((measurable_pi_apply a).comp (hv j)))).fst
    · exact passage_fits (B := Homeomorph.refl _) _ _ (fun _ => rfl) (fits_near (fun z => by simpa using (gap_pos k).le) _)
    · by_contra hc
      obtain ⟨c1, c2⟩ := not_or.1 hc
      refine hω ⟨?_, ?_⟩
      · rw [← finite_passage]
        exact passage_fits _ _ (hA' ω j) (fits_near (near (k + 1) ω j c2).2 _)
      · rw [← finite_passage]
        exact passage_fits _ _ (hA ω j) (fits_near (near k ω j c1).1 _)
  have r2 (a q : ℕ) : Measurable[readSpace x] fun ω => ⨆ k, liminf (fun j => (surfaceValues .marks x T j ω a q k).2) atTop := by
    refine squeeze_read (W := fun j k ω => (surfaceValues .marks x T j ω a q k).2)
      (r := fun j k _ => (placedLength (fun _ => ContinuousMap.id _) (T.length a)).value j q k)
      (fun j k => ?_) (fun j ω => monotone_nat_of_le_succ fun k => ?_) (fun j k => measurable_const)
      (hu.mono fun ω h k => (h a q k).imp fun m h => h.2) fun k => bad k fun j ω hω => ?_
    · exact ((measurable_pi_apply k).comp ((measurable_pi_apply q).comp ((measurable_pi_apply a).comp (hv j)))).snd
    · exact length_fits (B := id) _ (fun z => rfl) (fits_near (fun z => by simpa using (gap_pos k).le) _)
    · by_contra hc
      obtain ⟨c1, c2⟩ := not_or.1 hc
      have e : surfaceMap .finite x ω = fun _ => ContinuousMap.id _ := funext fun j => stageMap_finite _ _
      refine hω ?_
      rw [← e]
      exact ⟨length_fits _ (hA' ω j) (fits_near (near (k + 1) ω j c2).2 _),
        length_fits _ (hA ω j) (fits_near (near k ω j c1).1 _)⟩
  let W : Ω → SurfaceProfiles := fun ω a q =>
    ((⨆ k, liminf (fun j => (surfaceValues .marks x T j ω a q k).1) atTop,⨆ k, liminf (fun j => (surfaceValues .marks x T j ω a q k).1) atTop),
      (⨆ k, liminf (fun j => (surfaceValues .marks x T j ω a q k).2) atTop,⨆ k, liminf (fun j => (surfaceValues .marks x T j ω a q k).2) atTop))
  have hW : Measurable[readSpace x] W := sup_measurable' _ r1 r2
  refine read_congr hW (hu.mono fun ω h => ?_)
  funext a q
  have up {f : ℕ → ℕ → ℝ≥0∞} (hf : ∀ k, ∃ m, limsup (fun j => f j k) atTop ≤ liminf (fun j => f j m) atTop) :
      (⨆ k, limsup (fun j => f j k) atTop) = ⨆ k, liminf (fun j => f j k) atTop :=
    le_antisymm (iSup_le fun k => (hf k).elim fun m hm => hm.trans (le_iSup (fun k => liminf (fun j => f j k) atTop) m))
      (iSup_mono fun k => liminf_le_limsup)
  exact Prod.ext (Prod.ext rfl (up (f := fun j k => (surfaceValues .marks x T j ω a q k).1) fun k => (h a q k).imp fun _ h => h.1))
    (Prod.ext rfl (up (f := fun j k => (surfaceValues .marks x T j ω a q k).2) fun k => (h a q k).imp fun _ h => h.2))

end CriticalFK.P704
