import CriticalFK.P1872Facts
import CriticalFK.P567Shift

/-! P1872: **`P1871.Gap3`**. The law of the two fields and the reference measure have the same null sets, and the density falls at most
by the factor 2 under a small recipe, off a set of small probability (Lemma 9.6, p.163). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1872
open ST2 I01 S10

/-- The law of the two fields has a Borel density which is read from the fields. -/
theorem law_density {read : P567.FieldPair → Sample} (hr : Measurable read)
    (he : ∀ᵐ x ∂samples, read (toFields x) = x) {ν : Measure P567.FieldPair} {D : Sample → ℝ≥0∞} (hD : Measurable D)
    (h : ν = (samples.withDensity D).map toFields) : ν = P567.refFields.withDensity (D ∘ read) := by
  have e : samples.withDensity D = samples.withDensity fun x => (D ∘ read) (toFields x) :=
    withDensity_congr_ae (he.mono fun x hx => by simp only [Function.comp_apply, hx])
  rw [h, e, ref_eq]
  exact (P705.withDensity_map_eq measurable_toFields.aemeasurable (hD.comp hr)).symm

/-- Small shells with centre in a compact set without marks are safe. -/
theorem safe_small {K : Set ℂ} (hK : MarkFree K) {a : ℝ} (ha : 0 < a) : ∃ n : ℕ, ∀ N : ℕ, n ≤ N → ∀ c : S15.GridCode,
    (actualShell c).center ∈ K → (actualShell c).radius ≤ Real.exp (-a*N) → P567.Safe c := by
  obtain ⟨hKc, h0, h1⟩ := hK
  have hd (w : ℂ) (hw : w ∉ K) : ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ K, ε ≤ dist w z := by
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hKc.isClosed.isOpen_compl w hw
    refine ⟨ε, hε, fun z hz => ?_⟩
    by_contra hc
    exact hb (Metric.mem_ball'.2 (not_le.1 hc)) hz
  obtain ⟨ε, hε, e0⟩ := hd 0 h0
  obtain ⟨ε', hε', e1⟩ := hd 1 h1
  have ht : Tendsto (fun N : ℕ => shellGeometry.enlargement * Real.exp (-a*N)) atTop (𝓝 0) := by
    have h3 : Tendsto (fun N : ℕ => -a * (N:ℝ)) atTop atBot := tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by linarith)
    simpa using (Real.tendsto_exp_atBot.comp h3).const_mul shellGeometry.enlargement
  obtain ⟨n, hn⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (lt_min hε hε')))
  refine ⟨n, fun N hN c hc hrad => ?_⟩
  have hpos : 0 < shellGeometry.enlargement := by norm_num [shellGeometry]
  have h4 := (mul_le_mul_of_nonneg_left hrad hpos.le).trans_lt (hn N hN)
  refine ⟨isCompact_closedBall _ _, fun h => ?_, fun h => ?_⟩
  · exact absurd ((e0 _ hc).trans (Metric.mem_closedBall.1 h)) (not_le.2 (h4.trans_le (min_le_left _ _)))
  · exact absurd ((e1 _ hc).trans (Metric.mem_closedBall.1 h)) (not_le.2 (h4.trans_le (min_le_right _ _)))

/-- **Gap 3**, from named steps. -/
theorem Gap3_of (s1 : CriticalFK.S43.U6_1a) (s2 : CriticalFK.S43.U6_1a_signs) (hC : CriticalFK.S02.CLE4SphereLaw)
    (s3 : CriticalFK.S10.U6_1c_disk) (s4 : CriticalFK.S10.U6_1c_removal) (h6 : CriticalFK.S10.P6_1)
    (h9 : CriticalFK.S08.P5_9) (h2 : CriticalFK.S01.P2_9) (hX : CriticalFK.I01.WholeWallExhaustion) : CriticalFK.P1871.Gap3 := by
  have H : P1761.WallInputs := ⟨s1, s2, hC, s3, s4, h6⟩
  intro Ω _ _ x hx hP
  obtain ⟨b, p, c, κ, hc, hκ, ⟨ℓ, hℓ⟩, hP⟩ := hP
  have hlaw := law_samples H hx hℓ.borel (hP ℓ hℓ)
  have hDm := measurable_fieldDens H b p c κ hℓ.borel
  set D := fieldDens b p c κ ℓ with hDdef
  obtain ⟨read, hr, he⟩ := exists_read h2
  have hσ : SigmaFinite P567.refFields := ref_sigmaFinite h2
  have : IsProbabilityMeasure x.law := hx.2.1
  have : IsFiniteMeasure (ordinaryFieldLaw x) := P513.fieldLaw_finite x hx.2.2.2.1
  have hfl : IsFiniteMeasure (P567.fieldLaw x) := by unfold P567.fieldLaw; infer_instance
  have hfin : ∀ᵐ y ∂samples, D y ≠ ⊤ := by
    have h3 : ∫⁻ y, D y ∂samples ≠ ⊤ := by
      have h4 : P567.fieldLaw x univ = ∫⁻ y, D y ∂samples := by
        rw [hlaw, Measure.map_apply measurable_toFields MeasurableSet.univ, preimage_univ, withDensity_apply _ MeasurableSet.univ,
          Measure.restrict_univ]
      rw [← h4]; exact measure_ne_top _ _
    exact (ae_lt_top hDm h3).mono fun y hy => hy.ne
  have hfine := fine_ae H h9 h2 hX hc hκ hℓ hfin
  have hdens := law_density hr he hDm hlaw
  have hG : Measurable (D ∘ read) := hDm.comp hr
  have hrn : (P567.fieldLaw x).rnDeriv P567.refFields =ᵐ[P567.refFields] D ∘ read := by
    rw [hdens]; exact Measure.rnDeriv_withDensity _ hG
  have hac : P567.fieldLaw x ≪ P567.refFields := by rw [hdens]; exact withDensity_absolutelyContinuous _ _
  -- the good pairs of fields
  obtain ⟨N0, hN0, hN0m, hN00⟩ := exists_measurable_superset_of_null (ae_iff.1 hfine)
  let := P206.auxiliary_standardBorel
  let : Fact (points (⊤ : Window)).Nonempty := ⟨⟨0, trivial⟩⟩
  let : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn _
  have hread : ∀ᵐ F ∂P567.refFields, read F ∉ N0 ∧ toFields (read F) = F := by
    rw [ref_eq]
    refine (ae_map_iff measurable_toFields.aemeasurable ((hr hN0m).compl.inter
      (measurableSet_eq_fun (measurable_toFields.comp hr) measurable_id))).2 ?_
    filter_upwards [he, measure_eq_zero_iff_ae_notMem.1 hN00] with y h3 h4
    change read (toFields y) ∉ N0 ∧ toFields (read (toFields y)) = toFields y
    rw [h3]; exact ⟨h4, rfl⟩
  have good {F : P567.FieldPair} (h : read F ∉ N0) : Fine b p c κ ℓ (read F) ∧ D (read F) ≠ 0 := by
    by_contra hc; exact h (hN0 hc)
  refine ⟨hac, ?_, hσ, fun r hrec K hK a ha => ?_⟩
  · rw [hdens]
    exact withDensity_absolutelyContinuous' hG.aemeasurable (hread.mono fun F hF => (good hF.1).2)
  obtain ⟨M, hM0, hM⟩ := P569.recipes_bounded (n := 1) (r := fun _ => r) fun _ => hrec
  obtain ⟨n1, hn1⟩ := safe_small hK ha
  let rn := (P567.fieldLaw x).rnDeriv P567.refFields
  have hrm : Measurable rn := Measure.measurable_rnDeriv _ _
  let sh : S15.GridCode → P567.FieldPair → P567.FieldPair := fun c => S16.changedFields (r.placed (actualShell c))
  have hshm (c) : Measurable (sh c) := P567.changed_measurable _
  let B : ℕ → Set P567.FieldPair := fun N => {F | n1 ≤ N ∧ ∀ c : S15.GridCode, (actualShell c).center ∈ K →
    (actualShell c).radius ≤ Real.exp (-a*N) → rn F ≤ 2 * rn (sh c F)}
  have hBm (N) : MeasurableSet (B N) := by
    refine (MeasurableSet.const _).inter ?_
    have e : {F | ∀ c : S15.GridCode, (actualShell c).center ∈ K → (actualShell c).radius ≤ Real.exp (-a*N) → rn F ≤ 2 * rn (sh c F)} =
        ⋂ c : S15.GridCode, ⋂ _ : (actualShell c).center ∈ K, ⋂ _ : (actualShell c).radius ≤ Real.exp (-a*N), {F | rn F ≤ 2 * rn (sh c F)} := by
      ext F; simp
    change MeasurableSet {F | ∀ c : S15.GridCode, (actualShell c).center ∈ K → (actualShell c).radius ≤ Real.exp (-a*N) → rn F ≤ 2 * rn (sh c F)}
    rw [e]
    exact MeasurableSet.iInter fun c => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_le hrm ((hrm.comp (hshm c)).const_mul _)
  have hmono : Monotone B := fun m n hmn F hF => ⟨hF.1.trans hmn, fun c h3 h4 => hF.2 c h3 (h4.trans (Real.exp_le_exp.2 (by
    have : (m:ℝ) ≤ n := by exact_mod_cast hmn
    nlinarith)))⟩
  -- almost every pair of fields is in some B N
  have hall : ∀ᵐ F ∂P567.refFields, ∃ N, F ∈ B N := by
    have h3 := hread.and hrn
    have h4 : ∀ᵐ F ∂P567.refFields, ∀ c : S15.GridCode, (read (sh c F) ∉ N0 ∧ toFields (read (sh c F)) = sh c F) ∧
        rn (sh c F) = (D ∘ read) (sh c F) := by
      refine ae_all_iff.2 fun c => ?_
      have hsm := P569.placed_smooth hrec (actualShell c)
      have hcs : HasCompactSupport (r.placed (actualShell c)) :=
        HasCompactSupport.intro (isCompact_closedBall _ _) (P569.placed_zero hrec (P1450.radius_pos c))
      exact (Measure.QuasiMeasurePreserving.mk (hshm c) (ref_shift hsm hcs)).ae h3
    filter_upwards [h3, h4] with F ⟨⟨f1, f2⟩, f3⟩ f4
    obtain ⟨ρ, hρ, h5⟩ := dens_near hc hκ hℓ.borel (good f1).1 hK.1 M
    have ht : Tendsto (fun N : ℕ => 2 * Real.exp (-a*N)) atTop (𝓝 0) := by
      have h3 : Tendsto (fun N : ℕ => -a * (N:ℝ)) atTop atBot := tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by linarith)
      simpa using (Real.tendsto_exp_atBot.comp h3).const_mul 2
    obtain ⟨n2, hn2⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hρ))
    refine ⟨max n1 n2, le_max_left _ _, fun c hcK hrad => ?_⟩
    obtain ⟨⟨g1, g2⟩, g3⟩ := f4 c
    have hsm := P569.placed_smooth hrec (actualShell c)
    have hz := P569.placed_zero hrec (P1450.radius_pos c)
    have hcs : HasCompactSupport (r.placed (actualShell c)) := HasCompactSupport.intro (isCompact_closedBall _ _) hz
    have hrad2 : 2 * (actualShell c).radius ≤ ρ :=
      (mul_le_mul_of_nonneg_left hrad zero_le_two).trans (hn2 _ (le_max_right _ _)).le
    have e1 : (read (sh c F)).2 = (read F).2 := by
      have k1 : (read (sh c F)).2 = (sh c F).2 := congrArg Prod.snd g2
      have k2 : (read F).2 = F.2 := congrArg Prod.snd f2
      rw [k1, k2]; rfl
    have e2 : realField (read (sh c F)).1.1 (read (sh c F)).1.2 =
        realField (read F).1.1 (read F).1.2 + regular ⊤ (r.placed (actualShell c)) := by
      have k1 : realField (read (sh c F)).1.1 (read (sh c F)).1.2 = (sh c F).1 := congrArg Prod.fst g2
      have k2 : realField (read F).1.1 (read F).1.2 = F.1 := congrArg Prod.fst f2
      rw [k1, k2]; rfl
    have e3 : (((read (sh c F)).1.1,(read (sh c F)).1.2),(read F).2) = read (sh c F) := by rw [← e1]
    have h6 := h5 (r.placed (actualShell c)) (actualShell c).center (read (sh c F)).1.1 (read (sh c F)).1.2 hsm.continuous hcs
      (fun z => hM 0 (actualShell c) z) hcK (fun z h => hz z fun k => h (Metric.closedBall_subset_closedBall hrad2 k))
      (by rw [e3]; exact (good g1).1) e2
    rw [e3] at h6
    change rn F ≤ 2 * rn (sh c F)
    have f3' : rn F = D (read F) := f3
    have g3' : rn (sh c F) = D (read (sh c F)) := g3
    rw [f3', g3']
    exact h6
  refine ⟨B, hBm, ?_, fun N c hcK hrad => ?_⟩
  · have h3 := tendsto_measure_iInter_atTop (μ := P567.fieldLaw x) (s := fun N => (B N)ᶜ) (fun N => (hBm N).compl.nullMeasurableSet)
      (fun m n hmn => compl_subset_compl.2 (hmono hmn)) ⟨0, measure_ne_top _ _⟩
    have h4 : P567.fieldLaw x (⋂ N, (B N)ᶜ) = 0 := by
      have h5 := hac.ae_le hall
      refine measure_mono_null (fun F hF => ?_) (ae_iff.1 h5)
      rintro ⟨N, hN⟩
      exact mem_iInter.1 hF N hN
    rwa [h4] at h3
  · filter_upwards [ae_restrict_mem (hBm N)] with F hF
    exact ⟨hn1 N hF.1 c hcK hrad, hF.2 c hcK hrad⟩

end CriticalFK.P1872
#print axioms CriticalFK.P1872.Gap3_of
