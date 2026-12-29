import CriticalFK.P1402Close
import CriticalFK.P1402Plan
import CriticalFK.P1403
import CriticalFK.P1406

/-! P1402. The likelihood of the raw key in the form of `P1300.KeyLikelihood` (for `P563.Gap4`), from the
seven pieces of `P1402Plan` and the uniform tail `P1299.Gap2` (for which P1403 needs the six pieces of
`P1302Plan` only). So `P1299.Gap1` and `P563.Gap4` ask for the same masses of single keys. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators BoundedContinuousFunction
namespace CriticalFK.P1402
open I01 P1299

/-- With the present definitions every separable code is sound. -/
theorem sound_of_separable {c : FiniteChartCode} (hc : c.Separable) : P1299.Sound c := by
  refine ⟨hc, fun x P m h => ?_⟩
  have hp := P1302.proper_of_realized c x P m h
  refine ⟨hp.1, hp.2, fun p _ => ?_⟩
  cases hr : p.request <;> simp only [P1300.inputs, MosaicPiece.inputs, P1300.FreshStart, hr]
  all_goals rfl

/-- So the piece for codes with a known fault is empty. -/
theorem faulty_codes : P1299.Gap6 := fun _ _ _ _ _ _ _ hc hn => (hn (sound_of_separable hc)).elim

/-- Where the quotient of the atoms is rarely large, small sets of the reference are small. -/
theorem tail_dominates {A : Type} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
    (α R : Measure A) [IsFiniteMeasure α] [IsFiniteMeasure R] {M ε : ℝ} (hM : 0 ≤ M)
    (h : α.real {k | ENNReal.ofReal M < α {k} / R {k}} ≤ ε) (T : Set A) :
    α.real T ≤ ε + M * R.real T := by
  have hm : ∀ S : Set A, MeasurableSet S := fun S => (to_countable S).measurableSet
  set L : Set A := {k | α {k} / R {k} ≤ ENNReal.ofReal M} with hL
  have h2 : α (T ∩ L) ≤ ENNReal.ofReal M * R T := by
    calc α (T ∩ L) = α.restrict L T := (Measure.restrict_apply (hm T)).symm
      _ ≤ R.withDensity (cap α R M) T := Measure.le_iff'.1 (le_cap_density α R M) T
      _ = ∫⁻ a in T, cap α R M a ∂ R := withDensity_apply _ (hm T)
      _ ≤ ∫⁻ _ in T, ENNReal.ofReal M ∂ R := lintegral_mono fun a => min_le_right _ _
      _ = _ := setLIntegral_const _ _
  have h3 : α.real (T ∩ L) ≤ M * R.real T := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top R T)) h2
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM] at this
  have h4 : α.real (T \ L) ≤ ε := 
    (measureReal_mono (s₂ := {k | ENNReal.ofReal M < α {k} / R {k}}) fun k hk =>
      not_le.1 (show ¬ α {k} / R {k} ≤ ENNReal.ofReal M from hk.2)).trans h
  have := measureReal_inter_add_sdiff (μ := α) (s := T) (hm L)
  linarith

/-- The law of the raw key is the sum of its balanced part and the rest. -/
theorem keyLaw_split (c : FiniteChartCode) (bound : ℕ) {Ω : Type} [MeasurableSpace Ω]
    (p : PrimaryData Ω) (hp : IsPrimaryExtraction p) (j : ℕ) (hk : Measurable (finiteKey p c j)) :
    P1300.keyLaw p c bound j =
      goodLaw c bound (p.scale j) + badLaw c bound (p.scale j) := by
  refine Measure.ext_of_singleton fun k => ?_
  rw [← actual_split c bound p hp j k, P1300.keyLaw,
    Measure.map_apply hk (measurableSet_singleton k)]
  rfl

/-- The scales of the raw key under the reference converge to the scales of the completion limit. -/
theorem scales_limit (hB : I01.BlockReadoutBorel) {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (F : LocalReaders) (L : BlockLimits Ω) (hex : IsBlockExtraction p F L) (c : FiniteChartCode)
    (R : Measure (ChartRecord c))
    (h : S03.WeakLimit (fun j => completedRecordLaw c (p.scale j) (F j c)) R) :
    S03.WeakLimit (fun j => (completedReferenceLaw c (p.scale j)).map (keyScales c (p.scale j)))
      (R.map fun e => e.1.1) := by
  have hm : Measurable fun e : ChartRecord c => e.1.1 := measurable_fst.comp measurable_fst
  have := P562.blockSeedsLaw_probability
  have key := P1300.weakLimit_map h (f := fun e : ChartRecord c => e.1.1)
    (continuous_fst.comp continuous_fst) hm
  have e : ∀ j, (completedRecordLaw c (p.scale j) (F j c)).map (fun e : ChartRecord c => e.1.1) =
      (completedReferenceLaw c (p.scale j)).map (keyScales c (p.scale j)) := fun j => by
    have := reference_probability c (p.scale j)
    have hs : Measurable (keyScales c (p.scale j)) := measurable_of_countable _
    rw [completedRecordLaw, Measure.map_map hm
      (P562.recordOf_measurable hB c (p.scale j) (F j c) (hex.2.1.1 j c))]
    change Measure.map (keyScales c (p.scale j) ∘ Prod.fst) _ = _
    rw [← Measure.map_map hs measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  simpa only [e] using key

/-- In the limit no nuisance chunk has size 0. -/
theorem no_zero_chunk {c : FiniteChartCode} (hc : c.Separable) {P : ℕ → ℝ} (hP : ∀ j, 0 < P j)
    (hlim : Tendsto P atTop atTop) {R₀ : Measure ChartScales}
    (h : S03.WeakLimit (fun j => (completedReferenceLaw c (P j)).map (keyScales c (P j))) R₀) :
    R₀ {s | ∃ i, chunkScale c s i = 0} = 0 := by
  have := h.2.1
  have hle : R₀.real {s | ∃ i, chunkScale c s i = 0} ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    obtain ⟨K, hK, ev⟩ := P1406.Gap5_of c hc P hP hlim ε hε
    set O : Set ChartScales := ⋃ i, {s | |chunkScale c s i| < K⁻¹} with hO
    have hOo : IsOpen O := isOpen_iUnion fun i =>
      isOpen_lt ((continuous_apply i).comp (chunkScale_continuous c)).abs continuous_const
    refine (measureReal_mono (s₂ := O) fun s hs => ?_).trans (not_lt.1 fun hlt => ?_)
    · obtain ⟨i, hi⟩ := hs
      refine mem_iUnion.2 ⟨i, ?_⟩
      change |chunkScale c s i| < K⁻¹
      rw [hi, abs_zero]; positivity
    · obtain ⟨j, h1, h2⟩ := ((open_mass h hOo hlt).and ev).exists
      have := reference_probability c (P j)
      rw [map_measureReal_apply (measurable_of_countable _) hOo.measurableSet] at h1
      refine absurd h1 (not_lt.2 ?_)
      refine (measureReal_mono (s₂ := {k | ∃ i, K < |(keyPair c (P j) k).2 i| ∨
        |chunkScale c (keyPair c (P j) k).1 i| < K⁻¹ ∨
        K < |chunkScale c (keyPair c (P j) k).1 i|}) fun k hk => ?_).trans
          (ENNReal.toReal_le_of_le_ofReal hε.le h2)
      obtain ⟨i, hi⟩ := mem_iUnion.1 hk
      exact ⟨i, .inr (.inl hi)⟩
  have h0 := le_antisymm hle measureReal_nonneg
  exact (ENNReal.toReal_eq_zero_iff _).1 h0 |>.resolve_right (measure_ne_top _ _)

/-- The limit of the likelihood as a function of the scales and all discrepancies. -/
def limitRatio (c : FiniteChartCode) (f ρ : ChartScales → ℝ) (m : ChartScales × (ℕ → ℝ)) : ℝ :=
  f m.1 / ρ m.1 * gaussRatio (chunkScale c m.1) fun i : Nuis c => m.2 i.1.val

/-- THE LINK. -/
theorem KeyLikelihood_of (hB : I01.BlockReadoutBorel) (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4)
    (h5 : Gap5) (h6 : Gap6) (hT : P1299.Gap2) : P1300.KeyLikelihood := by
  intro Ω _ p F L hex c hc bound N hN hP
  have hp : IsPrimaryExtraction p := hex.1.1
  have hs := hp.1
  have hP0 : ∀ j, 0 < p.scale j := fun j => by linarith [hP j]
  obtain ⟨ok₁, f, U₁, hok₁, ⟨o₁, n₁⟩, cf, pf, a₁⟩ := good_near h1 h2 c hc bound p.scale hP hs
  obtain ⟨ok₂, ρ, U₂, hok₂, ⟨o₂, n₂⟩, cρ, pρ, a₂⟩ := reference_near h3 h4 c hc bound p.scale hP hs
  have hR := scales_limit hB p F L hex c N.reference hN.2.1
  have i₁ := fun j => good_finite c bound (hP0 j)
  have i₂ := fun j => bad_finite c bound (hP0 j)
  have i₃ := fun j => reference_probability c (p.scale j)
  have hok := (fine_usual h6 c hc bound p.scale hP hs).and (hok₁.and hok₂)
  set κ : ℕ → Measure (RawChartKey c) := fun j => P1300.keyLaw p c bound j with hκd
  have hκ : ∀ j, κ j = goodLaw c bound (p.scale j) + badLaw c bound (p.scale j) :=
    fun j => keyLaw_split c bound p hp j (P1115.Gap1_of Ω p hex.1 c bound j).1
  have hκf : ∀ j, IsFiniteMeasure (κ j) := fun j => by rw [hκ]; infer_instance
  have hκa : ∀ j (S : Set (RawChartKey c)), κ j S =
      finiteChartMeasure p c bound j {z | finiteKey p c j z ∈ S} := fun j S =>
    Measure.map_apply (P1115.Gap1_of Ω p hex.1 c bound j).1 (to_countable S).measurableSet
  have hlk : ∀ j k, κ j {k} / completedReferenceLaw c (p.scale j) {k} = keyLikelihood p c bound j k :=
    fun j k => by rw [hκa]; rfl
  have htail : ∀ ε > 0, ∃ M > 0, ∀ᶠ j in atTop,
      (κ j).real {k | ENNReal.ofReal M < κ j {k} / completedReferenceLaw c (p.scale j) {k}} ≤ ε ∧
      (κ j).real {k | ∃ i, chunkScale c (keyPair c (p.scale j) k).1 i ≤ 0} ≤ ε := by
    intro ε hε
    obtain ⟨M, hM, ev⟩ := hT Ω p F L hex c hc (sound_of_separable hc) bound ε hε
    refine ⟨M, hM, ev.mono fun j hj => ⟨?_, ?_⟩⟩ <;>
      refine ENNReal.toReal_le_of_le_ofReal hε.le ?_ <;> rw [hκa] <;>
      refine (measure_mono fun z hz => ?_).trans hj
    · simp only [hlk] at hz; exact .inl hz
    · exact .inr hz
  have hdom : ∀ ε > 0, ∃ C ≥ 0, ∀ᶠ j in atTop, ∀ T : Set (RawChartKey c),
      (goodLaw c bound (p.scale j) + badLaw c bound (p.scale j)).real T ≤
        ε + C * (completedReferenceLaw c (p.scale j)).real T := by
    intro ε hε
    obtain ⟨M, hM, ev⟩ := htail ε hε
    refine ⟨M, hM.le, ev.mono fun j hj T => ?_⟩
    rw [← hκ]
    exact tail_dominates (κ j) _ hM.le hj.1 T
  -- the open set
  set O : Set ChartScales := (U₁ ∩ U₂) ∩ ⋂ i, {s | chunkScale c s i ≠ 0} with hO
  have cs : ∀ i, Continuous fun s => chunkScale c s i := fun i =>
    (continuous_apply i).comp (chunkScale_continuous c)
  have hOo : IsOpen O := (o₁.inter o₂).inter
    (isOpen_iInter_of_finite fun i => isOpen_ne_fun (cs i) continuous_const)
  have hO0 : (N.reference.map fun e => e.1.1) Oᶜ = 0 := by
    rw [hO, compl_inter, compl_inter]
    refine measure_union_null (measure_union_null (n₁ _ hR) (n₂ _ hR))
      (measure_mono_null (fun s hs => ?_) (no_zero_chunk hc hP0 hs hR))
    simp only [compl_iInter, mem_iUnion, mem_compl_iff, mem_ofPred_eq, not_not] at hs
    exact hs
  set U : Set (ChartScales × (ℕ → ℝ)) := Prod.fst ⁻¹' O with hUd
  have hU : IsOpen U := hOo.preimage continuous_fst
  have hgc : ContinuousOn (limitRatio c f ρ) U := by
    intro m hm
    have hq : ContinuousAt (fun s => f s / ρ s) m.1 :=
      (cf.continuousAt (o₁.mem_nhds hm.1.1)).div (cρ.continuousAt (o₂.mem_nhds hm.1.2))
        (pρ _ hm.1.2).ne'
    have hr : ContinuousAt (fun q : ChartScales × (ℕ → ℝ) =>
        gaussRatio (chunkScale c q.1) fun i : Nuis c => q.2 i.1.val) m :=
      ContinuousAt.comp (f := fun q : ChartScales × (ℕ → ℝ) =>
          (chunkScale c q.1, fun i : Nuis c => q.2 i.1.val))
        (gaussRatio_continuousAt fun i => mem_iInter.1 hm.2 i)
        (((chunkScale_continuous c).comp continuous_fst).prodMk (by fun_prop)).continuousAt
    exact ((hq.comp continuous_fst.continuousAt).mul hr).continuousWithinAt
  refine ⟨U.indicator (limitRatio c f ρ), U, ?_, ?_, hU, ?_, ?_, fun m hm => ?_⟩
  · rw [← piecewise_eq_indicator]
    exact hgc.measurable_piecewise continuousOn_const hU.measurableSet
  · exact indicator_nonneg fun m hm => mul_nonneg
      (div_nonneg (pf _ hm.1.1) (pρ _ hm.1.2).le) (gaussRatio_nonneg _ _)
  · exact hgc.congr fun m hm => indicator_of_mem hm _
  · have hm₁ : Measurable fun e : ChartRecord c => e.1.1 := measurable_fst.comp measurable_fst
    rw [Measure.map_apply measurable_fst hU.measurableSet.compl]
    rw [Measure.map_apply hm₁ hOo.measurableSet.compl] at hO0
    exact hO0
  have rate : ∀ V : Set (ChartScales × (ℕ → ℝ)), (∀ ε > 0, ∀ᶠ j in atTop, ∀ B : Set (RawChartKey c),
      MeasurableSet B → (∀ k ∈ B, P1300.keyMacro c (p.scale j) k ∈ V) →
      |(P1300.keyLaw p c bound j).real B - ∫ k in B, U.indicator (limitRatio c f ρ)
        (P1300.keyMacro c (p.scale j) k) ∂completedReferenceLaw c (p.scale j)| ≤ ε) →
      ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ᶠ j in atTop, ∀ B : Set (RawChartKey c),
      MeasurableSet B → (∀ k ∈ B, P1300.keyMacro c (p.scale j) k ∈ V) →
      |(P1300.keyLaw p c bound j).real B - ∫ k in B, U.indicator (limitRatio c f ρ)
        (P1300.keyMacro c (p.scale j) k) ∂completedReferenceLaw c (p.scale j)| ≤ η j := fun V h =>
    exists_rate (Q := fun j a => ∀ B : Set (RawChartKey c),
      MeasurableSet B → (∀ k ∈ B, P1300.keyMacro c (p.scale j) k ∈ V) →
      |(P1300.keyLaw p c bound j).real B - ∫ k in B, U.indicator (limitRatio c f ρ)
        (P1300.keyMacro c (p.scale j) k) ∂completedReferenceLaw c (p.scale j)| ≤ a)
      (fun j a b hab h B hBm hBV => (h B hBm hBV).trans hab) h
  by_cases hneg : ∃ i, chunkScale c m.1 i < 0
  · -- no key of a map is seen here
    obtain ⟨i, hi⟩ := hneg
    refine ⟨U ∩ {q | chunkScale c q.1 i < 0}, hU.inter (isOpen_lt ((cs i).comp continuous_fst)
      continuous_const), ⟨hm, hi⟩, ?_⟩
    refine rate _ fun ε hε => ?_
    obtain ⟨M, -, ev⟩ := htail ε hε
    refine ev.mono fun j hj B hBm hBV => ?_
    have e0 : ∫ k in B, U.indicator (limitRatio c f ρ) (P1300.keyMacro c (p.scale j) k)
        ∂completedReferenceLaw c (p.scale j) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun k hk => ?_
      rw [indicator_of_mem (hBV k hk).1, limitRatio, gaussRatio, Finset.prod_eq_zero (Finset.mem_univ i),
        mul_zero]
      have : chunkScale c (P1300.keyMacro c (p.scale j) k).1 i < 0 := (hBV k hk).2
      rw [Real.sqrt_eq_zero_of_nonpos (by linarith), div_zero]
    rw [e0, sub_zero, abs_of_nonneg measureReal_nonneg]
    exact (measureReal_mono (μ := κ j)
      (s₂ := {k | ∃ i, chunkScale c (keyPair c (p.scale j) k).1 i ≤ 0}) fun k hk => ⟨i, (hBV k hk).2.le⟩).trans hj.2
  · push Not at hneg
    have hpos : ∀ i, 0 < chunkScale c m.1 i := fun i =>
      lt_of_le_of_ne (hneg i) (Ne.symm (mem_iInter.1 hm.2 i))
    let t : Nuis c → ℝ := fun i => chunkScale c m.1 i + (chunkScale c m.1 i)⁻¹ + |m.2 i.1.val|
    have ht : ∀ i, t i < 1 + ∑ i, t i := fun i => by
      have : t i ≤ ∑ i, t i := Finset.single_le_sum (f := t) (fun i _ => by
        have := hpos i; positivity) (Finset.mem_univ i)
      linarith
    set K := 1 + ∑ i, t i with hKd
    have hK : 0 < K := by
      have : 0 ≤ ∑ i, t i := Finset.sum_nonneg fun i _ => by have := hpos i; positivity
      linarith
    have hev : ∀ᶠ q in 𝓝 m, q ∈ U ∧ |limitRatio c f ρ q| < |limitRatio c f ρ m| + 1 ∧
        ∀ i : Nuis c, K⁻¹ < chunkScale c q.1 i ∧ chunkScale c q.1 i < K ∧ |q.2 i.1.val| < K := by
      refine (hU.eventually_mem hm).and (((hgc.continuousAt (hU.mem_nhds hm)).abs.eventually
        (gt_mem_nhds (lt_add_one _))).and (eventually_all.2 fun i => ?_))
      have c1 : ContinuousAt (fun q : ChartScales × (ℕ → ℝ) => chunkScale c q.1 i) m :=
        ((cs i).comp continuous_fst).continuousAt
      have c2 : ContinuousAt (fun q : ChartScales × (ℕ → ℝ) => |q.2 i.1.val|) m :=
        (by fun_prop : Continuous fun q : ChartScales × (ℕ → ℝ) => |q.2 i.1.val|).continuousAt
      have p1 := hpos i
      have p2 : 0 < (chunkScale c m.1 i)⁻¹ := inv_pos.2 p1
      have p3 := abs_nonneg (m.2 i.1.val)
      have p4 : chunkScale c m.1 i + (chunkScale c m.1 i)⁻¹ + |m.2 i.1.val| < K := ht i
      refine (c1.eventually (lt_mem_nhds ?_)).and ((c1.eventually (gt_mem_nhds ?_)).and
        (c2.eventually (gt_mem_nhds ?_)))
      · exact inv_lt_of_inv_lt₀ p1 (by linarith)
      · linarith
      · linarith
    obtain ⟨V, hV, hVo, hmV⟩ := eventually_nhds_iff.1 hev
    refine ⟨V, hVo, hmV, ?_⟩
    refine rate _ fun ε hε => ?_
    have hU12 : (N.reference.map fun e => e.1.1) (U₁ ∩ U₂)ᶜ = 0 := by
      rw [compl_inter]; exact measure_union_null (n₁ _ hR) (n₂ _ hR)
    have key := tube_close (s := chunkScale c) (pair := fun j => keyPair c (p.scale j))
      (ok := fun j k => KeyFine c (p.scale j) k ∧ (ok₁ j k ∧ ok₂ j k)) (U := U₁ ∩ U₂)
      (fun j k => weight_nonneg c (hP j) k) (o₁.inter o₂) (cf.mono inter_subset_left)
      (cρ.mono inter_subset_right) (fun s hs => pρ s hs.2)
      (Near.restrict (fun j k h => ⟨h.1, h.2.1⟩) (Near.mono a₁ inter_subset_left))
      (Near.restrict (fun j k h => ⟨h.1, h.2.2⟩) (Near.mono a₂ inter_subset_right))
      (h5 c hc bound p.scale hP hs) hok hR hU12 hdom hK
      (D := |limitRatio c f ρ m| + 1) (by positivity) hε
    refine key.mono fun j hj B hBm hBV => ?_
    have e1 : ∫ k in B, U.indicator (limitRatio c f ρ) (P1300.keyMacro c (p.scale j) k)
        ∂completedReferenceLaw c (p.scale j) =
        ∫ k in B, limitRatio c f ρ (P1300.keyMacro c (p.scale j) k)
          ∂completedReferenceLaw c (p.scale j) :=
      setIntegral_congr_fun hBm fun k hk => indicator_of_mem (hV _ (hBV k hk)).1 _
    rw [e1]
    have := hj B fun k hk => ⟨fun i => ?_, (hV _ (hBV k hk)).2.1.le⟩
    · rw [← hκ] at this; exact this
    · have q := (hV _ (hBV k hk)).2.2 i
      exact ⟨q.1.le, q.2.1.le, q.2.2.le⟩

/-- The same from closed pieces only: the tail comes from the six pieces of `P1302Plan`. -/
theorem KeyLikelihood_plan (hB : I01.BlockReadoutBorel) (h1 : Gap1) (h2 : Gap2) (h3 : Gap3)
    (h4 : Gap4) (h5 : Gap5) (h6 : Gap6) (k1 : P1302.Gap1) (k2 : P1302.Gap2) (k3 : P1302.Gap3)
    (k4 : P1302.Gap4) (k5 : P1302.Gap5) (k6 : P1302.Gap6) : P1300.KeyLikelihood :=
  KeyLikelihood_of hB h1 h2 h3 h4 h5 h6 (P1403.Gap2_of_gaps k1 k2 k3 k4 k5 k6)

#print axioms faulty_codes
#print axioms KeyLikelihood_plan
end CriticalFK.P1402
