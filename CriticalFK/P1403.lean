import CriticalFK.P1302Plan
import CriticalFK.P1299Plan
import CriticalFK.P563BlockReindex

/-! P1403: `P1299.Gap2`, the uniform tail of the likelihood of raw keys, from the six pieces of the
plan `P1302Plan`. At one size the law of the raw keys is at most ε plus C times the reference
(`keys_dominated`, the key version of `P1302.dominated`); so the keys where the quotient is above M
have reference mass at most (ε+C)/M. Sizes of chunks are positive in every tube. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1403
open I01 P562 P1302

/-- The size of a nuisance chunk, read from the key, is its number of outer bases over P. -/
theorem chunkScale_key (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks)
    (i : P1299.Nuis c) : P1299.chunkScale c (P1299.keyPair c P (rawChartKey c x P m)).1 i =
      (mosaicOuter x P c.key.requests m i.1 : ℝ) / P := by
  have hmem : S12.CoordinateKey.outer i.1.val ∈ c.key.schema.first :=
    List.mem_append_left _ (List.mem_filter.2 ⟨P532.outer_mem (mosaicRequests c.key.requests) i.1, rfl⟩)
  have hlt : c.key.schema.first.idxOf (.outer i.1.val) < c.firsts := List.idxOf_lt_length_iff.2 hmem
  have hget : c.key.schema.first[c.key.schema.first.idxOf (.outer i.1.val)] = .outer i.1.val :=
    List.getElem_idxOf hlt
  have hY : (chartCoordinates c.key x P m).Y ⟨_, hlt⟩ = mosaicOuter x P c.key.requests m i.1 := by
    simp only [chartCoordinates, Fin.getElem_fin, hget]
    rfl
  simp only [P1299.chunkScale, P1299.keyPair, keyScales, dite_eq_left hlt, rawChartKey, hY]

/-- In a tube every nuisance chunk has positive size. -/
theorem chunkScale_pos {c : FiniteChartCode} {x : PalmSample} {K P : ℝ} {m : MosaicMarks}
    (hP : 0 < P) (hK : 1 ≤ K) (h : InBounds c K P x m) (i : P1299.Nuis c) :
    0 < P1299.chunkScale c (P1299.keyPair c P (rawChartKey c x P m)).1 i := by
  rw [chunkScale_key]
  have h1 := h.2.2.2.1 i.1
  have : 0 < P / K := by positivity
  exact div_pos (this.trans_le h1) hP

/-- Where a law is at most ε + C times a probability law, the set of large quotients is small. -/
theorem large_quotient {A : Type} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
    (α R : Measure A) [IsProbabilityMeasure R] {ε C : ℝ≥0∞}
    (h : ∀ T : Set A, α T ≤ ε + C * R T) {M : ℝ≥0∞} (hM0 : M ≠ 0) (hM : M ≠ ∞) :
    α {a | M < α {a} / R {a}} ≤ ε + C * ((ε + C) / M) := by
  set T : Set A := {a | M < α {a} / R {a}}
  have hT : MeasurableSet T := (to_countable _).measurableSet
  have h1 : M * R T ≤ α T := by
    rw [← Measure.tsum_indicator_apply_singleton R T hT, ← ENNReal.tsum_mul_left,
      ← Measure.tsum_indicator_apply_singleton α T hT]
    refine ENNReal.tsum_le_tsum fun a => ?_
    by_cases ha : a ∈ T
    · rw [indicator_of_mem ha, indicator_of_mem ha]
      exact ENNReal.mul_le_of_le_div (le_of_lt (show M < α {a} / R {a} from ha))
    · simp [indicator_of_notMem ha]
  have h2 : α univ ≤ ε + C := by simpa using h univ
  have h3 : R T ≤ (ε + C) / M := by
    rw [ENNReal.le_div_iff_mul_le (.inl hM0) (.inl hM), mul_comm]
    exact h1.trans ((measure_mono (subset_univ _)).trans h2)
  exact (h T).trans (by gcongr)

/-- The law of the raw keys is dominated by the reference up to a small mass. -/
theorem keys_dominated (h₁ : P1302.Gap1) (h₂ : P1302.Gap2) (h₃ : P1302.Gap3) (h₄ : P1302.Gap4)
    (h₅ : P1302.Gap5) (h₆ : P1302.Gap6) {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (F : LocalReaders) (L : BlockLimits Ω) (hex : IsBlockExtraction p F L) (c : FiniteChartCode)
    (hc : c.Separable) (bound : ℕ) (hP : ∀ j, 1 < p.scale j) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ᶠ j in atTop, ∀ T : Set (RawChartKey c),
      finiteChartMeasure p c bound j {z | finiteKey p c j z ∈ T} ≤
        ENNReal.ofReal ε + C * completedReferenceLaw c (p.scale j) T := by
  have hE : S08.E5_1 := P161.E5_1_of P73.E3_3_of
  have ht : P1118.TerminalsOnce c := hc.2.2.1.2
  have := blockSeedsLaw_probability
  obtain ⟨K, hK, h1⟩ := tubes_of h₁ h₂ p F L hex c hc hP bound (ε/2) (by positivity)
  obtain ⟨C₂, P₂, h2⟩ := peeling_of (h₄ h₃) h₅ h₆ placesFew c hc ht K hK
  obtain ⟨C₃, hC₃, h3⟩ := markCell_le c bound hK
  obtain ⟨C₄, P₄, h4⟩ := reference_floor hE c hc K hK
  set D : ℝ≥0∞ := ENNReal.ofReal C₂ * C₃ *
    (ENNReal.ofReal C₄ ^ c.blocks * gaussCost c K) with hD
  have hDt : D ≠ ∞ := ENNReal.mul_ne_top (by finiteness)
    (ENNReal.mul_ne_top (by finiteness) (gaussCost_ne_top c K))
  have hd : 0 < D.toReal + 1 := by positivity
  obtain ⟨r, P₅, hr, h5⟩ := normalizer_tail c hc (ε / 2 / (D.toReal + 1)) (by positivity)
  have hDε : D * ENNReal.ofReal (ε / 2 / (D.toReal + 1)) ≤ ENNReal.ofReal (ε / 2) := by
    rw [← ENNReal.ofReal_toReal hDt, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_div_assoc', div_le_iff₀ hd]
    nlinarith [ENNReal.toReal_nonneg (a := D)]
  refine ⟨D * ENNReal.ofReal r, ENNReal.mul_ne_top hDt ENNReal.ofReal_ne_top, ?_⟩
  have hlim := hex.1.1.1
  filter_upwards [h1, hlim.eventually_ge_atTop P₂,
    hlim.eventually_ge_atTop P₄, hlim.eventually_ge_atTop P₅] with j g1 g2 g4 g5 T
  have hfin : Measurable (p.finite j) := (hex.1.1.2.1 j).2.1
  have hmap : p.law.map (p.finite j) = pairLaw (p.scale j) := (hex.1.1.2.1 j).2.2
  have hP0 : 0 < p.scale j := (hex.1.1.2.1 j).1
  have : IsProbabilityMeasure (pairLaw (p.scale j)) := P659.pairLaw_probability P505.ring_law hP0
  have : IsProbabilityMeasure p.law := by
    refine ⟨?_⟩
    rw [← preimage_univ (f := p.finite j), ← Measure.map_apply hfin .univ, hmap, measure_univ]
  have : IsProbabilityMeasure (completedReferenceLaw c (p.scale j)) :=
    P1297.completedReference_probability c _
  let φ : Ω × MosaicMarks → PalmSample × MosaicMarks := Prod.map (p.finite j) id
  have hφ : Measurable φ := hfin.prodMap measurable_id
  have hφmap : (p.law.prod mosaicMarkLaw).map φ = (pairLaw (p.scale j)).prod mosaicMarkLaw := by
    rw [← hmap, ← Measure.map_prod_map _ _ hfin measurable_id, Measure.map_id]
  set V : Set (RawChartKey c × (Fin c.blocks → BlockSeeds)) := T ×ˢ univ with hVd
  have hV : MeasurableSet V := (to_countable T).measurableSet.prod .univ
  have hkey : Measurable fun z : PalmSample × MosaicMarks =>
      (rawChartKey c z.1 (p.scale j) z.2, allSeeds c z.1 (p.scale j) z.2) :=
    (P564.rawChartKey_measurable c (p.scale j)).prodMk (allSeeds_measurable c (p.scale j))
  have hgood := good_bound hE hc ht bound (hP j) hK hr (h2 _ g2) (h3 _ (hP j)) (a₃ := C₃)
    (v := C₃ * (ENNReal.ofReal (markUnit c (p.scale j)))⁻¹)
    (by rw [mul_assoc]; exact mul_le_of_le_one_right' (ENNReal.inv_mul_le_one _))
    (h4 _ g4) (h5 _ g5) V hV
  have hgm : MeasurableSet (goodSet c bound K (p.scale j) ∩
      {z | (rawChartKey c z.1 (p.scale j) z.2, allSeeds c z.1 (p.scale j) z.2) ∈ V}) :=
    (goodSet_measurable c bound K _).inter (hkey hV)
  rw [← hφmap, Measure.map_apply hφ hgm] at hgood
  have hR : ((completedReferenceLaw c (p.scale j)).prod (allSeedsLaw c)) V =
      completedReferenceLaw c (p.scale j) T := by
    rw [hVd, Measure.prod_prod, measure_univ, mul_one]
  rw [hR] at hgood
  have hev := P1115.event_measurable p c bound j hfin
  rw [finiteChartMeasure, Measure.restrict_apply' hev] at g1 ⊢
  calc _ ≤ (p.law.prod mosaicMarkLaw) (({z | ¬ InBounds c K (p.scale j) (p.finite j z.1) z.2} ∩
          finiteChartEvent p c bound j) ∪ φ ⁻¹' (goodSet c bound K (p.scale j) ∩
        {z | (rawChartKey c z.1 (p.scale j) z.2, allSeeds c z.1 (p.scale j) z.2) ∈ V})) := by
        refine measure_mono ?_
        rintro z ⟨hz, he⟩
        by_cases hb : InBounds c K (p.scale j) (p.finite j z.1) z.2
        · exact .inr ⟨⟨he.1, he.2, proper_of_realized c _ _ _ he.2, hb⟩, hz, mem_univ _⟩
        · exact .inl ⟨hb, he⟩
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (ε/2) + (ENNReal.ofReal (ε/2) + D * ENNReal.ofReal r *
          completedReferenceLaw c (p.scale j) T) :=
        add_le_add g1 (hgood.trans (add_le_add hDε le_rfl))
    _ = _ := by
        rw [← add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- `P1299.Gap2` along a sequence whose scales are all above 1. -/
theorem tail_large (h₁ : P1302.Gap1) (h₂ : P1302.Gap2) (h₃ : P1302.Gap3) (h₄ : P1302.Gap4)
    (h₅ : P1302.Gap5) (h₆ : P1302.Gap6) {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (F : LocalReaders) (L : BlockLimits Ω) (hex : IsBlockExtraction p F L) (c : FiniteChartCode)
    (hc : c.Separable) (bound : ℕ) (hP : ∀ j, 1 < p.scale j) {ε : ℝ} (hε : 0 < ε) :
    ∃ M > 0, ∀ᶠ j in atTop, finiteChartMeasure p c bound j {z |
      ENNReal.ofReal M < P1299.keyLikelihood p c bound j (finiteKey p c j z) ∨
      ∃ i, P1299.chunkScale c (P1299.keyPair c (p.scale j) (finiteKey p c j z)).1 i ≤ 0} ≤
        ENNReal.ofReal ε := by
  obtain ⟨C, hC, hdom⟩ := keys_dominated h₁ h₂ h₃ h₄ h₅ h₆ p F L hex c hc bound hP
    (ε := ε/3) (by positivity)
  obtain ⟨K, hK, htube⟩ := tubes_of h₁ h₂ p F L hex c hc hP bound (ε/3) (by positivity)
  set B : ℝ := C.toReal * (ε/3 + C.toReal) with hB
  have hB0 : 0 ≤ B := by positivity
  set M : ℝ := B / (ε/3) + 1 with hM
  have hM0 : 0 < M := by positivity
  have hsmall : C * ((ENNReal.ofReal (ε/3) + C) / ENNReal.ofReal M) ≤ ENNReal.ofReal (ε/3) := by
    have hCr : C = ENNReal.ofReal C.toReal := (ENNReal.ofReal_toReal hC).symm
    rw [hCr, ← ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_div_of_pos hM0, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_div_assoc', ← hB, div_le_iff₀ hM0, hM, mul_add, mul_div_cancel₀ _ (by positivity)]
    linarith
  refine ⟨M, hM0, ?_⟩
  filter_upwards [hdom, htube] with j hj ht
  have : IsProbabilityMeasure (completedReferenceLaw c (p.scale j)) :=
    P1297.completedReference_probability c _
  have hkey : Measurable (finiteKey p c j) := (P1115.Gap1_of Ω p hex.1 c bound j).1
  set α := (finiteChartMeasure p c bound j).map (finiteKey p c j) with hα
  have hαT : ∀ T : Set (RawChartKey c), α T =
      finiteChartMeasure p c bound j {z | finiteKey p c j z ∈ T} := fun T =>
    Measure.map_apply hkey (to_countable T).measurableSet
  have hq := large_quotient α (completedReferenceLaw c (p.scale j))
    (fun T => (hαT T).le.trans (hj T)) (ENNReal.ofReal_pos.2 hM0).ne' ENNReal.ofReal_ne_top
  rw [hαT] at hq
  have hlk : ∀ k, α {k} / completedReferenceLaw c (p.scale j) {k} =
      P1299.keyLikelihood p c bound j k := fun k => by rw [hαT]; rfl
  simp only [hlk, mem_ofPred_eq] at hq
  calc _ ≤ finiteChartMeasure p c bound j
        ({z | ENNReal.ofReal M < P1299.keyLikelihood p c bound j (finiteKey p c j z)} ∪
          {z | ¬ InBounds c K (p.scale j) (p.finite j z.1) z.2}) := by
        refine measure_mono ?_
        rintro z (hz | ⟨i, hi⟩)
        · exact .inl hz
        · refine .inr fun hb => ?_
          exact absurd hi (not_le.2 (chunkScale_pos (by linarith [hP j]) hK hb i))
    _ ≤ _ := measure_union_le _ _
    _ ≤ (ENNReal.ofReal (ε/3) + ENNReal.ofReal (ε/3)) + ENNReal.ofReal (ε/3) :=
        add_le_add (hq.trans (add_le_add le_rfl hsmall)) ht
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- `P1299.Gap2` from the six pieces of `P1302Plan`. Soundness of the code is not needed. -/
theorem Gap2_of_gaps (h₁ : P1302.Gap1) (h₂ : P1302.Gap2) (h₃ : P1302.Gap3) (h₄ : P1302.Gap4)
    (h₅ : P1302.Gap5) (h₆ : P1302.Gap6) : P1299.Gap2 := by
  intro Ω _ p F L hex c hc _ bound ε hε
  obtain ⟨n, hn⟩ := eventually_atTop.1 (hex.1.1.1.eventually_gt_atTop 1)
  obtain ⟨M, hM, h⟩ := tail_large h₁ h₂ h₃ h₄ h₅ h₆ (P563.padPrimary p n) (fun j => F (max n j)) L
    (P563.blockExtraction_pad p F L n hex) c hc bound (fun j => hn _ (le_max_left n j)) hε
  exact ⟨M, hM, (P563.pad_eventually n fun j => finiteChartMeasure p c bound j {z |
      ENNReal.ofReal M < P1299.keyLikelihood p c bound j (finiteKey p c j z) ∨
      ∃ i, P1299.chunkScale c (P1299.keyPair c (p.scale j) (finiteKey p c j z)).1 i ≤ 0} ≤
        ENNReal.ofReal ε).1 h⟩

#print axioms large_quotient
#print axioms keys_dominated
#print axioms Gap2_of_gaps
end CriticalFK.P1403
