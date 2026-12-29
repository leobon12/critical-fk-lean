import CriticalFK.P590Spot
import CriticalFK.P590Cut
import CriticalFK.P1664Final
import CriticalFK.P1160

/-! P590: the kept disks of a chart, with the numbers inside, are dominated by critical disks, for random size
and for exactly n+1 edges. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P590
open I01 S03 S48 P659 P1664 P967
open P1160 (Window)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}

/-- The point with numbers of its own, exactly n+1 edges. -/
theorem exact_fallback {n : ℕ} {P : ℝ} (hz : pairLaw P (P594.sizeSet n) ≠ 0) (ht : pairLaw P (P594.sizeSet n) ≠ ⊤)
    (e k i : ℕ) {A : Set FanInput} (hA : MeasurableSet A) :
    exactPalmLaw n P {x | ((P480.ptF,fun q => augmentationSeed x.2.1.2
      [e,k,i,q.1.val,Encodable.encode q.2.1] q.2.2) : FanInput) ∈ A} ≤ fanLaw 0 A := by
  let f : SeedKey → SeedKey := fun q => (5,[e,k,i,q.1.val,Encodable.encode q.2.1],q.2.2)
  have hf : Function.Injective f := by
    rintro ⟨a, l, j⟩ ⟨a', l', j'⟩ h
    simp only [f, Prod.mk.injEq, List.cons.injEq, true_and, and_true, Encodable.encode_inj] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rw [Fin.ext h1, h2, h3]
  have hS : MeasurableSet {v : Seeds | ((P480.ptF,v) : FanInput) ∈ A} := measurable_prodMk_left hA
  have key := P1302.fresh f hf P (P594.sizeSet n) _ hS
  have e0 : fanLaw 0 A = seedsLaw {v : Seeds | ((P480.ptF,v) : FanInput) ∈ A} := by
    rw [show fanLaw 0 = (P480.crit 0).prod seedsLaw from rfl, Measure.prod_apply hA,
      P800.crit_zero_eq, lintegral_dirac]
    rfl
  rw [P594.exact_eq hz ht, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply' (P594.measurableSet_size n), e0]
  calc _ ≤ (pairLaw P (P594.sizeSet n))⁻¹ * (pairLaw P (P594.sizeSet n) *
        seedsLaw {v : Seeds | ((P480.ptF,v) : FanInput) ∈ A}) := by
        refine mul_le_mul_right (le_trans (measure_mono (t := {x | x ∈ P594.sizeSet n ∧
          (fun a => P562.palmTape x (f a)) ∈ {v : Seeds | ((P480.ptF,v) : FanInput) ∈ A}})
          fun x hx => ⟨hx.2, hx.1⟩) (key.trans ?_)) _
        refine mul_le_mul_left (measure_mono (t := P594.sizeSet n) ?_) _
        rintro x ⟨u, hu, -⟩
        exact hu
    _ = _ := by rw [← mul_assoc, ENNReal.inv_mul_cancel hz ht, one_mul]

/-- For fixed marks. -/
theorem exact_marks {m : ℝ} (hm : 1 < m) : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (c : FiniteChartCode) (b : Fin c.blocks) (i : ℕ) (L : ℝ) (A : Set FanInput), MeasurableSet A →
      ∀ t : ℝ≥0∞, (∀ n : ℕ, (n:ℝ) ≤ L → fanLaw n A ≤ t) → ∀ z : MosaicMarks,
      exactPalmLaw n (unitScale n) {x | (x,z) ∈ hits c b i (unitScale n) L A ∧ ∀ s, Window m (unitScale n) s (readCode x)} ≤
        (2 + Fintype.card (Name c.key.requests i) * K) * t := by
  obtain ⟨K, hK, h⟩ := exact_spot (P1714.Gap2_of P1713.Gap1_of) P1716.Gap4_of hm
  obtain ⟨C, hC, h'⟩ := size_inv
  refine ⟨K, hK, ?_⟩
  filter_upwards [h, h'] with n h3 ⟨hz, ht, _⟩ c b i L A hA t hAt z
  by_cases hL : 0 ≤ L
  · have hcov : {x | ((x,z) ∈ hits c b i (unitScale n) L A ∧ ∀ s, Window m (unitScale n) s (readCode x)) ∧ x.2.2.2 = false} ⊆
        {x | ((P480.ptF,fun k => augmentationSeed x.2.1.2
          [Encodable.encode c,b.val,i,k.1.val,Encodable.encode k.2.1] k.2.2) : FanInput) ∈ A} ∪
        {x | 0 < palmBlue x ∧ ((P480.ptF,K24.shownTape (Encodable.encode c) b.val i x) : FanInput) ∈ A} ∪
        ⋃ κ : Name c.key.requests i, (spotEvent (P1664.sideOf (nameAddress c.key.requests κ))
          (rulesOf (nameAddress c.key.requests κ)) (fun _ => nameSpot (unitScale n) c.key.requests z κ)
          (fun n => (n:ℝ) ≤ L) A ∩
          {x | Window m (unitScale n) (P1664.sideOf (nameAddress c.key.requests κ)) (readCode x)}) := by
      rintro x ⟨⟨hx, hw⟩, hbit⟩
      rcases hits_cover c b i (unitScale n) L A z ⟨hx, hbit⟩ with h | h
      · exact Or.inl h
      · obtain ⟨κ, h⟩ := mem_iUnion.1 h
        exact Or.inr (mem_iUnion.2 ⟨κ, h, hw _⟩)
    have h0 := hAt 0 (by simpa using hL)
    refine (measure_mono_ae (t := _) ((K24.exact_bit_ae n (unitScale n)).mono fun x hx h => hcov ⟨h, hx⟩)).trans ((measure_union_le _ _).trans ?_)
    rw [add_mul, two_mul]
    refine add_le_add ((measure_union_le _ _).trans (add_le_add ((exact_fallback hz ht _ _ _ hA).trans h0) ((K24.exact_shown_fallback hz ht _ _ _ hA).trans h0))) ?_
    refine (measure_iUnion_fintype_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (K * t) fun κ _ => ?_).trans (le_of_eq ?_)
    · exact h3 _ _ _ (fun _ => name_legal (unitScale n) c.key.requests z κ) _ A hA t hAt
    · rw [nsmul_eq_mul, Finset.card_univ, mul_assoc]
  · have : {x | (x,z) ∈ hits c b i (unitScale n) L A ∧ ∀ s, Window m (unitScale n) s (readCode x)} = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => hL (le_trans (Nat.cast_nonneg _) hx.1.2.1)
    rw [this, measure_empty]
    exact zero_le

/-- Both sides of the central ring are of the order of the scale. -/
theorem windows_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {n : ℕ → ℕ}
    (hp : IsUnitPrimaryExtraction n p) (hf : ∀ j, Measurable (p.finite j)) (ε : ℝ≥0∞) (hε : 0 < ε) : ∃ m : ℝ, 1 < m ∧ ∀ᶠ j in atTop,
      p.law {ω | ¬ ∀ s, Window m (p.scale j) s (readCode (p.finite j ω))} ≤ ε := by
  have pp : IsProbabilityMeasure p.law := hp.2.2.2.1.1
  have hw : ∀ᵐ ω ∂p.law, ∀ j, palmWeight (p.scale j) (p.finite j ω) ≠ 0 := ae_all_iff.2 fun j => by
    have h := P1160.exact_weight (n j) (p.scale j)
    rw [← (hp.2.2.1 j).2] at h
    exact ae_of_ae_map (hf j).aemeasurable h
  let W (N j : ℕ) (ω : Ω) : Prop := ∀ s, Window ((N:ℝ)+2) (p.scale j) s (readCode (p.finite j ω))
  have mW : ∀ N j, MeasurableSet {ω | W N j ω} := fun N j =>
    (readCode_measurable.comp (hf j)) (MeasurableSet.of_discrete (s := {c : P191.CutCode | ∀ s, Window ((N:ℝ)+2) (p.scale j) s c}))
  let S (N : ℕ) : Set Ω := {ω | ∃ j ≥ N, ¬ W N j ω}
  have mS : ∀ N, MeasurableSet (S N) := fun N => by
    have : S N = ⋃ j, ⋃ (_ : j ≥ N), {ω | W N j ω}ᶜ := by ext ω; simp [S]
    rw [this]
    exact .iUnion fun j => .iUnion fun _ => (mW N j).compl
  have mono : ∀ N M j ω, N ≤ M → W N j ω → W M j ω := by
    intro N M j ω h hw s
    have h' : (N:ℝ) + 2 ≤ M + 2 := by have : (N:ℝ) ≤ M := by exact_mod_cast h
                                      linarith
    have h0 : (0:ℝ) < N + 2 := by positivity
    exact ⟨(inv_anti₀ h0 h').trans (hw s).1, (hw s).2.trans h'⟩
  have anti : Antitone S := fun N M h ω ⟨j, hj, hn⟩ => ⟨j, h.trans hj, fun hw => hn (mono N M j ω h hw)⟩
  have hlim := tendsto_measure_iInter_atTop (μ := p.law) (fun N => (mS N).nullMeasurableSet) anti ⟨0, measure_ne_top _ _⟩
  have h0 : p.law (⋂ N, S N) = 0 := by
    refine measure_mono_null (t := {ω | ¬ ((P1374.Base p ω ∧ ∀ A, P1160.Good (P1160.val (p.limit ω) A)) ∧
      ∀ j, palmWeight (p.scale j) (p.finite j ω) ≠ 0)}) (fun ω hω hg => ?_)
      (ae_iff.1 ((P1160.exact_base h1 h3 hp).and hw))
    obtain ⟨⟨g, hG⟩, hx⟩ := hg
    change ω ∈ ⋂ N, S N at hω
    have hr := P1160.perimeter_pos hG []
    have ht := (P1160.read_tendsto g.scale hx g.node hr false []).1
    set r := (p.limit ω).perimeter []
    obtain ⟨M, hM⟩ := exists_nat_ge (max (2*r) (2/r))
    have h4 : ∀ᶠ j in atTop, W M j ω := by
      have h5 : ∀ s, ∀ᶠ j in atTop, r/2 < ((codeDisk (readCode (p.finite j ω)) !s).1 : ℝ) / p.scale j ∧
          ((codeDisk (readCode (p.finite j ω)) !s).1 : ℝ) / p.scale j < 2*r := fun s =>
        (ht (!s)).eventually (Ioo_mem_nhds (by linarith) (by linarith))
      filter_upwards [h5 false, h5 true] with j a1 a2 s
      have h6 : ((M:ℝ)+2)⁻¹ ≤ r/2 := by
        rw [inv_le_comm₀ (by positivity) (by positivity), inv_div]
        exact ((le_max_right _ _).trans hM).trans (by linarith)
      have h7 : 2*r ≤ (M:ℝ)+2 := ((le_max_left _ _).trans hM).trans (by linarith)
      cases s
      · exact ⟨h6.trans a1.1.le, a1.2.le.trans h7⟩
      · exact ⟨h6.trans a2.1.le, a2.2.le.trans h7⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 h4
    obtain ⟨j, hj, hn⟩ : ω ∈ S (max M N) := mem_iInter.1 hω (max M N)
    exact hn (mono M _ j ω (le_max_left _ _) (hN j ((le_max_right _ _).trans hj)))
  rw [h0] at hlim
  obtain ⟨N, hN⟩ := (hlim.eventually (ge_mem_nhds hε)).exists
  refine ⟨N+2, by have : (0:ℝ) ≤ N := Nat.cast_nonneg _
                  linarith, ?_⟩
  filter_upwards [eventually_ge_atTop N] with j hj
  exact (measure_mono (t := S N) fun ω hω => ⟨j, hj, hω⟩).trans hN

/-- **The kept disks**, both kinds. -/
theorem payload_disks (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem)
    (hp : P965.Extraction p) (hm : HasMosaicLimits p) (c : FiniteChartCode) (bound : ℕ) (b : Fin c.blocks) (i : ℕ)
    (K : ℝ) (η : ℝ≥0∞) (hη : 0 < η) :
      ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ᶠ j in atTop, ∀ A : Set S48.FanInput, MeasurableSet A →
        ∀ t : ℝ≥0∞, (∀ n : ℕ, (n:ℝ) ≤ K * p.scale j → S48.fanLaw n A ≤ t) →
        finiteChartMeasure p c bound j {z |
          ((blockDiskAt (actualBlockAtom c b (p.finite j z.1) (p.scale j) z.2) i).1.1 : ℝ) ≤
            K * p.scale j ∧
          ((blockDiskAt (actualBlockAtom c b (p.finite j z.1) (p.scale j) z.2) i).1,
            actualBlockSeeds c b (p.finite j z.1) (p.scale j) z.2 i) ∈ A} ≤ η + C * t := by
  rcases hp with hp | ⟨n, hp⟩
  · exact P1664.Gap4_of Ω p ⟨hp, hm⟩ c bound b i K η hη
  have hy := hyp_of h1 h3 (Or.inr ⟨n, hp⟩) hm
  have pp := hy.prob
  have := P551.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  obtain ⟨C₀, h00, hC₀, hle⟩ := chart_le p c bound
  obtain ⟨m, hm1, hwin⟩ := windows_ae h1 h3 hp hy.meas (η / C₀) (ENNReal.div_pos hη.ne' hC₀)
  obtain ⟨Q, hQ, hex⟩ := exact_marks hm1
  let R : Set MosaicMarks := univ ×ˢ P551.rankBox (mosaicRequests c.key.requests).length bound
  have hR : mosaicMarkLaw R < ∞ := by
    have hbox := Measure.count_apply_lt_top.mpr
      (P551.rankBox_finite (mosaicRequests c.key.requests).length bound)
    simpa [R, mosaicMarkLaw, Measure.prod_prod] using hbox
  have hRm : MeasurableSet R := MeasurableSet.univ.prod (Set.to_countable _).measurableSet
  refine ⟨(2 + Fintype.card (Name c.key.requests i) * Q) * mosaicMarkLaw R,
    ENNReal.mul_ne_top (by finiteness) hR.ne, ?_⟩
  filter_upwards [hwin, hp.1.eventually hex] with j k1 k2 A hA t ht
  have hs : p.scale j = unitScale (n j) := by rw [hp.2.1]; rfl
  obtain ⟨hf, hmap⟩ := hp.2.2.1 j
  let Bad : Set Ω := {ω | ¬ ∀ s, Window m (p.scale j) s (readCode (p.finite j ω))}
  let V : Set PalmSample := {x | ∀ s, Window m (p.scale j) s (readCode x)}
  have hV : MeasurableSet V := readCode_measurable
    (MeasurableSet.of_discrete (s := {c : P191.CutCode | ∀ s, Window m (p.scale j) s c}))
  let G : Set (PalmSample × MosaicMarks) := (hits c b i (p.scale j) (K * p.scale j) A ∩ univ ×ˢ R) ∩ V ×ˢ univ
  have hG : MeasurableSet G := ((hits_measurable c b i _ _ hA).inter (MeasurableSet.univ.prod hRm)).inter
    (hV.prod .univ)
  have hg : Measurable fun z : Ω × MosaicMarks => (p.finite j z.1,z.2) :=
    (hf.comp measurable_fst).prodMk measurable_snd
  have hE : MeasurableSet (finiteChartEvent p c bound j) := P1115.event_measurable p c bound j hf
  have key : finiteChartMeasure p c bound j ((fun z : Ω × MosaicMarks => (p.finite j z.1,z.2)) ⁻¹' G) ≤
      (2 + Fintype.card (Name c.key.requests i) * Q) * mosaicMarkLaw R * t := by
    unfold finiteChartMeasure
    refine (Measure.restrict_apply_le _ _).trans ?_
    rw [Measure.prod_apply_symm (hg hG)]
    calc _ ≤ ∫⁻ z, R.indicator (fun _ => (2 + Fintype.card (Name c.key.requests i) * Q) * t) z
            ∂mosaicMarkLaw := by
          refine lintegral_mono fun z => ?_
          by_cases hz : z ∈ R
          · rw [indicator_of_mem hz]
            refine le_trans ?_ (k2 c b i (K * p.scale j) A hA t ht z)
            rw [← hs, ← hmap]
            refine le_trans (measure_mono fun ω hω => ?_) (Measure.le_map_apply hf.aemeasurable _)
            exact ⟨hω.1.1, hω.2.1⟩
          · rw [indicator_of_notMem hz]
            refine le_of_eq (measure_mono_null (t := ∅) (fun ω hω => hz hω.1.2.2) measure_empty)
      _ = (2 + Fintype.card (Name c.key.requests i) * Q) * t * mosaicMarkLaw R := by
          rw [lintegral_indicator hRm, setLIntegral_const]
      _ = _ := mul_right_comm _ _ _
  have hon : ∀ᵐ z ∂finiteChartMeasure p c bound j, z ∈ finiteChartEvent p c bound j := ae_restrict_mem hE
  refine le_trans (measure_mono_ae (t := {z | z.1 ∈ Bad} ∪
    (fun z : Ω × MosaicMarks => (p.finite j z.1,z.2)) ⁻¹' G) ?_) ((measure_union_le _ _).trans (add_le_add ?_ key))
  · filter_upwards [hon] with z hz hzA
    by_cases hb : z.1 ∈ Bad
    · exact Or.inl hb
    · exact Or.inr ⟨⟨⟨hz.2, hzA.1, hzA.2⟩, mem_univ _, mem_univ _, hz.1.1.1, hz.1.2⟩, not_not.1 hb, mem_univ _⟩
  · refine (hle j Bad).trans ((mul_le_mul_right k1 _).trans (le_of_eq ?_))
    exact ENNReal.mul_div_cancel h00 hC₀

end CriticalFK.P590
