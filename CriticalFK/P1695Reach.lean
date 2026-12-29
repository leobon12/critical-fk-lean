import CriticalFK.P1695Tame
import CriticalFK.P1695Exhaust

/-! P1695: almost every limit of an extraction is the limit of a repaired run: the proof of `P560.reached` with one more class. The limit tree of
the sample and its marks lie in a closed set of pairs in general position; along the sequence this pair converges, for a subsequence. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1695
open I01 S08 P1153 P1163 P560

theorem gauge (X : Type*) [TopologicalSpace X] [TopologicalSpace.PseudoMetrizableSpace X] : ∃ d : X → X → ℝ,
    (∀ (f : ℕ → X) t, Tendsto f atTop (𝓝 t) → Tendsto (fun n => d (f n) t) atTop (𝓝 0)) ∧
    ∀ (a b : ℕ → X) t, Tendsto a atTop (𝓝 t) → Tendsto (fun n => d (a n) (b n)) atTop (𝓝 0) → Tendsto b atTop (𝓝 t) := by
  let := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  exact ⟨dist, fun f t h => tendsto_iff_dist_tendsto_zero.1 h, fun a b t h h' => h.congr_dist h'⟩

theorem ranks_finite (N bound : ℕ) : {l : List ℕ | l.length = N ∧ ∀ i ∈ l, i ≤ bound}.Finite := by
  refine ((List.finite_length_eq (Fin (bound + 1)) N).image (List.map Fin.val)).subset ?_
  rintro l ⟨h1, h2⟩
  refine ⟨l.attach.map fun i => ⟨i.1, Nat.lt_succ_of_le (h2 i.1 i.2)⟩, by simpa using h1, ?_⟩
  simp

theorem shape_length {c : FiniteChartCode} {bound : ℕ} {m : MosaicMarks} (h : boundedChartMarks c bound m) :
    m.2 ∈ {l : List ℕ | l.length = (mosaicRequests c.key.requests).length ∧ ∀ i ∈ l, i ≤ bound} := ⟨h.1.1, h.2⟩

/-- **Almost every limit of an extraction is the limit of a repaired run.** -/
theorem reached' {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω} (h : Kind p) (hb : F.Borel)
    (hL : ActualBlockLimits p F L) (hB : ChartCutBorel) (hR : BlockReadoutBorel) (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem)
    (hF : FineTrees') (hQ : Quality) {c : FiniteChartCode} (hc : c.Separable) :
    ∃ R : Set (S12.PrimaryInput × ChartCut c), MeasurableSet R ∧ (∀ v ∈ R, ∃ P x m, Run' c P x m v.1 v.2) ∧
      ∀ᵐ z ∂allChartMeasure p c, limitTreeCut p L c z ∈ R := by
  obtain ⟨hp, mt, hs, mf, hlab, hmesh, hwt⟩ := h.basic
  obtain ⟨D, mD, hD, aD⟩ := h.fine h1 h3 hF.fine
  obtain ⟨D', mD', hD', aD'⟩ := hF Ω p h
  obtain ⟨qs, ql⟩ := hQ Ω p h
  have i1 := (P591.cut_nice c).borel
  have i2 := (P591.cut_nice c).metric
  have i3 := (P591.cut_nice c).second
  have i4 := (P591.input_nice).borel
  have i5 := (P591.input_nice).metric
  have i6 := (P591.input_nice).second
  have := P599.Cut.markLaw_sfinite
  obtain ⟨d, d1, d2⟩ := gauge S12.PrimaryInput
  have mfin : ∀ P : ℝ, Measurable fun x : PalmSample => finitePrimary x P (pairAreaUnit P) := fun P =>
    Measurable.of_eval fun a => P505.finitePrimary_measurable P (pairAreaUnit P) a
  have mcut : ∀ j, Measurable fun z : Ω × MosaicMarks => finiteChartCut c (p.finite j z.1) (p.scale j) z.2 := fun j =>
    P599.Cut.cut_comp hB c (p.scale j) ((mf j).comp measurable_fst) measurable_snd
  have mG : ∀ j, Measurable (treeCut p c j) := fun j => ((mfin _).comp ((mf j).comp measurable_fst)).prodMk (mcut j)
  have mF : Measurable (limitTreeCut p L c) := (mt.comp measurable_fst).prodMk (hL.2.1 c)
  let ψ : Ω × MosaicMarks → S12.PrimaryInput × Seeds := fun z => ((p.limit z.1).tree, z.2.1)
  have mψ : Measurable ψ := (mt.comp measurable_fst).prodMk measurable_snd.fst
  let K : ℕ → ℕ → Set (Ω × MosaicMarks) := fun n j => {z | 1 < p.scale j ∧ palmWeight (p.scale j) (p.finite j z.1) ≠ 0 ∧
    (p.finite j z.1, z.2) ∈ P1159.samples p.scale c n j ∧
    d (finitePrimary (p.finite j z.1) (p.scale j) (pairAreaUnit (p.scale j))) (p.limit z.1).tree < 1 / ((n : ℝ) + 1) ∧
    -(1 / ((n : ℝ) + 1)) < d (finitePrimary (p.finite j z.1) (p.scale j) (pairAreaUnit (p.scale j))) (p.limit z.1).tree ∧
    ∀ q, z.2.1 q ∈ Icc (0 : ℝ) 1}
  let Q : (ℕ → Set (S12.PrimaryInput × Seeds)) → ℕ → ℕ → ℕ → Set (Ω × MosaicMarks) := fun Γ κ r j => match κ with
          | 0 => {z | LongParts c (finiteChartCut c (p.finite j z.1) (p.scale j) z.2) (1 / ((r : ℝ) + 1))}
          | 1 => {z | ψ z ∈ Γ r}
          | a + 2 => {z | SeedGap (p.finite j z.1) (P594.addr a) (1 / ((r : ℝ) + 1))}
  have key : ∀ bound, ∃ (Γ : ℕ → Set (S12.PrimaryInput × Seeds)) (ρ : ℕ → ℕ → ℕ), (∀ r, IsClosed (Γ r) ∧ Γ r ⊆ tameSet) ∧
      ∀ᵐ z ∂limitChartMeasure p c bound, limitTreeCut p L c z ∈ ⋃ i, reach (treeCut p c) (finiteChartEvent p c bound) K
        (Q Γ) (ρ i) := by
    intro bound
    obtain ⟨e1, e2, e3, e4, -⟩ := hL.2.2 c bound
    have e2' : (p.law.prod mosaicMarkLaw) (stableChartEvent p c bound) ≠ ∞ := isFiniteMeasure_restrict.1 e2
    have fin : IsFiniteMeasure (limitChartMeasure p c bound) := e2
    have ha : ∀ᵐ q ∂(limitChartMeasure p c bound).map ψ, q ∈ tameSet :=
      (ae_map_iff mψ.aemeasurable tameSet_measurable).2 (ae_restrict_of_ae (tame_ae h h1 h3))
    obtain ⟨Γ, g1, g2, g3⟩ := exhaust ((limitChartMeasure p c bound).map ψ) tameSet_measurable ha
    have g3 := ae_of_ae_map mψ.aemeasurable g3
    refine ⟨Γ, ?_⟩
    have jm : ∀ j, Measurable (finiteJointAt p F c j) := fun j =>
      P599.Cut.joint_mk c ((mfin _).comp ((mf j).comp measurable_fst))
        (fun b => P599.Cut.pair_comp hR c b (p.scale j) (F j c b) (hb j c b) ((mf j).comp measurable_fst) measurable_snd) (mcut j)
    have jM : Measurable (limitJointAt p L c) :=
      (mt.comp measurable_fst).prodMk (Measurable.prodMk (Measurable.of_eval fun b => hL.1 c b) (hL.2.1 c))
    have hm := P1159.mass_tendsto jm jM e3 e2 e4
    let π : C(BlockJoint c, S12.PrimaryInput × ChartCut c) := ⟨fun q => (q.1, q.2.2), continuous_fst.prodMk continuous_snd.snd⟩
    have hπ : Measurable π := measurable_fst.prodMk measurable_snd.snd
    have hw := weakLimit_map (Y := S12.PrimaryInput × ChartCut c) e4 π hπ
    have w1 : ∀ j, (finiteChartJoint p F c bound j).map π = ((p.law.prod mosaicMarkLaw).restrict (finiteChartEvent p c bound j)).map (treeCut p c j) :=
      fun j => Measure.map_map hπ (jm j)
    have w2 : (limitChartJoint p L c bound).map π = ((p.law.prod mosaicMarkLaw).restrict (stableChartEvent p c bound)).map (limitTreeCut p L c) :=
      Measure.map_map hπ jM
    simp only [w1, w2] at hw
    refine Exists.imp (fun ρ hρ => ⟨g1, hρ⟩) (reach_ae e1 e2' (fun z hz => hz) hm mG mF hw (K := K) (Q := Q Γ) ?_ ?_ ?_)
    · intro n
      have s0 : ∀ᵐ u : Seeds ∂seedsLaw, ∀ q, u q ∈ Icc (0 : ℝ) 1 :=
        (ae_all_iff.2 P958.coordinate_range).mono fun u hu q => ⟨(hu q).1, (hu q).2.le⟩
      have s2 : ∀ᵐ m : MosaicMarks ∂mosaicMarkLaw, ∀ q, m.1 q ∈ Icc (0 : ℝ) 1 := Measure.quasiMeasurePreserving_fst.ae s0
      have s1 : ∀ᵐ z ∂p.law.prod mosaicMarkLaw, ∀ q, z.2.1 q ∈ Icc (0 : ℝ) 1 := Measure.quasiMeasurePreserving_snd.ae s2
      filter_upwards [ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae hmesh), ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae hwt),
        ae_restrict_mem₀ e1, ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae hlab), ae_restrict_of_ae s1] with z z1 z2 z3 z5 z6
      have z4 : ∀ᶠ j in atTop, z ∈ finiteChartEvent p c bound j := z3
      have z7 := d1 _ _ (tendsto_pi_nhds.2 fun a => (z5 a).2.2.2)
      have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      filter_upwards [hs.eventually_gt_atTop 1, P1159.in_samples p z1.2.2.2.1 (z4.mono fun j hj => hj.2) n,
        z7.eventually_lt_const hn, z7.eventually_const_lt (neg_lt_zero.2 hn)] with j j1 j2 j3 j4
      exact ⟨j1, z2 j, j2, j3, j4, z6⟩
    · rintro n n' j hn z ⟨z1, z2, ⟨z3, z4, z5⟩, z6, z7, z8⟩
      have h0 : 1 / ((n' : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
        have : (n : ℝ) ≤ n' := by exact_mod_cast hn
        gcongr
      exact ⟨z1, z2, ⟨z3, z4, fun a ha => P1159.balanced_mono (by linarith) h0 (z5 a (ha.trans hn))⟩, z6.trans_le h0, by linarith, z8⟩
    · intro κ ε hε
      match κ with
      | 0 =>
        refine mass_of_ae e1 e2' (fun z hz => hz) hm
          (Q := fun r j => {z | LongParts c (finiteChartCut c (p.finite j z.1) (p.scale j) z.2) (1 / ((r : ℝ) + 1))})
          (fun r j => mcut j (longParts_measurable c _)) ?_ ?_ ε hε
        · intro r r' j hr z hz
          refine LongParts.mono hz ?_
          have : (r : ℝ) ≤ r' := by exact_mod_cast hr
          gcongr
        · filter_upwards [(ae_allCharts p c _).1 (ql c hc) bound] with z ⟨δ, d0, d1⟩
          obtain ⟨r, hr⟩ := exists_nat_one_div_lt d0
          exact ⟨r, d1.mono fun j hj => hj.mono hr.le⟩
      | 1 =>
        exact mass_of_ae e1 e2' (fun z hz => hz) hm (Q := fun r _ => {z | ψ z ∈ Γ r}) (fun r j => mψ (g1 r).1.measurableSet)
          (fun r r' j hr z hz => g2 hr hz) (g3.mono fun z ⟨r, hr⟩ => ⟨r, .of_forall fun _ => hr⟩) ε hε
      | a + 2 =>
        have hM := P1300.bounded_finite c bound
        set M := mosaicMarkLaw {m | boundedChartMarks c bound m} with hMd
        obtain ⟨ε', h0, hε'⟩ : ∃ ε' : ℝ≥0∞, 0 < ε' ∧ ε' * M ≤ ε := by
          refine ⟨ε / (M + 1), ENNReal.div_pos hε.ne' (ENNReal.add_ne_top.2 ⟨hM.ne, ENNReal.one_ne_top⟩), ?_⟩
          calc ε / (M + 1) * M ≤ ε / (M + 1) * (M + 1) := by gcongr; exact le_self_add
            _ = ε := ENNReal.div_mul_cancel (by simp) (ENNReal.add_ne_top.2 ⟨hM.ne, ENNReal.one_ne_top⟩)
        obtain ⟨δ, d0, d1⟩ := qs (P594.addr a) ε' h0
        obtain ⟨r, hr⟩ := exists_nat_one_div_lt d0
        refine ⟨r, d1.mono fun j hj => ?_⟩
        calc (p.law.prod mosaicMarkLaw) (finiteChartEvent p c bound j \ {z | SeedGap (p.finite j z.1) (P594.addr a) (1 / ((r : ℝ) + 1))})
            ≤ (p.law.prod mosaicMarkLaw) ({ω | ¬ SeedGap (p.finite j ω) (P594.addr a) δ} ×ˢ {m | boundedChartMarks c bound m}) := by
              refine measure_mono fun z hz => ⟨fun hc => hz.2 fun d hd hf => hr.le.trans (hc d hd hf), hz.1.1⟩
          _ = p.law {ω | ¬ SeedGap (p.finite j ω) (P594.addr a) δ} * M := Measure.prod_prod _ _
          _ ≤ ε' * M := by gcongr
          _ ≤ ε := hε'
  choose Γ ρ hΓ hρ using key
  refine ⟨(⋃ bound, ⋃ i, reach (treeCut p c) (finiteChartEvent p c bound) K (Q (Γ bound)) (ρ bound i)) ∩ Prod.fst ⁻¹' (D ∩ D'),
    (MeasurableSet.iUnion fun bound => .iUnion fun i => (reach_closed _ _ _ _ _).measurableSet).inter (measurable_fst (mD.inter mD')), ?_, ?_⟩
  · rintro ⟨t, C⟩ ⟨hv, ht, ht'⟩
    obtain ⟨bound, hv⟩ := mem_iUnion.1 hv
    obtain ⟨i, hv⟩ := mem_iUnion.1 hv
    obtain ⟨J, w, hJ, hw, hq, hlim⟩ := reach_seq hv
    have ht1 : Tendsto (fun n => finitePrimary (p.finite (J n) (w n).1) (p.scale (J n)) (pairAreaUnit (p.scale (J n)))) atTop (𝓝 t) :=
      (continuous_fst.tendsto _).comp hlim
    have ht2 : Tendsto (fun n => finiteChartCut c (p.finite (J n) (w n).1) (p.scale (J n)) (w n).2) atTop (𝓝 C) :=
      (continuous_snd.tendsto _).comp hlim
    -- the limit trees of the samples converge too
    have ht3 : Tendsto (fun n => (p.limit (w n).1).tree) atTop (𝓝 t) := by
      refine d2 _ _ _ ht1 ?_
      have h5 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using h5.neg) h5 (fun n => (hw n).2.2.2.2.2.1.le) fun n => (hw n).2.2.2.2.1.le
    -- the marks converge along a subsequence
    have hcomp : IsCompact ((univ.pi fun _ : SeedKey => Icc (0 : ℝ) 1) ×ˢ
        (Encodable.encode '' {l : List ℕ | l.length = (mosaicRequests c.key.requests).length ∧ ∀ i ∈ l, i ≤ bound})) :=
      (isCompact_univ_pi fun _ => isCompact_Icc).prod ((ranks_finite _ _).image _).isCompact
    obtain ⟨⟨u, r⟩, ⟨-, l, -, hl⟩, φ, hφ, hu⟩ := hcomp.tendsto_subseq (x := fun n => ((w n).2.1, Encodable.encode (w n).2.2))
      fun n => ⟨fun q _ => (hw n).2.2.2.2.2.2 q, _, shape_length (hw n).1.1, rfl⟩
    have hφ' := hφ.tendsto_atTop
    have hu1 : Tendsto (fun n => (w (φ n)).2.1) atTop (𝓝 u) := (continuous_fst.tendsto _).comp hu
    have hu2 : ∀ᶠ n in atTop, Encodable.encode (w (φ n)).2.2 = r := by
      have := (continuous_snd.tendsto _).comp hu
      rw [nhds_discrete] at this
      exact tendsto_pure.1 this
    have hT : (t, u) ∈ tameSet := by
      have h6 : Tendsto (fun n => ψ (w (φ n))) atTop (𝓝 (t, u)) := (ht3.comp hφ').prodMk_nhds hu1
      exact (hΓ bound _).2 ((hΓ bound _).1.mem_of_tendsto h6 (hφ'.eventually (hq 1)))
    refine ⟨fun n => p.scale (J (φ n)), fun n => p.finite (J (φ n)) (w (φ n)).1, fun n => (w (φ n)).2,
      ⟨hD t ht, ?_, fun n => (hw _).2.1, fun n => (hw _).2.2.2.1.1, fun n => (hw _).2.2.1, fun n => (hw _).2.2.2.1.2.1,
        ⟨_, by positivity, hφ'.eventually (hq 0)⟩, fun a => ?_, ht2.comp hφ'⟩, (hD' t ht').2, (u, l), ?_, hu1, tame_of hT⟩
    · have h7 := P1159.seq_of (P := p.scale) (w := fun n => (p.finite (J n) (w n).1, (w n).2)) hs hJ (fun n => (hw n).2.2.2.1) ht1
      exact ⟨h7.scale.comp hφ', fun a => (h7.node a).comp hφ', fun a ε hε => hφ'.eventually (h7.ring a ε hε)⟩
    · have := hφ'.eventually (hq (Encodable.encode a + 2))
      have e : P594.addr (Encodable.encode a) = a := Denumerable.ofNat_encode a
      refine ⟨1 / ((ρ bound i (Encodable.encode a + 2) : ℝ) + 1), by positivity, this.mono fun n hn => ?_⟩
      have hn' : SeedGap (p.finite (J (φ n)) (w (φ n)).1) (P594.addr (Encodable.encode a)) _ := hn
      rwa [e] at hn'
    · exact hu2.mono fun n hn => Encodable.encode_injective (hn.trans hl.symm)
  · refine (ae_allCharts p c _).2 fun bound => ?_
    have h5 : ∀ᵐ z ∂limitChartMeasure p c bound, (p.limit z.1).tree ∈ D ∩ D' :=
      ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae (aD.and aD'))
    filter_upwards [hρ bound, h5] with z z1 z2 using ⟨mem_iUnion.2 ⟨bound, z1⟩, z2⟩

end CriticalFK.P1695
#print axioms CriticalFK.P1695.reached'
