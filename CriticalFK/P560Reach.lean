import CriticalFK.P560Soft
import CriticalFK.P560Runs
import CriticalFK.P1159
import CriticalFK.P599Cut
import CriticalFK.P1300Marks

/-! P560: the limits of an extraction, of random size or of exact size, are limits of runs; so rules for runs give Borel maps. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P560
open I01 P1163

/-- The two kinds of extractions. -/
def Kind {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) : Prop :=
  IsMarkedPrimaryExtraction p ∨ ∃ n, IsUnitPrimaryExtraction n p

/-- Typical limit trees are fine. The Borel set is needed for the Borel maps. -/
def FineTrees : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), Kind p →
    ∃ D : Set S12.PrimaryInput, MeasurableSet D ∧ (∀ t ∈ D, Extra t) ∧ ∀ᵐ ω ∂p.law, (p.limit ω).tree ∈ D

/-- Sources of fresh callers stay away from zero, up to small mass; sweeps and terminals of a chart have positive durations. -/
def Quality : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), Kind p →
    (∀ (a : S12.Address) (ε : ℝ≥0∞), 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, p.law {ω | ¬ SeedGap (p.finite j ω) a δ} ≤ ε) ∧
    ∀ c : FiniteChartCode, c.Separable → ∀ᵐ z ∂allChartMeasure p c, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop,
      LongParts c (finiteChartCut c (p.finite j z.1) (p.scale j) z.2) δ

section Facts
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}

theorem Kind.basic (h : Kind p) : IsProbabilityMeasure p.law ∧ Measurable (fun ω => (p.limit ω).tree) ∧ Tendsto p.scale atTop atTop ∧
    (∀ j, Measurable (p.finite j)) ∧ PrimaryLabels p ∧ ExplorationMesh p ∧ ∀ᵐ ω ∂p.law, ∀ j, palmWeight (p.scale j) (p.finite j ω) ≠ 0 := by
  rcases h with ⟨h, -⟩ | ⟨n, h⟩
  · refine ⟨h.2.2.1.1, h.2.2.1.2.1, h.1, fun j => (h.2.1 j).2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, ae_all_iff.2 fun j => ?_⟩
    have h1 := P1160.free_weight (p.scale j)
    rw [← (h.2.1 j).2.2] at h1
    exact ae_of_ae_map (h.2.1 j).2.1.aemeasurable h1
  · refine ⟨h.2.2.2.1.1, h.2.2.2.1.2.1, ?_, fun j => (h.2.2.1 j).1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, ae_all_iff.2 fun j => ?_⟩
    · rw [h.2.1]
      exact (tendsto_atTop_mono (fun k => le_max_right (2 : ℝ) (S03.B (k + 1)))
        (P70.B_tendsto.comp (tendsto_add_atTop_nat 1))).comp h.1
    · have h1 := P1160.exact_weight (n j) (p.scale j)
      rw [← (h.2.2.1 j).2] at h1
      exact ae_of_ae_map (h.2.2.1 j).1.aemeasurable h1

theorem Kind.nice (h : Kind p) (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) :
    ∀ᵐ ω ∂p.law, ∀ a, P1159.Nice (P1160.val (p.limit ω) a) := by
  rcases h with h | ⟨n, h⟩
  · exact P1159.raw_has P1159.fanHas_nice P1159.nice_null h1 h3 h
  · exact P1159.exact_has P1159.fanHas_nice P1159.nice_null h1 h3 h

theorem val_eq (L : PrimaryLimit) (a : S12.Address) : P1160.val L a = niceVal L.tree a := by
  unfold P1160.val niceVal; rw [P1160.perimeter_start]

theorem niceVal_measurable (a : S12.Address) : Measurable fun t : S12.PrimaryInput => niceVal t a :=
  (P1311.start_measurable.comp (measurable_pi_apply [])).prodMk
    (P1160.part_continuous.measurable.comp (P661.nodePart_continuous.measurable.comp (measurable_pi_apply a)))

/-- Typical limit trees lie in a Borel set of fine trees. -/
theorem Kind.fine (h : Kind p) (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hF : FineTrees) :
    ∃ D : Set S12.PrimaryInput, MeasurableSet D ∧ (∀ t ∈ D, Fine t) ∧ ∀ᵐ ω ∂p.law, (p.limit ω).tree ∈ D := by
  obtain ⟨D, m1, d1, d2⟩ := hF Ω p h
  obtain ⟨hp, mt, -⟩ := h.basic
  set ν : Measure S12.PrimaryInput := p.law.map fun ω => (p.limit ω).tree
  have hn : ∀ a, NullMeasurableSet {t | P1159.Nice (niceVal t a)} ν := fun a =>
    (P1159.nice_null (ν.map fun t => niceVal t a)).preimage ((niceVal_measurable a).quasiMeasurePreserving ν)
  have hN : NullMeasurableSet {t | ∀ a, P1159.Nice (niceVal t a)} ν := by
    have e : {t | ∀ a, P1159.Nice (niceVal t a)} = ⋂ a, {t | P1159.Nice (niceVal t a)} := by ext; simp
    rw [e]; exact .iInter hn
  have ha : ∀ᵐ t ∂ν, t ∈ {t | ∀ a, P1159.Nice (niceVal t a)} := by
    rw [ae_iff]
    change ν {t | ∀ a, P1159.Nice (niceVal t a)}ᶜ = 0
    rw [Measure.map_apply₀ mt.aemeasurable hN.compl]
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 (h.nice h1 h3))
    exact fun hc => hω fun a => by rw [← val_eq]; exact hc a
  obtain ⟨E, hE, mE, eE⟩ := hN.exists_measurable_subset_ae_eq
  have hE' : ∀ᵐ t ∂ν, t ∈ E := by
    filter_upwards [ha, eE] with t t1 t2
    exact (iff_of_eq t2).2 t1
  refine ⟨D ∩ E, m1.inter mE, fun t ht => ?_, ?_⟩
  · have h5 := hE ht.2
    refine ⟨?_, h5, d1 t ht.1⟩
    refine P1159.treeGood_of (L := P1159.limitOf t) fun A => ?_
    rw [val_eq]; exact h5 A
  · filter_upwards [d2, ae_of_ae_map mt.aemeasurable hE'] with ω o1 o2 using ⟨o1, o2⟩

end Facts

theorem measurable_rootDuration : Measurable rootDuration := by
  have h : Measurable fun v : Unit ⊕ S12.PrimaryNode => Sum.elim (fun _ => (0 : ℝ≥0∞)) (fun v => v.2.2.2.2.1) v :=
    measurable_const.sumElim measurable_snd.snd.snd.snd.fst
  have e : rootDuration = fun T => Sum.elim (fun _ => (0 : ℝ≥0∞)) (fun v => v.2.2.2.2.1) (T []) := by
    funext T; unfold rootDuration; cases T [] <;> rfl
  rw [e]
  exact h.comp (measurable_pi_apply _)

theorem longParts_measurable (c : FiniteChartCode) (δ : ℝ) : MeasurableSet {C : ChartCut c | LongParts c C δ} := by
  have h1 : ∀ i, Measurable fun C : ChartCut c => C.1.2.1 i := fun i => (measurable_pi_apply i).comp measurable_fst.snd.fst
  have h2 : ∀ (b : Option (Fin c.blocks)) (i : ℕ), Measurable fun C : ChartCut c => rootDuration (C.2.2 b i) := fun b i =>
    measurable_rootDuration.comp ((measurable_pi_apply i).comp ((measurable_pi_apply b).comp measurable_snd.snd))
  have e : {C : ChartCut c | LongParts c C δ} = (⋂ i, ⋂ (_ : i < c.key.schema.sweeps), {C | δ ≤ C.1.2.1 i}) ∩
      ⋂ b, ⋂ i, ⋂ (_ : TermIndex c b i), {C | ENNReal.ofReal δ ≤ rootDuration (C.2.2 b i)} := by
    ext C; simp [LongParts]
  rw [e]
  exact (MeasurableSet.iInter fun i => .iInter fun _ => measurableSet_le measurable_const (h1 i)).inter
    (.iInter fun b => .iInter fun i => .iInter fun _ => measurableSet_le measurable_const (h2 b i))

theorem LongParts.mono {c : FiniteChartCode} {C : ChartCut c} {δ δ' : ℝ} (h : LongParts c C δ) (hd : δ' ≤ δ) : LongParts c C δ' :=
  ⟨fun i hi => hd.trans (h.1 i hi), fun b i hb => (ENNReal.ofReal_le_ofReal hd).trans (h.2 b i hb)⟩

/-- The tree and the cut of the sample number j. -/
def treeCut {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (c : FiniteChartCode) (j : ℕ) (z : Ω × MosaicMarks) :
    S12.PrimaryInput × ChartCut c :=
  (finitePrimary (p.finite j z.1) (p.scale j) (pairAreaUnit (p.scale j)), finiteChartCut c (p.finite j z.1) (p.scale j) z.2)

def limitTreeCut {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (L : BlockLimits Ω) (c : FiniteChartCode)
    (z : Ω × MosaicMarks) : S12.PrimaryInput × ChartCut c := ((p.limit z.1).tree, L.cut c z)

theorem weakLimit_map {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [TopologicalSpace.PseudoMetrizableSpace Y] {μ : ℕ → Measure X} {ν : Measure X} (h : S03.WeakLimit μ ν) (π : C(X, Y)) (hπ : Measurable π) :
    S03.WeakLimit (fun j => (μ j).map π) (ν.map π) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun j => Measure.isFiniteMeasure_map _ _, Measure.isFiniteMeasure_map _ _, fun φ => ?_⟩
  simp only [integral_map hπ.aemeasurable φ.continuous.measurable.aestronglyMeasurable]
  exact h3 (φ.compContinuous π)

/-- **Almost every limit of an extraction is the limit of a run.** -/
theorem reached {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω} (h : Kind p) (hb : F.Borel)
    (hL : ActualBlockLimits p F L) (hB : ChartCutBorel) (hR : BlockReadoutBorel) (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem)
    (hF : FineTrees) (hQ : Quality) {c : FiniteChartCode} (hc : c.Separable) :
    ∃ R : Set (S12.PrimaryInput × ChartCut c), MeasurableSet R ∧ (∀ v ∈ R, ∃ P x m, Run c P x m v.1 v.2) ∧
      ∀ᵐ z ∂allChartMeasure p c, limitTreeCut p L c z ∈ R := by
  obtain ⟨hp, mt, hs, mf, hlab, hmesh, hwt⟩ := h.basic
  obtain ⟨D, mD, hD, aD⟩ := h.fine h1 h3 hF
  obtain ⟨qs, ql⟩ := hQ Ω p h
  have i1 := (P591.cut_nice c).borel
  have i2 := (P591.cut_nice c).metric
  have i3 := (P591.cut_nice c).second
  have i4 := (P591.input_nice).borel
  have i5 := (P591.input_nice).metric
  have i6 := (P591.input_nice).second
  have := P599.Cut.markLaw_sfinite
  have mfin : ∀ P : ℝ, Measurable fun x : PalmSample => finitePrimary x P (pairAreaUnit P) := fun P =>
    Measurable.of_eval fun a => P505.finitePrimary_measurable P (pairAreaUnit P) a
  have mcut : ∀ j, Measurable fun z : Ω × MosaicMarks => finiteChartCut c (p.finite j z.1) (p.scale j) z.2 := fun j =>
    P599.Cut.cut_comp hB c (p.scale j) ((mf j).comp measurable_fst) measurable_snd
  have mG : ∀ j, Measurable (treeCut p c j) := fun j => ((mfin _).comp ((mf j).comp measurable_fst)).prodMk (mcut j)
  have mF : Measurable (limitTreeCut p L c) := (mt.comp measurable_fst).prodMk (hL.2.1 c)
  let K : ℕ → ℕ → Set (Ω × MosaicMarks) := fun n j => {z | 1 < p.scale j ∧ palmWeight (p.scale j) (p.finite j z.1) ≠ 0 ∧
    (p.finite j z.1, z.2) ∈ P1159.samples p.scale c n j}
  let Q : ℕ → ℕ → ℕ → Set (Ω × MosaicMarks) := fun κ r j => match κ with
    | 0 => {z | LongParts c (finiteChartCut c (p.finite j z.1) (p.scale j) z.2) (1 / ((r : ℝ) + 1))}
    | a + 1 => {z | SeedGap (p.finite j z.1) (P594.addr a) (1 / ((r : ℝ) + 1))}
  have key : ∀ bound, ∃ ρ : ℕ → ℕ → ℕ, ∀ᵐ z ∂limitChartMeasure p c bound,
      limitTreeCut p L c z ∈ ⋃ i, reach (treeCut p c) (finiteChartEvent p c bound) K Q (ρ i) := by
    intro bound
    obtain ⟨e1, e2, e3, e4, -⟩ := hL.2.2 c bound
    have e2' : (p.law.prod mosaicMarkLaw) (stableChartEvent p c bound) ≠ ∞ := isFiniteMeasure_restrict.1 e2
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
    refine reach_ae e1 e2' (fun z hz => hz) hm mG mF hw (K := K) (Q := Q) ?_ ?_ ?_
    · intro n
      filter_upwards [ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae hmesh), ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae hwt),
        ae_restrict_mem₀ e1] with z z1 z2 z3
      have z4 : ∀ᶠ j in atTop, z ∈ finiteChartEvent p c bound j := z3
      filter_upwards [hs.eventually_gt_atTop 1, P1159.in_samples p z1.2.2.2.1 (z4.mono fun j hj => hj.2) n] with j j1 j2
      exact ⟨j1, z2 j, j2⟩
    · rintro n n' j hn z ⟨z1, z2, z3, z4, z5⟩
      refine ⟨z1, z2, z3, z4, fun a ha => P1159.balanced_mono (by linarith) ?_ (z5 a (ha.trans hn))⟩
      have : (n : ℝ) ≤ n' := by exact_mod_cast hn
      gcongr
    · intro κ ε hε
      cases κ with
      | zero =>
        refine mass_of_ae e1 e2' (fun z hz => hz) hm (Q := fun r j => Q 0 r j) (fun r j => mcut j (longParts_measurable c _)) ?_ ?_ ε hε
        · intro r r' j hr z hz
          refine LongParts.mono hz ?_
          have : (r : ℝ) ≤ r' := by exact_mod_cast hr
          gcongr
        · filter_upwards [(ae_allCharts p c _).1 (ql c hc) bound] with z ⟨δ, d0, d1⟩
          obtain ⟨r, hr⟩ := exists_nat_one_div_lt d0
          exact ⟨r, d1.mono fun j hj => hj.mono hr.le⟩
      | succ a =>
        have hM := P1300.bounded_finite c bound
        set M := mosaicMarkLaw {m | boundedChartMarks c bound m} with hMd
        obtain ⟨ε', h0, hε'⟩ : ∃ ε' : ℝ≥0∞, 0 < ε' ∧ ε' * M ≤ ε := by
          refine ⟨ε / (M + 1), ENNReal.div_pos hε.ne' (ENNReal.add_ne_top.2 ⟨hM.ne, ENNReal.one_ne_top⟩), ?_⟩
          calc ε / (M + 1) * M ≤ ε / (M + 1) * (M + 1) := by gcongr; exact le_self_add
            _ = ε := ENNReal.div_mul_cancel (by simp) (ENNReal.add_ne_top.2 ⟨hM.ne, ENNReal.one_ne_top⟩)
        obtain ⟨δ, d0, d1⟩ := qs (P594.addr a) ε' h0
        obtain ⟨r, hr⟩ := exists_nat_one_div_lt d0
        refine ⟨r, d1.mono fun j hj => ?_⟩
        calc (p.law.prod mosaicMarkLaw) (finiteChartEvent p c bound j \ Q (a + 1) r j)
            ≤ (p.law.prod mosaicMarkLaw) ({ω | ¬ SeedGap (p.finite j ω) (P594.addr a) δ} ×ˢ {m | boundedChartMarks c bound m}) := by
              refine measure_mono fun z hz => ⟨fun hc => hz.2 fun d hd hf => hr.le.trans (hc d hd hf), hz.1.1⟩
          _ = p.law {ω | ¬ SeedGap (p.finite j ω) (P594.addr a) δ} * M := Measure.prod_prod _ _
          _ ≤ ε' * M := by gcongr
          _ ≤ ε := hε'
  choose ρ hρ using key
  refine ⟨(⋃ bound, ⋃ i, reach (treeCut p c) (finiteChartEvent p c bound) K Q (ρ bound i)) ∩ Prod.fst ⁻¹' D,
    (MeasurableSet.iUnion fun bound => .iUnion fun i => (reach_closed _ _ _ _ _).measurableSet).inter (measurable_fst mD), ?_, ?_⟩
  · rintro ⟨t, C⟩ ⟨hv, ht⟩
    obtain ⟨bound, hv⟩ := mem_iUnion.1 hv
    obtain ⟨i, hv⟩ := mem_iUnion.1 hv
    obtain ⟨J, w, hJ, hw, hq, hlim⟩ := reach_seq hv
    have ht1 : Tendsto (fun n => finitePrimary (p.finite (J n) (w n).1) (p.scale (J n)) (pairAreaUnit (p.scale (J n)))) atTop (𝓝 t) :=
      (continuous_fst.tendsto _).comp hlim
    have ht2 : Tendsto (fun n => finiteChartCut c (p.finite (J n) (w n).1) (p.scale (J n)) (w n).2) atTop (𝓝 C) :=
      (continuous_snd.tendsto _).comp hlim
    refine ⟨fun n => p.scale (J n), fun n => p.finite (J n) (w n).1, fun n => (w n).2, hD t ht, ?_, fun n => (hw n).2.1,
      fun n => (hw n).2.2.2.1, fun n => (hw n).2.2.1, fun n => (hw n).2.2.2.2.1, ⟨_, by positivity, hq 0⟩, fun a => ?_, ht2⟩
    · exact P1159.seq_of (P := p.scale) (w := fun n => (p.finite (J n) (w n).1, (w n).2)) hs hJ (fun n => (hw n).2.2.2) ht1
    · have := hq (Encodable.encode a + 1)
      have e : P594.addr (Encodable.encode a) = a := Denumerable.ofNat_encode a
      simp only [Q, e] at this
      exact ⟨_, by positivity, this⟩
  · refine (ae_allCharts p c _).2 fun bound => ?_
    have h5 : ∀ᵐ z ∂limitChartMeasure p c bound, (p.limit z.1).tree ∈ D :=
      ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae aD)
    filter_upwards [hρ bound, h5] with z z1 z2 using ⟨mem_iUnion.2 ⟨bound, z1⟩, z2⟩

end CriticalFK.P560
#print axioms CriticalFK.P560.reached
