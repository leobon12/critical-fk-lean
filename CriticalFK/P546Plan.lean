import CriticalFK.P546PlanDefs

/-! P546, plan: the covers of `I01.OrdinaryShortcutInput` and `I01.ShortcutTransfer_actual` from eight independent
gaps and named steps. Words: `P546PlanDefs`. Order of the constants: the engine gives q₀, κ; the cutoffs give a, b;
the domination gives q; then the extraction, the labels, the compact. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P546
open I01

/-- Edge mesh and closed attainability at all offsets (pp. 110, 157). Mesh: `NormalizedComparison` gives flag mesh and uniform convergence of the coordinates, so the
drawn edges in a compact of the chart become short. Attainability: a protected subsequence of budget t makes the value of each surrounding test (two small balls, a finite
union of rational balls around K inside V) at most t + η infinitely often; by the last clause of `IsOrdinaryExtraction` the values converge, so eventually.
Use: P516Sandwich and P571Codes (ports, codes), P502Reader (walkDraw), P373 (Protected). -/
def Gap1 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : OrdinaryData Ω), IsOrdinaryExtraction x → ∀ ξ : ℝ,
    ∀ᵐ ω ∂x.law, ∀ i : ℤ, S17.LocalEdgeMesh (x.passage ξ i) ω ∧
      S17.ClosedAttainability (x.passage ξ i) ω

/-- P8.1 for success events which are dominated by local functions of the fields, with products along disjoint annuli, constants before everything (pp. 139-142). Along one
ancestry the trial annuli are disjoint. Take P348 with the trivial catalogue, V = LocalPair × ℝ and the event u ≥ Φ i f: `exists_fix`, `Fix.badn_le`, `sum_cells`, `Fix.ref`
bound the sum over cells of the products by exp(-cN) under the reference law; `gauge_ac`, `to_one` and the hypothesis on μ pass this function of the fields to μ in probability;
then integrate the conditional bound. K is cut into small disks. The grid is invariant under integer translations, so every small disk may be put near 0 and q₀, κ do not
depend on K. No overlap bound is needed; who also does P568 or P557 should prove the version with `at least β N holes, overlap at most M` (`P348.sel`)
and derive this one. T is a success condition which reads the fields only. -/
def Gap2 : Prop :=
  ∃ q₀ κ : ℝ, 0 < q₀ ∧ 0 < κ ∧
    Engine q₀ κ

/-- The class of the local fields (pp. 18, 139). In a disk whose closure avoids the marks 0 and 1 the pair of fields of an ordinary extraction has the null sets of the gauge
prototype. Real field: law of the limit ≪ `ordinaryContinuumClass`, `state_ae` (P546Chart), `P46.sampledPlane_locallyAC`, a Gaussian height; imaginary field: the whole-plane field is
independent of the state (P513) and keeps its law under the Möbius map of the marks (`S43.WholePlaneMobius`, P13Rigid). Compare both with `S15.ordinaryPairLaw`:
P342 (exterior gauge), `S15.U8_2_localclass`. -/
def Gap3 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : OrdinaryData Ω), IsOrdinaryExtraction x →
    ∀ (c : ℂ) (ρ : ℝ), Metric.closedBall c ρ ⊆ (prototypeChart.1 : Set ℂ) →
      ∃ R : ℝ, Metric.closedBall c ρ ⊆ Metric.ball 0 R ∧
        (ordinaryFieldLaw x).map (fun ω => S16.localFields ⟨Metric.ball c ρ, Metric.isOpen_ball⟩ (ordinaryFields x ω)) ≪
          S15.prototypePairLaw ⟨Metric.ball c ρ, Metric.isOpen_ball⟩ R

/-- Reference cutoffs (pp. 139, 158, 160). For each tolerance there are a, b > 0 and a set T of local fields of large prototype probability on which, in every shell off the marks, crossing
the gap between hole and band costs at least a w, the attachment circle has internal diameter at most b w, and opposite faces of a permitted square are at least a w apart. The three
quantities are functions of the field in the annulus (locality), positive and finite almost surely (`length_metric`; the metric induces the plane topology; compactness of the
circle and of the squares of fixed width). Shells: conformal covariance with charge two, height 2 log r + i log 2, `S15.U8_2_conversion_metric`, `L2_10`. -/
def Gap4 : Prop :=
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∀ d δ : ℝ, 0 < d → 0 < δ → d + δ < (shellGeometry.outer - shellGeometry.inner) / 100 →
    ∀ ε : ℝ, 0 < ε → ∃ (a b : ℝ) (T : Set (S15.LocalPair trialWindow)), 0 < a ∧ 0 < b ∧ MeasurableSet T ∧
      S15.prototypePairLaw trialWindow 6 Tᶜ ≤ ENNReal.ofReal ε ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (x : OrdinaryData Ω), IsOrdinaryExtraction x →
        ∀ᵐ ω ∂ordinaryFieldLaw x, ∀ c, Clear prototypeChart.1 c → trialPair c (ordinaryFields x ω) ∈ T →
          S17.ReferenceCharge (x.metric ξ D ω.1) wideGeometry (actualShell c) a ξ.val ∧
          S17.ReferenceDiameter (x.metric ξ D ω.1) wideGeometry (actualShell c) b ξ.val ∧
          S17.ReferenceDiameter (x.metric ξ D ω.1) shellGeometry (actualShell c) b ξ.val ∧
          S17.FaceCharge (x.metric ξ D ω.1) shellGeometry (actualShell c) d δ a ξ.val

/-- Local domination, uniform in the extraction (pp. 134, 139-140, 159). For every ε there is q > 0 such that for every extraction and every event A of readings one family Φ of functions of
the local fields bounds the conditional probability of A in every shell off the marks, and has prototype mean at most ε at each label where A has prototype probability at most q.
Finitely many candidates with weights (`T7_24_family_actual`, local fields and private pool): Φ is the mean over the pool of the largest candidate probability; the smallest
weight is bounded below on most fields (this is done in P557Small: `listBad`, `le_listBad`, `mean_listBad`, `small_mean`; pattern of the readings: P557Kernels, P557Family). The kernel of a shell is one of the candidates: `OrdinaryKernelConversion` or `U8_2_conversion_actual`, `P8_7_actual`. Uniform: put a contrary
sequence on one input (`SurfaceFamilyExists`, `OrdinarySurfaceCompanion`; the law of limit and height is the same for all extractions). -/
def Gap5 : Prop :=
  ∀ ξ : ℝ, 0 < ξ → ∀ ε : ℝ, 0 < ε → ∃ q : ℝ, 0 < q ∧
    Domination ξ ε q

/-- Products given the fields, for finitely many disjoint ANNULI off the marks (pp. 127, 139-141, 151-153); `OrdinaryProfileProducts_actual` has disjoint balls only, and nested annuli do not
lie in disjoint balls. Given the full input the blocks of disjoint patches are independent (proof of `L7_20_product_actual` for `IsPatches` instead of balls); by `P8_7_actual`
(first clause) the kernels given the full input are those given the two fields; `OrdinarySurfaceCompanion` passes to the ordinary maps. Conditional independence then gives the
product of any bounds Ψ. The moved tests of a shell have support in a compact part of its annulus. -/
def Gap6 : Prop :=
  ∀ ξ : ℝ, 0 < ξ → ∀ (Ω : Type) [MeasurableSpace Ω] (x : OrdinaryExtractions Ω) (A : Set Reading),
    MeasurableSet A → ∀ C : Finset S15.GridCode, (∀ c ∈ C, Clear prototypeChart.1 c) →
    (∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → Disjoint (trialAnnulus c) (trialAnnulus c')) →
    ∀ Ψ : S15.GridCode → PlaneField × S10.AuxiliaryField → ℝ≥0∞, (∀ c ∈ C, AEMeasurable (Ψ c) ((ordinaryFieldLaw x.val).map (ordinaryFields x.val))) →
    (∀ c ∈ C, ∀ B, MeasurableSet B →
      ordinaryFieldLaw x.val (ordinaryFields x.val ⁻¹' B ∩ {ω | shellReading x.val ξ c ω ∈ A}) ≤
        ∫⁻ ω in ordinaryFields x.val ⁻¹' B, Ψ c (ordinaryFields x.val ω) ∂ordinaryFieldLaw x.val) →
    ∀ B, MeasurableSet B →
      ordinaryFieldLaw x.val (ordinaryFields x.val ⁻¹' B ∩ ⋂ c ∈ C, {ω | shellReading x.val ξ c ω ∈ A}) ≤
        ∫⁻ ω in ordinaryFields x.val ⁻¹' B, ∏ c ∈ C, Ψ c (ordinaryFields x.val ω) ∂ordinaryFieldLaw x.val

/-- Upper readings (pp. 157-158): a cheap winding of the prototype band is read by one closed test in a slightly larger band, and the moved test gives closed circuits in the wider band of the shell;
loop erasure is `S17.Splicing` (P502). Source: the winding passages of the tests (`S12.BufferedTest.Reads`, `loops`). The test is `P546.windingTest C A B` (P546Reads): no ports, C a finite union of
rational balls which contains the prototype band and lies inside the wide band, A in the hole, B outside. `P546Winding`: in the band `S12.Encloses` and `S17.Surrounds` are the same; `P546.loops_move`
moves the test. A is "lower profile > K₀" at this test: the test value is at most the sharp winding cost at every stage, so a reading in A gives liminf of that cost > K₀, which is the complement
of `UpperPrototype` (with the liminf, P1423). For the shell, not A gives walks of the moved test with cost at most K₀ w + ε at each slack, eventually, since the values converge (last clause of
`IsOrdinaryExtraction`). Constant K₀ on both sides; the shell reading is already divided by the weight. -/
def Gap7 : Prop :=
  ∀ ξ : ℝ, 0 < ξ → ∀ K₀ : ℝ, 0 < K₀ → ∃ A : Set Reading, MeasurableSet A ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (x : OrdinaryData Ω), IsOrdinaryExtraction x →
      (∀ i, ∀ᵐ ω ∂ordinaryFieldLaw x, prototypeReading x ξ i ω ∈ A →
        ω.1 ∉ S17.UpperPrototype (x.passage ξ) shellGeometry prototypeShell K₀ i) ∧
      ∀ᵐ ω ∂ordinaryFieldLaw x, ∀ c, Clear prototypeChart.1 c → shellReading x ξ c ω ∉ A →
        S17.UpperShell (x.passage ξ 0) ω.1 wideGeometry (actualShell c) K₀ ξ

/-- Lower and shortcut readings (pp. 157, 160-161). Lower: (`P557.code_between`, `RingTest.moved`, P571Codes) the test has ports at the radii 19/20 and 41/20 and a confinement between the bands; a crossing of the wide band contains
an accepted subwalk, an accepted walk contains a crossing of the prototype band (edge mesh); A is "lower profile < k", up to the slack of the test. Shortcut: the event is a closed condition
on countably many robust tests and the metric (`P373.certificate_iff`, compactness of the squares of fixed width d), so it is a Borel function of local field and profiles; both sides
scale by the weight of the label, and squares lie with distance δ inside the buffer. Metric: locality, conformal covariance. May assume `Gap1`'s two properties through its
proof or as a hypothesis of an own lemma. -/
def Gap8 : Prop :=
  (∀ ξ : ℝ, 0 < ξ → ∀ k : ℝ, 0 < k → ∃ A : Set Reading, MeasurableSet A ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (x : OrdinaryData Ω), IsOrdinaryExtraction x →
      (∀ i, ∀ᵐ ω ∂ordinaryFieldLaw x, prototypeReading x ξ i ω ∈ A →
        ω.1 ∉ S17.LowerPrototype (x.passage ξ) shellGeometry prototypeShell k i) ∧
      ∀ᵐ ω ∂ordinaryFieldLaw x, ∀ c, Clear prototypeChart.1 c → shellReading x ξ c ω ∉ A →
        S17.LowerShell (x.passage ξ 0) ω.1 wideGeometry (actualShell c) k ξ) ∧
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∀ d δ : ℝ, 0 < d → 0 < δ → d + δ < (shellGeometry.outer - shellGeometry.inner) / 100 →
    ∀ c₁ : ℝ≥0, ∃ A : Set Reading, MeasurableSet A ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (x : OrdinaryData Ω), IsOrdinaryExtraction x →
        (∀ i, ∀ᵐ ω ∂ordinaryFieldLaw x, prototypeReading x ξ.val i ω ∈ A →
          ω.1 ∈ S17.ShortcutEvent (x.passage ξ.val i) (x.metric ξ D) (S17.middle shellGeometry prototypeShell)
            (S17.buffer shellGeometry prototypeShell) (d * prototypeShell.radius) (δ * prototypeShell.radius) c₁) ∧
        ∀ᵐ ω ∂ordinaryFieldLaw x, ∀ c, Clear prototypeChart.1 c → shellReading x ξ.val c ω ∉ A →
          ¬ S17.RectangleShortcut (x.passage ξ.val 0) ω.1 (x.metric ξ D ω.1)
            (S17.middle shellGeometry (actualShell c)) (S17.buffer shellGeometry (actualShell c))
            (d * (actualShell c).radius) (δ * (actualShell c).radius) c₁

/-! ## Assembly -/

/-- The engine for one extraction and one event of readings. -/
theorem covers_of {q₀ κ : ℝ}
    (h2 : Engine q₀ κ)
    (h3 : Gap3) (h6 : Gap6) (hf : OrdinaryFieldExtension_repaired)
    {ξ : ℝ} (hξ : 0 < ξ) {q : ℝ}
    (h5 : Domination ξ q₀ q)
    {T : Set (S15.LocalPair trialWindow)} (hT : MeasurableSet T)
    (hTq : S15.prototypePairLaw trialWindow 6 Tᶜ ≤ ENNReal.ofReal q₀)
    {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryExtractions Ω) {A : Set Reading} (hA : MeasurableSet A)
    {event : ℤ → Set Ω} (hev : ∀ i, ∀ᵐ ω ∂ordinaryFieldLaw x.val, prototypeReading x.val ξ i ω ∈ A → ω.1 ∈ event i)
    {good : S15.GridCode → Ω → Prop}
    (hgood : ∀ᵐ ω ∂ordinaryFieldLaw x.val, ∀ c, Clear prototypeChart.1 c →
      trialPair c (ordinaryFields x.val ω) ∈ T → shellReading x.val ξ c ω ∉ A → good c ω.1)
    (I : Set ℕ) (G : ℕ → Finset ℤ) (hI : ∀ J, ∃ N ∈ I, J ≤ N)
    (hG : ∀ N ∈ I, S15.GoodLabels (1/10) N (G N) ∧ ∀ i ∈ G N, x.val.law (event i) ≤ ENNReal.ofReal q)
    (K : Set prototypeChart.1) (hK : IsCompact K) :
    Tendsto (fun N : ℕ => x.val.law {ω | ¬ TrialCover prototypeChart.1 (Subtype.val '' K) (G N)
      (Real.exp (-κ * N)) (fun c => good c ω)}) (atTop ⊓ Filter.principal I) (𝓝 0) := by
  have hx := x.property.1
  have hmap := (hf Ω x.val hx).2.1
  have : IsProbabilityMeasure (ordinaryFieldLaw x.val) := (hf Ω x.val hx).2.2.1.2.1
  have hF := fields_measurable hx
  obtain ⟨hbad, Φ, hΦm, hΦ1, hΦq, hΦ⟩ := h5 Ω x A hA
  have hprob : ∀ i, x.val.law (event i) ≤ ENNReal.ofReal q →
      ordinaryFieldLaw x.val {ω | prototypeReading x.val ξ i ω ∈ A} ≤ ENNReal.ofReal q := by
    intro i hi
    calc _ ≤ ordinaryFieldLaw x.val (Prod.fst ⁻¹' event i) := measure_mono_ae (hev i)
      _ ≤ (ordinaryFieldLaw x.val).map Prod.fst (event i) := Measure.le_map_apply measurable_fst.aemeasurable _
      _ ≤ _ := by rw [hmap]; exact hi
  have h := h2 (OrdinaryFieldSample Ω) (ordinaryFieldLaw x.val) (ordinaryFields x.val) hF
    (prototypeChart.1 : Set ℂ) prototypeChart.1.2 (h3 Ω x.val hx) Φ T
    (fun c => {ω | shellReading x.val ξ c ω ∈ A}) hΦm hΦ1 hT hTq hbad
    (fun C hC hd B hB => h6 ξ hξ Ω x A hA C hC hd (fun c F => Φ (actualShell c).label (trialPair c F))
      (fun c _ => ((hΦm _).comp (trialPair_measurable c)).aemeasurable) (fun c hc B hB => hΦ c (hC c hc) B hB) B hB)
    I G hI (fun N hN => ⟨(hG N hN).1, fun i hi => hΦq i (hprob i ((hG N hN).2 i hi))⟩)
    (Subtype.val '' K) (hK.image continuous_subtype_val) (by rintro _ ⟨z, -, rfl⟩; exact z.2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le) fun N => ?_
  refine (law_le_extension hf hx _).trans (measure_mono_ae ?_)
  filter_upwards [hgood] with ω hω hn hc
  exact hn (hc.mono fun c hcl hp => hω c hcl hp.1 hp.2)

theorem good_event {ξ : ℝ} {Ω : Type} [MeasurableSpace Ω] {E : ℤ → Set Ω} {A : Set Reading} {x : OrdinaryData Ω}
    (h : ∀ i, ∀ᵐ ω ∂ordinaryFieldLaw x, prototypeReading x ξ i ω ∈ A → ω.1 ∉ E i) :
    ∀ i, ∀ᵐ ω ∂ordinaryFieldLaw x, prototypeReading x ξ i ω ∈ A → ω.1 ∈ (E i)ᶜ := h

theorem OrdinaryShortcutInput_plan (h1 : CriticalFK.P546.Gap1) (h2 : CriticalFK.P546.Gap2)
    (h3 : CriticalFK.P546.Gap3) (h4 : CriticalFK.P546.Gap4) (h5 : CriticalFK.P546.Gap5)
    (h6 : CriticalFK.P546.Gap6) (h7 : CriticalFK.P546.Gap7) (h8 : CriticalFK.P546.Gap8)
    (hr : CriticalFK.I01.PrimalReaders) (h9 : CriticalFK.S01.P2_9)
    (hf : CriticalFK.I01.OrdinaryFieldExtension_repaired) : CriticalFK.I01.OrdinaryShortcutInput := by
  intro ξ D hD
  obtain ⟨q₀, κ, hq₀, hκ, he⟩ := h2
  obtain ⟨a, b, T, ha, hb, hT, hTq, hcut⟩ := h4 ξ D hD (1/1000) (1/1000) (by norm_num) (by norm_num)
    (by norm_num [shellGeometry]) q₀ hq₀
  obtain ⟨q, hq, hdom⟩ := h5 ξ.val ξ.property q₀ hq₀
  refine ⟨min q (1/16), a, b, by positivity, (min_le_right _ _).trans_lt (by norm_num), ha, hb, ?_⟩
  intro Ω _ x
  have hx := x.property.1
  have hqq : ENNReal.ofReal (min q (1/16)) ≤ ENNReal.ofReal q := ENNReal.ofReal_le_ofReal (min_le_left _ _)
  refine ⟨hx.2.1, metric_measurable hx hD, band, fun i => ⟨units hx _ i, reader hx _ i, splicing hr _ _ i⟩, ?_,
    x.property.2 ξ D hD, wideGeometry, shellGeometry_wider, κ, hκ, ?_⟩
  · filter_upwards [length_metric h9 hx hD, h1 Ω x.val hx ξ.val] with ω h h'
    exact ⟨h, h'⟩
  intro I G hI K hK
  have hbd : (1/2 : ℝ) ≤ wideGeometry.inner - wideGeometry.clearance := by norm_num [wideGeometry]
  have hen : wideGeometry.enlargement ≤ 5 := by norm_num [wideGeometry]
  constructor
  · intro K₀ hK₀ hG
    obtain ⟨A, hA, hsem⟩ := h7 ξ.val ξ.property K₀ hK₀
    obtain ⟨hs1, hs2⟩ := hsem Ω x.val hx
    have hc := covers_of he h3 h6 hf ξ.property hdom hT hTq x hA (good_event hs1)
      (good := fun c ω => S17.UpperShell (x.val.passage ξ.val 0) ω wideGeometry (actualShell c) K₀ ξ.val ∧
        S17.ReferenceCharge (x.val.metric ξ D ω) wideGeometry (actualShell c) a ξ.val)
      (by filter_upwards [hs2, hcut Ω x.val hx] with ω h h' c hcl hT' hA'
          exact ⟨h c hcl hA', (h' c hcl hT').1⟩)
      I G hI (fun N hN => ⟨(hG N hN).1, fun i hi => ((hG N hN).2 i hi).trans hqq⟩) K hK
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc (fun _ => bot_le) fun N => ?_
    refine measure_mono fun ω hn hc' => hn ?_
    obtain ⟨S, hS1, hS2, hS3⟩ := hc'.shells wideGeometry hbd hen
    refine ⟨S, hS1, hS2, fun s hs => ?_⟩
    obtain ⟨c, rfl, hp⟩ := hS3 s hs
    exact hp
  · intro k hk hG
    obtain ⟨A, hA, hsem⟩ := h8.1 ξ.val ξ.property k hk
    obtain ⟨hs1, hs2⟩ := hsem Ω x.val hx
    have hc := covers_of he h3 h6 hf ξ.property hdom hT hTq x hA (good_event hs1)
      (good := fun c ω => S17.LowerShell (x.val.passage ξ.val 0) ω wideGeometry (actualShell c) k ξ.val ∧
        S17.ReferenceDiameter (x.val.metric ξ D ω) wideGeometry (actualShell c) b ξ.val)
      (by filter_upwards [hs2, hcut Ω x.val hx] with ω h h' c hcl hT' hA'
          exact ⟨h c hcl hA', (h' c hcl hT').2.1⟩)
      I G hI (fun N hN => ⟨(hG N hN).1, fun i hi => ((hG N hN).2 i hi).trans hqq⟩) K hK
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc (fun _ => bot_le) fun N => ?_
    refine measure_mono fun ω hn hc' => hn ?_
    obtain ⟨S, hS1, hS2, hS3⟩ := hc'.shells wideGeometry hbd hen
    refine ⟨S, hS1, hS2, fun s hs => ?_⟩
    obtain ⟨c, rfl, hp⟩ := hS3 s hs
    exact hp

/-- The closed circuits of `Gap7` are not used here. -/
theorem ShortcutTransfer_actual_plan (h2 : CriticalFK.P546.Gap2) (h3 : CriticalFK.P546.Gap3)
    (h4 : CriticalFK.P546.Gap4) (h5 : CriticalFK.P546.Gap5) (h6 : CriticalFK.P546.Gap6)
    (h8 : CriticalFK.P546.Gap8) (hf : CriticalFK.I01.OrdinaryFieldExtension_repaired) :
    CriticalFK.I01.ShortcutTransfer_actual := by
  intro ξ D hD Ω _ x d δ hd hδ hdδ c₁
  obtain ⟨q₀, κ, hq₀, hκ, he⟩ := h2
  obtain ⟨a, b, T, ha, hb, hT, hTq, hcut⟩ := h4 ξ D hD d δ hd hδ hdδ q₀ hq₀
  obtain ⟨q, hq, hdom⟩ := h5 ξ.val ξ.property q₀ hq₀
  have hx := x.property.1
  have hqq : ENNReal.ofReal (min q (1/2)) ≤ ENNReal.ofReal q := ENNReal.ofReal_le_ofReal (min_le_left _ _)
  refine ⟨a, b, min q (1/2), κ, ha, hb, by positivity, (min_le_right _ _).trans_lt (by norm_num), hκ, ?_⟩
  intro I G hI hG K hK
  obtain ⟨A, hA, hsem⟩ := h8.2 ξ D hD d δ hd hδ hdδ c₁
  obtain ⟨hs1, hs2⟩ := hsem Ω x.val hx
  have hc := covers_of he h3 h6 hf ξ.property hdom hT hTq x hA hs1
    (good := fun c ω => S17.ReferenceDiameter (x.val.metric ξ D ω) shellGeometry (actualShell c) b ξ.val ∧
      S17.FaceCharge (x.val.metric ξ D ω) shellGeometry (actualShell c) d δ a ξ.val ∧
      ¬ S17.RectangleShortcut (x.val.passage ξ.val 0) ω (x.val.metric ξ D ω)
        (S17.middle shellGeometry (actualShell c)) (S17.buffer shellGeometry (actualShell c))
        (d * (actualShell c).radius) (δ * (actualShell c).radius) c₁)
    (by filter_upwards [hs2, hcut Ω x.val hx] with ω h h' c hcl hT' hA'
        exact ⟨(h' c hcl hT').2.2.1, (h' c hcl hT').2.2.2, h c hcl hA'⟩)
    I G hI (fun N hN => ⟨(hG N hN).1, fun i hi => ((hG N hN).2 i hi).trans hqq⟩) K hK
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc (fun _ => bot_le) fun N => ?_
  refine measure_mono fun ω hn hc' => hn ?_
  obtain ⟨S, hS1, hS2, hS3⟩ := hc'.shells shellGeometry (by norm_num [shellGeometry]) (by norm_num [shellGeometry])
  refine ⟨S, hS1, hS2, fun s hs => ?_⟩
  obtain ⟨c, rfl, hp⟩ := hS3 s hs
  exact hp

#print axioms OrdinaryShortcutInput_plan
#print axioms ShortcutTransfer_actual_plan
end CriticalFK.P546
