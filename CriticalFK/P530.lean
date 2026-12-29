import CriticalFK.P530Select
import CriticalFK.P546Clauses
import CriticalFK.I01StatementsOrdinaryShortcutData

/-! P530: measurable selection of prototype shortcuts, and common numerical cutoffs of their lengths. -/
noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P530
open I01

abbrev mid : Set prototypeChart.1 := S17.middle shellGeometry prototypeShell
abbrev buf : Set prototypeChart.1 := S17.buffer shellGeometry prototypeShell

theorem isOpen_buf : IsOpen buf := by
  have hc : Continuous fun z : prototypeChart.1 => dist z.1 prototypeShell.center := by fun_prop
  exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)

theorem isCompact_mid : IsCompact mid := by
  let T : Set ℂ := {z | (4 / 3 : ℝ) ≤ dist z 10 ∧ dist z 10 ≤ 5 / 3}
  have hc : Continuous fun z : ℂ => dist z 10 := by fun_prop
  have hcl : IsClosed T := (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)
  have hT : IsCompact T :=
    (isCompact_closedBall (10 : ℂ) (5 / 3)).of_isClosed_subset hcl fun z hz => hz.2
  have hsub : T ⊆ range (Subtype.val : prototypeChart.1 → ℂ) := fun z hz =>
    ⟨⟨z, P546.band.2.2.2 (by
      have : dist z 10 ≤ 4 := hz.2.trans (by norm_num)
      simpa [shellGeometry, prototypeShell] using this)⟩, rfl⟩
  have h : mid = Subtype.val ⁻¹' T := by
    ext z
    simp only [mid, S17.middle, T, shellGeometry, prototypeShell, mem_ofPred_eq, mem_preimage]
    norm_num
  rw [h]
  exact (Topology.IsInducing.subtypeVal.isCompact_preimage_iff hsub).2 hT

theorem mid_subset : mid ⊆ buf := by
  rintro z ⟨h1, h2⟩
  change _ < _ ∧ _ < _
  norm_num [shellGeometry, prototypeShell] at h1 h2 ⊢
  exact ⟨by linarith, by linarith⟩

instance : Nonempty prototypeChart.1 := ⟨⟨_, prototypeChart.2.2⟩⟩

variable {Ω : Type} [MeasurableSpace Ω]

theorem event_null [StandardBorelSpace Ω] (h9 : S01.P2_9) {x : OrdinaryData Ω}
    (hx : IsOrdinaryExtraction x) {ξ : Ioi (0 : ℝ)} {D : ST2.DGMetric} (hD : ST2.IsCriticalDG ξ D)
    {d δ : ℝ} (hd : 0 < d) (hδ : 0 < δ) (c₁ : ℝ≥0) (i : ℤ) :
    NullMeasurableSet (ordinaryShortcutEvent x ξ D d δ c₁ i) x.law :=
  P373.shortcut_event_measurable_of Ω _ _ x.law _ _ _ _ d δ c₁ hx.2.1
    (P546.reader hx ξ.val i) (P546.metric_measurable hx hD) (P546.length_metric h9 hx hD)
    isCompact_mid isOpen_buf mid_subset hd hδ

theorem selection_exists [StandardBorelSpace Ω] (h9 : S01.P2_9) {x : OrdinaryData Ω}
    (hx : IsOrdinaryExtraction x) {ξ : Ioi (0 : ℝ)} {D : ST2.DGMetric} (hD : ST2.IsCriticalDG ξ D)
    {d δ : ℝ} (hd : 0 < d) (hδ : 0 < δ) (c₁ : ℝ≥0) (i : ℤ) :
    ∃ f, OrdinaryShortcutSelectionSpec x ξ D d δ c₁ i f := by
  have := hx.2.1
  obtain ⟨G, hG, h⟩ := exists_choice x.law c₁ (P546.reader hx ξ.val i)
    (P546.metric_measurable hx hD) (P546.length_metric h9 hx hD) isCompact_mid isOpen_buf hd hδ
  refine ⟨fun ω => ⟨(G ω).1.1, d, (G ω).2, (G ω).1.2.1, (G ω).1.2.2.1, (G ω).1.2.2.2⟩, ?_, ?_⟩
  · refine measurable_comap_iff.2 ?_
    change Measurable fun ω =>
      ((G ω).1.1, d, (G ω).2, (G ω).1.2.1, (G ω).1.2.2.1, (G ω).1.2.2.2)
    fun_prop
  · filter_upwards [h] with ω hω hev
    exact hω hev

theorem OrdinaryShortcutSelection_of (h1 : CriticalFK.S01.P2_9) :
    CriticalFK.I01.OrdinaryShortcutSelection := by
  intro ξ D hD Ω _ _ x d δ hd hδ _ c₁ i
  refine ⟨event_null h1 x.2.1 hD hd hδ c₁ i, ?_⟩
  have h := selection_exists h1 x.2.1 hD hd hδ c₁ i
  rw [ordinaryShortcutDatum, dite_eq_left h]
  exact h.choose_spec

theorem valid_event {x : OrdinaryData Ω} {ξ : Ioi (0 : ℝ)} {D : ST2.DGMetric} {d δ : ℝ} {c₁ : ℝ≥0}
    {i : ℤ} {ω : Ω} {v : OrdinaryShortcutDatum} (h : v.Valid x ξ D d δ c₁ i ω) :
    ω ∈ ordinaryShortcutEvent x ξ D d δ c₁ i :=
  ⟨v.rectangle, v.source, v.target, v.budget, h⟩

theorem core_measure (μ : Measure Ω) {S : Set Ω} (hS : NullMeasurableSet S μ) :
    μ (measurableCore μ S) = μ S := by
  have h := hS.compl.toMeasurable_ae_eq.compl
  rw [compl_compl] at h
  exact measure_congr h

/-- The selected length is Borel up to a null set. -/
theorem length_aemeasurable (h9 : S01.P2_9) {x : OrdinaryData Ω}
    (hx : IsOrdinaryExtraction x) {ξ : Ioi (0 : ℝ)} {D : ST2.DGMetric} (hD : ST2.IsCriticalDG ξ D)
    {d δ : ℝ} {c₁ : ℝ≥0} {i : ℤ} (hf : Measurable (ordinaryShortcutDatum x ξ D d δ c₁ i)) :
    AEMeasurable (ordinaryShortcutLength x ξ D d δ c₁ i) x.law := by
  obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq prototypeChart.1
  have hc : Measurable fun ω => (ordinaryShortcutDatum x ξ D d δ c₁ i ω).code :=
    measurable_comap_iff.1 hf
  have hs : Measurable fun ω => (ordinaryShortcutDatum x ξ D d δ c₁ i ω).source :=
    hc.snd.snd.snd.fst
  have ht : Measurable fun ω => (ordinaryShortcutDatum x ξ D d δ c₁ i ω).target :=
    hc.snd.snd.snd.snd.fst
  refine ⟨_, P373.measurable_chains buf q (P546.metric_measurable hx hD) hs ht, ?_⟩
  filter_upwards [P546.length_metric h9 hx hD] with ω hω
  exact P373.internal_eq_chains hω isOpen_buf hq _ _

theorem OrdinaryShortcutCutoffs_of (h1 : CriticalFK.S01.P2_9) :
    CriticalFK.I01.OrdinaryShortcutCutoffs := by
  intro ξ D hD Ω _ _ x d δ hd hδ hdδ c₁ p hp hp1
  have := x.2.1.2.1
  obtain ⟨a, A, ha, haA, hcut⟩ := exists_cut x.val.law (U := buf) (d := d)
    (P546.length_metric h1 x.2.1 hD) isCompact_mid hd hδ (half_pos hp)
  refine ⟨a, A, ha, haA, fun i hi => ?_⟩
  obtain ⟨hnull, hf, hsel⟩ := OrdinaryShortcutSelection_of h1 ξ D hD Ω x d δ hd hδ hdδ c₁ i
  have hlen := length_aemeasurable h1 x.2.1 hD hf
  have hraw : NullMeasurableSet (robustPrototypeShortcutRaw x.val ξ D d δ c₁ a A i)
      x.val.law := by
    refine NullMeasurableSet.inter ?_ ((hlen.nullMeasurableSet_preimage measurableSet_Ici).inter
      (hlen.nullMeasurableSet_preimage measurableSet_Iic))
    refine hnull.congr ?_
    filter_upwards [hsel] with ω hω
    exact propext ⟨hω, valid_event⟩
  refine ⟨hraw, ?_⟩
  rw [robustPrototypeShortcut, core_measure _ hraw]
  refine (half_left x.val.law hnull hp hp1 hi hcut).trans (measure_mono_ae ?_)
  filter_upwards [hsel] with ω hω
  rintro ⟨hC, hev⟩
  have hv := hω hev
  exact ⟨hv, hC _ hv.1 _ _ hv.2.1 hv.2.2.1⟩

example : CriticalFK.S01.P2_9 → CriticalFK.I01.OrdinaryShortcutSelection :=
  OrdinaryShortcutSelection_of
example : CriticalFK.S01.P2_9 → CriticalFK.I01.OrdinaryShortcutCutoffs := OrdinaryShortcutCutoffs_of

#print axioms OrdinaryShortcutSelection_of
#print axioms OrdinaryShortcutCutoffs_of
end CriticalFK.P530
