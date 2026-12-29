import CriticalFK.P229Unit

/-! P229: the measurable event at perimeter one, for independently sampled ends. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P229
open S07 S04

/-- From a uniform split to source and targets sampled from the boundary length. -/
theorem marks_of_split (h : S04.L4_4_limit) {H : Set S05.MarkedD} (hH : MeasurableSet H)
    (h1 : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), prescribedTargetLaw 2 1 t Hᶜ = 0) (j : ℕ) :
    ∀ᵐ D ∂S04.criticalDisk 1, ∀ᵐ e ∂P227.endpointLaw 0 (D.2.2 : Measure ℂ),
      (((D, e.1), e.2 j) : S05.MarkedD) ∈ H := by
  have hd := P101.disk_good h (Or.inr rfl) one_pos
  have : IsProbabilityMeasure (diskLaw 2 1) := P101.disk_prob (Or.inr rfl) 1
  have h3 : ((volume.restrict (Ioo (0 : ℝ) 1)).bind (prescribedTargetLaw 2 1)) Hᶜ = 0 :=
    P231.bind_null (P231.measurable_prescribed one_pos) hH.compl h1
  rw [← P91.tonelli (γ := 2) one_pos hd] at h3
  have h4 := P91.graph_apply (μ := sampledRootLaw 2 1)
    (P91.lenOf (fun p : RootedState => p.1) measurable_fst) hH.compl
  have h5 := h4.symm.trans h3
  rw [lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hH.compl)] at h5
  have h6 : ∀ᵐ D ∂diskLaw 2 1, ∀ᵐ x ∂lengthProbability (D.2.2 : Measure ℂ),
      lengthProbability (D.2.2 : Measure ℂ) {y | ((D, x), y) ∈ Hᶜ} = 0 := by
    have hk : Measurable fun p : DiskState => (P91.lenOf id measurable_id p).map (Prod.mk p) :=
      P91.measurable_graph _
    have h7 := Measure.ae_ae_of_ae_bind (m := diskLaw 2 1) hk.aemeasurable h5
    exact h7.mono fun D hD => ae_of_ae_map measurable_prodMk_left.aemeasurable hD
  filter_upwards [h6, hd] with D h8 h9
  have hpos : 0 < (D.2.2 : Measure ℂ) univ := by
    rw [h9.2.1]; exact ENNReal.ofReal_pos.2 one_pos
  have hs : S11.seedLaw 0 (D.2.2 : Measure ℂ) = lengthProbability (D.2.2 : Measure ℂ) := by
    unfold S11.seedLaw; exact ite_eq_left ⟨hpos, measure_lt_top _ _⟩
  have hB : MeasurableSet {q : ℂ × ℂ | ((D, q.1), q.2) ∈ H} :=
    ((measurable_const.prodMk measurable_fst).prodMk measurable_snd) hH
  have h10 : ∀ᵐ q ∂(S11.seedLaw 0 (D.2.2 : Measure ℂ)).prod (S11.seedLaw 0 (D.2.2 : Measure ℂ)),
      ((D, q.1), q.2) ∈ H := by
    refine (Measure.ae_prod_iff_ae_ae hB).2 ?_
    rw [hs]
    exact h8
  rw [← P231.map_ends _ j] at h10
  exact ae_of_ae_map (P231.measurable_ends j).aemeasurable h10

theorem unitGood_of_root (h : S04.L4_4_limit) {G : Set CutSample} (hG : MeasurableSet G)
    (hf : ∀ᵐ p ∂splitParent.prod (S44.critLaw), p ∈ G) : UnitGood G := by
  have := P230.branchLaw_sfinite
  have := K_one h
  have hsp : IsProbabilityMeasure splitParent :=
    (Measure.isProbabilityMeasure_map_iff measurable_fresh.aemeasurable).2 inferInstance
  have hH : MeasurableSet {d : S05.MarkedD | ∀ᵐ g ∂S44.critLaw, (d, g) ∈ G} :=
    measurable_measure_prodMk_left hG.compl (measurableSet_singleton 0)
  have h1 : ∀ᵐ d ∂splitParent, d ∈ {d : S05.MarkedD | ∀ᵐ g ∂S44.critLaw, (d, g) ∈ G} :=
    Measure.ae_ae_of_ae_prod hf
  have h2 := (Measure.ae_ae_comm (p := fun D t => freshMarked D t ∈
      {d : S05.MarkedD | ∀ᵐ g ∂S44.critLaw, (d, g) ∈ G}) (measurable_fresh hH)).1
    (Measure.ae_ae_of_ae_prod (ae_of_ae_map measurable_fresh.aemeasurable h1))
  refine marks_of_split h hH (h2.mono fun t ht => ?_)
  have hm : Measurable fun D : S05.D => freshMarked D t :=
    measurable_fresh.comp (measurable_id.prodMk measurable_const)
  have h3 : (S05.K 2 1).map (fun D => freshMarked D t)
      {d : S05.MarkedD | ∀ᵐ g ∂S44.critLaw, (d, g) ∈ G}ᶜ = 0 := by
    rw [Measure.map_apply hm hH.compl]; exact ht
  exact h3

/-- **One event at perimeter one.** `Φ` need not be measurable. -/
theorem exists_unit (h53 : P5_3) (h57 : P5_7) (h44 : S04.L4_4_limit) (h56 : S44.CritMap_exists)
    (h51 : L5_1) {Φ : CornerPath → Prop} (hΦ : ∀ᵐ v ∂uniformSplitLaw 1, Φ v)
    {R : CutSample → Prop} (hR : ∀ᵐ w ∂recursiveCoupling 1 0, R (rootSample w)) :
    ∃ G : Set CutSample, MeasurableSet G ∧ UnitGood G ∧ ∀ p ∈ G, ∃ g', (Fine Φ (p.1, g') ∧ R (p.1, g')) ∧
      ∀ d, cutReadout 2 (d, p.2) = cutReadout 2 (d, g') := by
  have hE : GeometryLaw := fun c x y hx hy hxy => (h57.2.2.1 c x y hx hy hxy).2.1
  obtain ⟨⟨hQ, hQ1, -⟩, hT⟩ := h57.2.1 1 0 one_pos
  have hlaw := root_law h44 hE hQ1
  obtain ⟨m1, m2, m3, -⟩ := hT [] univ MeasurableSet.univ
    (ae_of_all _ fun _ => rfl)
  rw [Measure.restrict_univ] at m1 m2 m3
  have hread := (h53 1 (1 / 2) one_pos (by norm_num) (by norm_num)).1
  have hbp : AEMeasurable (fun w => branchPath (jumpBranch 0 w []))
      (recursiveCoupling 1 0) := hread.2.1.comp_aemeasurable m1
  have e1 : (recursiveCoupling 1 0).bind (fun w => uniformSplitLaw (nodeLength 1 0 w [])) =
      uniformSplitLaw 1 := by
    show (recursiveCoupling 1 0).bind (fun _ => uniformSplitLaw 1) = _
    rw [Measure.bind_const, measure_univ, one_smul]
  rw [e1] at m3
  have hz : Measurable fun u : ℝ => ((1 * u, 1 * (1 - u)) : ℝ × ℝ) := by fun_prop
  have hq : ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      ((1 * u, 1 * (1 - u)) : ℝ × ℝ) ∈ F04.positiveQuadrant :=
    (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun t ht =>
      ⟨by simpa using ht.1, by simpa using ht.2⟩)
  have c1 : ∀ᵐ v ∂uniformSplitLaw 1, ClockReadout v := mix_readout h51 hz hq
  have c2 := ae_of_ae_map hbp (m3 ▸ (c1.and hΦ))
  have := P230.branchLaw_sfinite
  have hsp : IsProbabilityMeasure splitParent := by
    have := K_one h44
    exact (Measure.isProbabilityMeasure_map_iff measurable_fresh.aemeasurable).2 inferInstance
  have f1 : ∀ᵐ p ∂splitParent.prod (S44.critLaw), P112.Marks p.1 ∧ Flags p.2 :=
    (Measure.quasiMeasurePreserving_fst.ae (splitParent_marks h44)).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_flags h53 h44 h56))
  rw [← hlaw] at f1
  have f2 := ae_of_ae_map measurable_rootSample.aemeasurable f1
  have := P39.collection_standardBorel
  have hne : Nonempty TreeSample := (Measure.nonempty_of_neZero (recursiveCoupling 1 0))
  obtain ⟨G, hG, h1, h2⟩ := exists_core (μ := recursiveCoupling 1 0) measurable_rootSample
    (R := fun p => Fine Φ p ∧ R p) (by
      filter_upwards [m2, c2, f2, hR] with w a b c e
      have hR : P230.Read (rootSample w).1 (rootSample w).2 :=
        ⟨a.2, b.1.1, c.2.late _ c.1⟩
      exact ⟨⟨c.2.fair.1.1, c.2.driver, c.2.force⟩, ⟨hR.good c.1 c.2.fair, b.2, a.2⟩, e⟩)
  refine ⟨G, hG, unitGood_of_root h44 hG ?_, fun p hp => ?_⟩
  · rw [← hlaw]
    exact (ae_map_iff measurable_rootSample.aemeasurable hG).2 h1
  · obtain ⟨⟨d', g'⟩, hF, e, he⟩ := h2 p hp
    dsimp only at e
    subst e
    exact ⟨g', hF, he⟩

end CriticalFK.P229
