import CriticalFK.K08Readout
import CriticalFK.P229Joint
import CriticalFK.P229UnitB
import CriticalFK.P231Fine
import CriticalFK.P231Intrinsic
import CriticalFK.P231Tests
import CriticalFK.P231Branch

/-! P229: the root sample of the tree is regular, its cut disks and, at almost every quantum time,
its remaining disk have the intrinsic boundary measure. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P229
open S07
open P100 (state)

/-- The regularity of one sample. -/
structure Solid (p : CutSample) : Prop where
  fin : P100.Fine2 p.2
  late : ∀ d, P112.Marks d → P230.Late d p.2
  cuts : P231.AllIntr p.1 p.2
  post : ∀ᵐ t : ℝ, ((t.toNNReal : ℝ≥0) : ℝ≥0∞) < S05.duration 2 p.1 p.2 →
    P231.Intr (state 2 p.1 p.2 (S05.completeAt 2 p.1 p.2 t.toNNReal)).1.1
  lengths : ∀ᵐ t : ℝ, 0 < t →
    (S05.pinchRun 2 p.1 p.2).lengths.val t.toNNReal = P231.rawLen p.1 p.2 t.toNNReal

theorem sampled_intr (hL : S04.L4_4_limit) (hI : S04.U4_3_intrinsic_version) {l : ℝ} (hl : 0 < l) :
    ∀ᵐ p ∂S05.K 2 l, P231.Intr p.1 := by
  change ∀ᵐ p ∂S04.sampledRootLaw 2 l, P231.Intr p.1
  rw [P91.sampled_eq]
  exact P91.ae_graph _ (P231.measurableSet_intr.preimage measurable_fst)
    ((P231.ae_intr hL hI hl).mono fun d hd => ae_of_all _ fun _ => hd)

theorem marked_intr (hL : S04.L4_4_limit) (hI : S04.U4_3_intrinsic_version) {z : ℝ × ℝ}
    (hz : z ∈ F04.positiveQuadrant) : ∀ᵐ d ∂S05.J 2 z, P231.Intr d.1.1 := by
  have hs : 0 < z.1 + z.2 := add_pos hz.1 hz.2
  change ∀ᵐ d ∂(S04.sampledRootLaw 2 (z.1 + z.2)).map
    (fun p => (p, S04.boundaryLabel p.1.2.2 p.2 (z.1 / (z.1 + z.2)))), P231.Intr d.1.1
  exact (ae_map_iff (P91.measurable_mark (z.1 / (z.1 + z.2))).aemeasurable
    (P231.measurableSet_intr.preimage measurable_fst.fst)).2 (sampled_intr hL hI hs)

/-- The state at a surviving time has positive lengths, for a random split. -/
theorem mix_positive (h51 : S07.L5_1) {α : Type} [MeasurableSpace α] {m : Measure α}
    {z : α → ℝ × ℝ} (hz : Measurable z) (hq : ∀ᵐ a ∂m, z a ∈ F04.positiveQuadrant) (t : ℝ≥0) :
    ∀ᵐ v ∂m.bind (fun a => S07.cornerLaw (z a)),
      ((t : ℝ≥0∞) < v.1 → v.2.val t ∈ F04.positiveQuadrant) ∧
        (v.2.val t ∈ F04.positiveQuadrant → (t : ℝ≥0∞) < v.1) := by
  have hQ : MeasurableSet F04.positiveQuadrant :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const measurable_snd)
  have hev : Measurable fun v : S07.CornerPath => v.2.val t :=
    (measurable_pi_apply t).comp (measurable_subtype_coe.comp measurable_snd)
  have hA : MeasurableSet {v : S07.CornerPath | (t : ℝ≥0∞) < v.1} :=
    measurableSet_lt measurable_const measurable_fst
  have hS : MeasurableSet {v : S07.CornerPath |
      ((t : ℝ≥0∞) < v.1 → v.2.val t ∈ F04.positiveQuadrant) ∧
        (v.2.val t ∈ F04.positiveQuadrant → (t : ℝ≥0∞) < v.1)} := by
    have e : {v : S07.CornerPath | ((t : ℝ≥0∞) < v.1 → v.2.val t ∈ F04.positiveQuadrant) ∧
        (v.2.val t ∈ F04.positiveQuadrant → (t : ℝ≥0∞) < v.1)} =
        ({v | (t : ℝ≥0∞) < v.1}ᶜ ∪ (fun v => v.2.val t) ⁻¹' F04.positiveQuadrant) ∩
          (((fun v : S07.CornerPath => v.2.val t) ⁻¹' F04.positiveQuadrant)ᶜ ∪
            {v | (t : ℝ≥0∞) < v.1}) := by
      ext v; simp only [mem_ofPred_eq, mem_inter_iff, mem_union, mem_compl_iff, mem_preimage]; tauto
    rw [e]
    exact (hA.compl.union (hev hQ)).inter ((hev hQ).compl.union hA)
  refine ae_bind ((P165.measurable_cornerLaw h51).comp hz).aemeasurable hS (hq.mono fun a ha => ?_)
  filter_upwards [(cornerLaw_spec ha).2.2.1] with v h1
  refine ⟨h1.2.2.2.1 t, fun h => ?_⟩
  by_contra hn
  have := h1.2.2.2.2 t (not_lt.1 hn)
  rw [this] at h
  exact lt_irrefl _ h.1

theorem lengths_raw {d : S05.MarkedD} {g : S05.Geometry}
    (h : ∃ t, (S05.pinchRun 2 d g).lengths.val t ≠ 0) :
    ∀ᵐ t : ℝ, 0 < t → (S05.pinchRun 2 d g).lengths.val t.toNNReal =
      P231.rawLen d g t.toNNReal := by
  change ∃ t, (S05.lengthReadout 2 d g).val t ≠ 0 at h
  rw [S05.lengthReadout_two] at h
  change ∀ᵐ t : ℝ, 0 < t → (S05.lengthReadout 2 d g).val t.toNNReal =
    S05.rawSplit 2 d g t.toNNReal
  rw [S05.lengthReadout_two]
  exact K08.pathReadout_ae_of_ne h

/-- **Almost every root sample is solid.** -/
theorem ae_solid (h53 : P5_3) (h57 : P5_7) (h44 : S04.L4_4_limit) (h56 : S44.CritMap_exists) (h51 : L5_1)
    (hI : S04.U4_3_intrinsic_version) :
    ∀ᵐ w ∂recursiveCoupling 1 0, Solid (rootSample w) := by
  have hE : GeometryLaw := fun c x y hx hy hxy => (h57.2.2.1 c x y hx hy hxy).2.1
  obtain ⟨⟨hQ, hQ1, -⟩, hT⟩ := h57.2.1 1 0 one_pos
  have hlaw := root_law h44 hE hQ1
  obtain ⟨m1, m2, m3, m4, m5⟩ := hT [] univ MeasurableSet.univ
    (ae_of_all _ fun _ => rfl)
  rw [Measure.restrict_univ] at m1 m2 m3 m4 m5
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
  have hpos : ∀ t : ℝ≥0, ∀ᵐ w ∂recursiveCoupling 1 0,
      ((t : ℝ≥0∞) < (jumpBranch 0 w []).exploration.lifetime →
        (jumpBranch 0 w []).exploration.lengths.val t ∈ F04.positiveQuadrant) ∧
      ((jumpBranch 0 w []).exploration.lengths.val t ∈ F04.positiveQuadrant →
        (t : ℝ≥0∞) < (jumpBranch 0 w []).exploration.lifetime) := fun t => by
    have h1 : ∀ᵐ v ∂uniformSplitLaw 1, ((t : ℝ≥0∞) < v.1 → v.2.val t ∈ F04.positiveQuadrant) ∧
        (v.2.val t ∈ F04.positiveQuadrant → (t : ℝ≥0∞) < v.1) := mix_positive h51 hz hq t
    rw [← m3] at h1
    exact ae_of_ae_map hbp h1
  have hlife : ∀ᵐ w ∂recursiveCoupling 1 0, 0 < (jumpBranch 0 w []).exploration.lifetime := by
    have h1 : ∀ᵐ v ∂uniformSplitLaw 1, 0 < v.1 :=
      (mix_heights h51 hz hq).mono fun v hv => hv.1.1
    rw [← m3] at h1
    exact ae_of_ae_map hbp h1
  have := P230.branchLaw_sfinite
  have hsp : IsProbabilityMeasure splitParent := by
    have := K_one h44
    exact (Measure.isProbabilityMeasure_map_iff measurable_fresh.aemeasurable).2 inferInstance
  have f1 : ∀ᵐ p ∂splitParent.prod (S44.critLaw), P112.Marks p.1 ∧ P100.Fine2 p.2 ∧
      Flags p.2 :=
    (Measure.quasiMeasurePreserving_fst.ae (splitParent_marks h44)).and
      (Measure.quasiMeasurePreserving_snd.ae ((P231.ae_fine h53 h44 h56).and (ae_flags h53 h44 h56)))
  rw [← hlaw] at f1
  have f2 := ae_of_ae_map measurable_rootSample.aemeasurable f1
  have hcut := P231.ae_child_test m1 m4 (m2.mono fun w hw => hw.2) P231.measurable_rootTest
    P231.rootTest_invariant P231.rootTest_le fun l hl => by
      rw [lintegral_congr_ae ((sampled_intr h44 hI hl).mono fun p hp => P231.rootTest_zero.2 hp),
        lintegral_zero]
  have hX : AEMeasurable (fun w => (jumpBranch 0 w []).exploration) (recursiveCoupling 1 0) :=
    P231.measurable_explore.comp_aemeasurable m1
  have hfix : ∀ t : ℝ≥0, ∀ᵐ w ∂recursiveCoupling 1 0,
      S05.Survives (jumpBranch 0 w []).exploration t →
        tail (jumpBranch 0 w []).exploration t ∈ intrSet := by
    intro t
    have h := P231.ae_post_test m1 m5 t ((hpos t).mono fun w hw => hw.2)
      P231.measurable_markTest P231.markTest_invariant P231.markTest_le fun z hz => by
        rw [lintegral_congr_ae ((marked_intr h44 hI hz).mono fun p hp => P231.markTest_zero.2 hp),
          lintegral_zero]
    filter_upwards [h, hpos t] with w a b hs
    have h1 := a (b.1 hs)
    have hs' : (t : ℝ≥0∞) < S05.duration 2 (rootSample w).1 (rootSample w).2 := hs
    have e : (jumpBranch 0 w []).exploration =
        S05.pinchRun 2 (rootSample w).1 (rootSample w).2 := rfl
    rw [e] at h1 ⊢
    rw [P104.post_elim, remaining_eq t hs'] at h1
    have h2 : P231.Intr (state 2 (rootSample w).1 (rootSample w).2
        (S05.completeAt 2 (rootSample w).1 (rootSample w).2 t)).1.1 := P231.markTest_zero.1 h1
    rw [tail_eq hs']
    exact (mem_intrSet _).2 h2
  have hae := ae_times hX measurableSet_intrSet (f2.mono fun w hw t hs =>
    tail_tendsto hw.1 hw.2.1.gen hs) hfix
  filter_upwards [f2, hcut, hae, hpos 0, hlife] with w a b c d e
  refine ⟨a.2.1, a.2.2.late, fun n x hx => ?_, ?_, lengths_raw ⟨0, fun h0 => ?_⟩⟩
  · have h1 : (jumpBranch 0 w []).exploration.offspring n =
        some (S05.pinchChild 2 (rootSample w).1 (rootSample w).2 x) := by
      show (S05.rawCut 2 _ _ n).map _ = _
      exact congrArg _ hx
    have h2 := b n _ h1
    exact P231.rootTest_zero.1 h2
  · filter_upwards [c] with t ht hs
    have h1 := ht hs
    change tail (S05.pinchRun 2 (rootSample w).1 (rootSample w).2) t.toNNReal ∈ intrSet at h1
    rw [tail_eq hs] at h1
    exact (mem_intrSet _).1 h1
  · have h1 := d.1 (by simpa using e)
    change (jumpBranch 0 w []).exploration.lengths.val 0 = 0 at h0
    rw [h0] at h1
    exact lt_irrefl _ h1.1

end CriticalFK.P229
