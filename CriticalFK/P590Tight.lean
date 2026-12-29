import CriticalFK.P590Disks
import CriticalFK.P590Base
import CriticalFK.P967Final

/-! P590: tightness of the actual joint laws of a chart, for random size and for exactly n+1 edges. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P590
open I01 P967

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}

theorem payload_paths (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hp : P965.Extraction p)
    (hmo : HasMosaicLimits p) (c : FiniteChartCode) (bound : ℕ) (b : Fin c.blocks) (i k : ℕ) (a : S12.Address) :
    Held (finiteChartMeasure p c bound) fun j z =>
      nodePath (diskTree (blockDiskAt (actualBlockAtom c b (p.finite j z.1) (p.scale j) z.2) i).1
        (actualBlockSeeds c b (p.finite j z.1) (p.scale j) z.2 i) (p.scale j) (pairAreaUnit (p.scale j)) k a) := by
  intro η hη
  have hy := hyp_of h1 h3 hp hmo
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  have hη4 : 0 < η / 2 / 2 := ENNReal.half_pos hη2.ne'
  have hP := hy.pos
  have hm := fun j => joint_measurable hy zeroReaders_borel c j
  have hbm : Measurable (P551.actualBase c) := (actualBase_continuous c).measurable
  have ht := base_tight hy zeroReaders c bound
  have e : ∀ j, (finiteChartJoint p zeroReaders c bound j).map (P551.actualBase c) =
      (finiteChartMeasure p c bound j).map (P551.actualBase c ∘ finiteJointAt p zeroReaders c j) :=
    fun j => Measure.map_map hbm (hm j)
  simp only [e] at ht
  obtain ⟨K, hK⟩ := coordinate_bounded _ _ (fun j => hbm.comp (hm j)) ht
    (fun e => ((e.1 b).2 i).2.2.1 3) (by fun_prop) (η/2) hη2
  obtain ⟨C, hC, h2⟩ := payload_disks h1 h3 hp hmo c bound b i K (η/2/2) hη4
  have hθ : 0 < η / 2 / 2 / (C+1) := ENNReal.div_pos hη4.ne' (by finiteness)
  obtain ⟨S, hS, h1⟩ := QueryPaths_of P1661.Gap1_of P1662.Gap2_of P1663.Gap3_of p.scale hP hy.lim K k a _ hθ
  refine ⟨S, hS, ?_⟩
  filter_upwards [h1, h2] with j g1 g2
  have g3 := g2 _ (badPath_measurable (p.scale j) (pairAreaUnit (p.scale j)) k a hS) _ g1
  have g4 : C * (η / 2 / 2 / (C+1)) ≤ η / 2 / 2 := by
    calc _ ≤ (C+1) * (η / 2 / 2 / (C+1)) := by gcongr; exact le_self_add
      _ = _ := ENNReal.mul_div_cancel (by positivity) (by finiteness)
  have g5 := g3.trans ((add_le_add le_rfl g4).trans (ENNReal.add_halves (η/2)).le)
  refine (measure_mono (t := _ ∪ _) fun z hz => ?_).trans ((measure_union_le _ _).trans
    ((add_le_add (hK j) g5).trans (ENNReal.add_halves η).le))
  by_cases hs : ((blockDiskAt (actualBlockAtom c b (p.finite j z.1) (p.scale j) z.2) i).1.1 : ℝ) /
      p.scale j ≤ K
  · exact Or.inr ⟨(div_le_iff₀ (hP j)).1 hs, hz⟩
  · exact Or.inl hs

/-- **Tight joint laws**, both kinds. -/
theorem actual_tight (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hp : P965.Extraction p)
    (hmo : HasMosaicLimits p) (F : LocalReaders) (c : FiniteChartCode) (bound : ℕ) :
    IsTightMeasureSet (range (finiteChartJoint p F c bound)) := by
  have hy := hyp_of h1 h3 hp hmo
  have : IsProbabilityMeasure p.law := hy.prob
  have hfin := P551.chartMeasure_finite p c bound
  refine tight_of_parts (finiteChartMeasure p c bound) (finiteJointAt p F c)
    (fun j => ?_) (P551.actualBase c) (actualBase_continuous c) (fun q : Place c => placeNode q)
    placeNode_continuous ?_ (base_tight hy F c bound) ?_
  · have := hfin j
    exact P574.tight_singleton _
  · intro C S hC hS
    convert (hC.prod (isCompact_univ_pi hS)).image (joinPlaces_continuous c) using 1
    ext e
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(P551.actualBase c e,fun q => placeNode q e), ⟨h1, fun q _ => h2 q⟩, rfl⟩
    · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
      refine ⟨h1, fun q => ?_⟩
      have := h2 q (mem_univ q)
      rcases q with a | q | q <;> exact this
  · intro q
    have hgood : ∀ j, ∀ᵐ z ∂finiteChartMeasure p c bound j, P967.Good (p.finite j z.1).2.1.2 := fun j =>
      (ae_restrict_of_ae hy.nice).mono fun z hz k => ⟨(hz.1.seeds j k).1, (hz.1.seeds j k).2.le⟩
    refine held_node _ q.address _ ?_ fun j => ?_
    · rcases q with a | ⟨b, q, a⟩ | ⟨x, i, a⟩
      · exact primary_paths hy c bound a
      · have h1 := payload_paths h1 h3 hp hmo c bound b q.unpair.1 q.unpair.2 a
        simpa only [placeNode, finiteJointAt, actualBlockPair, payload_tree] using h1
      · exact cut_paths hy c bound x i a
    · filter_upwards [hgood j] with z hz S hS
      rcases q with a | ⟨b, q, a⟩ | ⟨x, i, a⟩
      · exact finitePrimary_mem _ hz _ _ _ hS
      · simp only [placeNode, finiteJointAt, actualBlockPair, payload_tree, Place.address] at hS ⊢
        exact diskTree_mem _ _ (blockSeeds_good _ _ _ _ _ _ hz) _ _ _ _ hS
      · simp only [placeNode, finiteJointAt, finiteChartCut, Place.address] at hS ⊢
        cases h : cutEntry c (p.finite j z.1) (p.scale j) z.2 x i with
        | none => exact Or.inl ⟨(), rfl⟩
        | some d =>
          rw [h] at hS
          exact callerTree_mem _ hz _ _ _ _ hS

end CriticalFK.P590
