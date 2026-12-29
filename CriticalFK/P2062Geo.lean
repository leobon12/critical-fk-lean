import CriticalFK.P1764Good
import CriticalFK.P1703

/-! P2062: two placements of the same finite maps with the same limit are uniformly close, for almost every sample (`P1764.close`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2062
open I01 P1160 P1374 P1764

variable {Ω : Type} [MeasurableSpace Ω]

/-- The combinatorial and the geometric facts of `P1764` for almost every sample of a primary extraction. -/
theorem facts (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {p : PrimaryData Ω} (hp : IsPrimaryExtraction p) :
    ∀ᵐ ω ∂p.law, Comb p.scale (fun j => p.finite j ω) (p.limit ω).tree ∧
      Geo p.scale (fun j => p.finite j ω) (p.limit ω).tree (p.placement ω) (p.limit ω).cell := by
  have hgood := P1457.nodes_good h1 h3 hp
  obtain ⟨hP, hf, -, -, hm, -, hc, hl, he, -, hr, -⟩ := hp
  have hcut : ∀ᵐ ω ∂p.law, ∀ j, (∃ pair, embeddedCut (markedLoop (p.finite j ω)) = some pair) ∧ 0 < palmBlue (p.finite j ω) := by
    refine ae_all_iff.2 fun j => ?_
    refine ae_of_ae_map (f := p.finite j) (hf j).2.1.aemeasurable (p := fun z : PalmSample =>
      (∃ pair, embeddedCut (markedLoop z) = some pair) ∧ 0 < palmBlue z) ?_
    exact (hf j).2.2.symm ▸ P872.palm_ae _
  have hm' : ∀ᵐ ω ∂p.law, S12.UniformCellMeshExact ((primaryExperiment p).cell ω) ((primaryExperiment p).remaining ω) := hm
  filter_upwards [hgood, hcut, hc, hl, he, hr, hm'] with ω hG hcut q7 q1 q6 q3 q4
  have node := fun a => (q1 a).2.2.2
  have hall := present_all (p := p) (ω := ω) hG
  obtain ⟨v, hv⟩ := hall []
  have g : Base p ω := ⟨hP, node, q6.2.2.2.1, fun a v hv => (node_good (p := p) hG hv).life_top,
    (hG []).root, P1153.blue_limit (p := p) hP hv (node []),
    fun a i => P1153.requested (p := p) node q3 a i, fun a v hv => (node_good (p := p) hG hv).free⟩
  refine ⟨⟨fun K => ⟨g.scale, g.node, g.ring, g.life, g.len, g.blue, g.req, g.free⟩, hG, fun a => ?_, Eventually.of_forall hcut⟩,
    q6.1, q6.2.1, q6.2.2.1, ?_, fun a ε hε => ?_, fun ε hε => ?_⟩
  · exact P1640.name_exists (p := p) (ω := ω) hall q3 a
  · exact fun ε hε => q7.2 ε hε
  · refine (q7.1 a ε hε).mono fun j hj c hc y hy => hj _ ?_
    rw [P1704.cell_option]
    rw [show finiteCaller (p.finite j ω) a = some c from hc]
    exact mem_image_of_mem _ hy
  · obtain ⟨A, hA⟩ := q4 ε hε
    exact ⟨A, fun a ha => hA a ⟨ha, hall a⟩⟩

/-- **Other placements of the same extraction are uniformly close.** -/
theorem near_charts (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {x : RawSurfaceData Ω} {c : Ω → P1703.ChartSeq}
    (hx : IsPrimaryExtraction x.primary) (hy : IsPrimaryExtraction (P1703.withCharts x c).primary) :
    ∀ᵐ ω ∂x.primary.law, ∀ ε > 0, ∀ᶠ j in atTop, ∀ p,
      dist ((P1703.withCharts x c).primary.placement ω j p) (x.primary.placement ω j p) < ε := by
  have hy' := facts h1 h3 hy
  change ∀ᵐ ω ∂x.primary.law, _ at hy'
  filter_upwards [facts h1 h3 hx, hy'] with ω a b ε hε
  exact close (K := (P1703.withCharts x c).primary.placement ω) a.1 b.2 a.2 (fun _ => rfl) hε

end CriticalFK.P2062
#print axioms CriticalFK.P2062.near_charts
