import CriticalFK.P1764Geo
import CriticalFK.P1457Law
import CriticalFK.P1641Main
import CriticalFK.P1667
import CriticalFK.P1668
import CriticalFK.P1669
import CriticalFK.P1671
import CriticalFK.P1704Marks

/-! P1764: almost every record has the combinatorial facts `Comb` and the geometric facts `Geo`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1764
open I01 P557 P1641 P1160 P1374

/-- The finite maps of a record. -/
abbrev maps (e : Rec) : ℕ → PalmSample := fun j => (e.1 j).1

/-- The placements of a record. -/
abbrev spots (e : Rec) : Places (maps e) := fun j => place (e.1 j)

/-- The closed limit cells of a record. -/
abbrev cells (e : Rec) : S12.Address → Set ST1.Sphere := fun a => cellOf (e.2.1.2.2 a)

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}

theorem nodes_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hx : IsRawChartExtraction x) :
    ∀ᵐ e ∂lawOf x, ∀ A, Good (val (limitOf e) A) := by
  refine ae_rebuilt hx ?_ ?_
  · rw [ofPred_forall]
    refine .iInter fun A => ?_
    exact LQGMetric.UMeasurableSet.preimage (u := {q | Good q}) (fun μ hμ => good_null μ)
      (val_measurable (L := limitOf) tree_measurable A)
  · filter_upwards [P1457.nodes_good h1 h3 hx.1.1.1] with ω h A
    have e : val (limitOf (record x ω)) A = val (x.primary.limit ω) A := Prod.ext (perimeter_record ω []) rfl
    rw [e]; exact h A

theorem cut_ae (hx : IsRawChartExtraction x) : ∀ᵐ e ∂lawOf x, ∀ j,
    (∃ pair, embeddedCut (markedLoop (e.1 j).1) = some pair) ∧ 0 < palmBlue (e.1 j).1 := by
  refine ae_all_iff.2 fun j => ?_
  have h := (finite_laws hx j).2
  refine ae_of_ae_map (f := (rebuilt x).primary.finite j) h.1.aemeasurable (p := fun z : PalmSample =>
    (∃ pair, embeddedCut (markedLoop z) = some pair) ∧ 0 < palmBlue z) ?_
  exact h.2.symm ▸ P872.palm_ae _

/-- The facts at one point of the record space. -/
theorem facts_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hx : IsRawChartExtraction x) :
    ∀ᵐ e ∂lawOf x, Comb x.primary.scale (maps e) e.2.1.1 ∧ Geo x.primary.scale (maps e) e.2.1.1 (spots e) (cells e) := by
  have hP : Tendsto x.primary.scale atTop atTop := hx.1.1.1.1
  have hl : PrimaryLabels (rebuilt x).primary := rebuilt_labels hx
  have hr : PrimaryRequests (rebuilt x).primary := P1669.Gap3_of Ω x hx
  have hm : ∀ᵐ e ∂lawOf x, _ := rebuilt_mesh hx
  filter_upwards [nodes_ae h1 h3 hx, cut_ae hx, hl, hr, hm, P1667.Gap1_of Ω x hx, P1668.Gap2_of Ω x hx, P1671.Gap5_of Ω x hx,
    cells_near hx] with e hG hcut q1 q3 q4 q5 q6 q7 q8
  have node := fun a => (q1 a).2.2.2
  obtain ⟨v, hv⟩ := present_all (p := (rebuilt x).primary) (ω := e) hG []
  have hall := present_all (p := (rebuilt x).primary) (ω := e) hG
  have g : Base (rebuilt x).primary e := ⟨hP, node, q6.2.1, fun a v hv => (node_good (p := (rebuilt x).primary) hG hv).life_top,
    (hG []).root, P1153.blue_limit (p := (rebuilt x).primary) hP hv (node []),
    fun a i => P1153.requested (p := (rebuilt x).primary) node q3 a i,
    fun a v hv => (node_good (p := (rebuilt x).primary) hG hv).free⟩
  refine ⟨⟨fun K => ⟨g.scale, g.node, g.ring, g.life, g.len, g.blue, g.req, g.free⟩, hG, fun a => ?_, Eventually.of_forall hcut⟩,
    q5.1, q5.2, q6.1, ?_, fun a ε hε => ?_, fun ε hε => ?_⟩
  · exact P1640.name_exists (p := (rebuilt x).primary) (ω := e) hall q3 a
  · exact fun ε hε => q7.2.1 ε hε
  · refine (q8 a ε hε).mono fun j hj c hc y hy => hj _ ?_
    rw [P1704.cell_option]
    change place (e.1 j) y ∈ ((finiteCaller (e.1 j).1 a).map fun c => place (e.1 j) '' c.disk.cell).getD ∅
    rw [show finiteCaller (e.1 j).1 a = some c from hc]
    exact mem_image_of_mem _ hy
  · obtain ⟨A, hA⟩ := q4 ε hε
    exact ⟨A, fun a ha => hA a ⟨ha, hall a⟩⟩

end CriticalFK.P1764
