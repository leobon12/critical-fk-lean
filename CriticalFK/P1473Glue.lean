import CriticalFK.P1473Side
import CriticalFK.P1824Limit
import CriticalFK.P1160Quiet
import CriticalFK.P1819Kind
import CriticalFK.P1819Borel
import CriticalFK.P1115
import CriticalFK.P599Plan

/-! P1473: `P599.Gap6` from one statement on finite maps: from some size on every flag has a corner in a sweep or a terminal
(`P1824.LateCovers`). The limit of the uncovered flags is what the late positive nodes outside of the block leave; these nodes are
read by one Borel set of tree and marks (`P1824.outSet`), and their cells from the places in the input (`P1587.rawPlaces_measurable`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1473
open I01 P1587 P1824
open P1822 (Node limitCell)
open P591 (placesOf uncovered)

/-- What the late positive nodes outside of the block leave. -/
def left (c : FiniteChartCode) (b : Fin c.blocks) (v : SurfaceInput × MosaicMarks) : Set ST1.Sphere :=
  ⋂ n : ℕ, closure (⋃ e ∈ {e | n ≤ Encodable.encode e ∧ Node v.1.1 e ∧ (v.1.1, v.2) ∈ outSet c b e}, rawCore v.1 e)

theorem node_measurable (e : S12.Address) : MeasurableSet {t : S12.PrimaryInput | Node t e} := by
  have h : {t : S12.PrimaryInput | Node t e} =
      ⋃ (_ : e ≠ [] ∧ e ≠ [0]), (fun t : S12.PrimaryInput => t e) ⁻¹' (Sum.inr '' {v : S12.PrimaryNode | v.2.1 = true}) := by
    ext t
    simp only [Node, mem_ofPred_eq, mem_iUnion, mem_preimage, mem_image, exists_prop]
    exact ⟨fun ⟨a, b, v, h1, h2⟩ => ⟨⟨a, b⟩, v, h2, h1.symm⟩, fun ⟨⟨a, b⟩, v, h2, h1⟩ => ⟨a, b, v, h1.symm, h2⟩⟩
  rw [h]
  have h1 : MeasurableSet {v : S12.PrimaryNode | v.2.1 = true} :=
    measurableSet_eq_fun measurable_snd.fst measurable_const
  exact .iUnion fun _ => measurable_pi_apply e (measurableSet_inr_image.2 h1)

theorem left_measurable (c : FiniteChartCode) (b : Fin c.blocks) : Measurable fun v => placesOf (left c b v) := by
  refine measurable_pi_iff.2 fun i => measurable_to_bool ?_
  have h : (fun v => placesOf (left c b v) i) ⁻¹' {true} =
      ⋃ l, ⋃ (_ : closure (ballUnion l) ⊆ ballUnion i), ⋂ n : ℕ, ⋃ e : S12.Address, ⋃ (_ : n ≤ Encodable.encode e),
        ({v : SurfaceInput × MosaicMarks | Node v.1.1 e} ∩ {v | (v.1.1, v.2) ∈ outSet c b e} ∩
          {v | placesOf (rawCore v.1 e) l = true}) := by
    ext v
    let S := {e : S12.Address // Node v.1.1 e ∧ (v.1.1, v.2) ∈ outSet c b e}
    have h1 : left c b v = ⋂ n : ℕ, closure (⋃ e ∈ {e : S | n ≤ Encodable.encode e.1}, rawCore v.1 e.1) := by
      unfold left
      refine iInter_congr fun n => congrArg closure ?_
      ext z
      simp only [mem_iUnion, exists_prop, mem_ofPred_eq]
      exact ⟨fun ⟨e, he, hz⟩ => ⟨⟨e, he.2⟩, he.1, hz⟩, fun ⟨e, he, hz⟩ => ⟨e.1, ⟨he, e.2⟩, hz⟩⟩
    have h2 := late_iff (fun e : S => Encodable.encode e.1) (fun e : S => rawCore v.1 e.1) i
    rw [← h1] at h2
    simp only [mem_preimage, mem_singleton_iff, placesOf, decide_eq_true_eq, mem_iUnion, mem_iInter, mem_inter_iff,
      mem_ofPred_eq, exists_prop]
    refine h2.trans (exists_congr fun l => and_congr_right fun _ => forall_congr' fun n => ?_)
    exact ⟨fun ⟨e, he, hz⟩ => ⟨e.1, he, e.2, hz⟩, fun ⟨e, he, hs, hz⟩ => ⟨⟨e, hs⟩, he, hz⟩⟩
  rw [h]
  refine .iUnion fun l => .iUnion fun _ => .iInter fun n => .iUnion fun e => .iUnion fun _ => .inter (.inter ?_ ?_) ?_
  · exact measurable_fst.fst (node_measurable e)
  · exact (measurable_fst.fst.prodMk measurable_snd) (outSet_measurable c b e)
  · exact measurableSet_eq_fun ((measurable_pi_apply l).comp ((rawPlaces_measurable e).comp measurable_fst)) measurable_const

variable {Ω : Type} [MeasurableSpace Ω]

theorem finite_measurable {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x) (j : ℕ) :
    Measurable (x.primary.finite j) := by
  cases κ with
  | free => exact (hx.1.1.1.2.1 j).2.1
  | unit n => exact (hx.1.2.2.1 j).1

/-- What holds for almost all samples and marks holds on the charts. -/
theorem on_charts {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x) (c : FiniteChartCode) {Q : Ω × MosaicMarks → Prop}
    (h : ∀ᵐ s ∂x.primary.law.prod mosaicMarkLaw, Real x c s → Q s) : ∀ᵐ s ∂allChartMeasure x.primary c, Q s := by
  have hm : MeasurableSet (⋃ bound, stableChartEvent x.primary c bound) := .iUnion fun bound =>
    measurableSet_setOfPred.2 (P1819.ev_measurable fun j => measurableSet_setOfPred.1
      (P1115.event_measurable x.primary c bound j (finite_measurable hx j)))
  refine (ae_restrict_iff' hm).2 (h.mono fun s hs hst => hs ?_)
  obtain ⟨bound, hst⟩ := mem_iUnion.1 hst
  exact Eventually.mono hst fun j hj => hj.2

/-- **`P599.Gap6` from the covering statement.** -/
theorem gap6_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hC : CriticalFK.S02.T1_1)
    (h9 : CriticalFK.S08.P5_9) (hcov : LateCovers) : CriticalFK.P599.Gap6 := by
  intro κ c hc b
  refine ⟨fun v => placesOf (left c b v), left_measurable c b, fun Ω _ x hx => ?_⟩
  have := P599.Cut.markLaw_sfinite
  have := (P589.surface_core κ x hx).1
  have hsm := sample_ae h1 h3 hC h9 hx
  have hq := P1160.quiet_ae (P1819.tree_measurable hx) (hsm.mono fun ω S => S.fine.good)
  refine on_charts hx c ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hsm, Measure.quasiMeasurePreserving_fst.ae (sound_ae h1 h3 hC h9 hx), hq,
    hcov κ Ω x hx c, out_read h1 h3 hx hc] with s a1 a2 a3 a4 a5 hR
  refine congrArg placesOf ((limit_eq a1 a3 hR b (a4 hR) (fun l => (a5 hR b l).1) (cell_side a2)).trans ?_)
  refine iInter_congr fun n => congrArg closure ?_
  ext z
  simp only [mem_iUnion, exists_prop, mem_ofPred_eq]
  refine exists_congr fun e => ?_
  rw [limit_core a2 e, (a5 hR b e).2]
  rfl

end CriticalFK.P1473
#print axioms CriticalFK.P1473.gap6_of
