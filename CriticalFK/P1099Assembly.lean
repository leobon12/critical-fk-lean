import CriticalFK.P1020Plan
import CriticalFK.P38CellTransfer
import CriticalFK.P38CellContainment
import CriticalFK.P201Null

/-! Assembly from two deterministic component lemmas. All probabilistic
properties are transferred on the original sample space. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open SupercriticalConformalCovariance (IsConformalBijection)
open scoped Classical
namespace CriticalFK.P1099
open S10 P1020

/-- The proof outline has two geometric inputs: simple connectivity of
union components and compact containment through the supplied chart.
The canonical layer, its full mean, and the full union record are built here. -/
theorem Gap4_plan
    (hgeo : ∀ {A B : Set ℂ}, IsOpen (H \ A) → IsOpen (H \ B) →
      (∀ z ∈ H \ A, IsSimplyConnected (connectedComponentIn (H \ A) z)) →
      (∀ z ∈ H \ B, IsSimplyConnected (connectedComponentIn (H \ B) z)) →
      ∀ z ∈ H \ (A ∪ B),
        IsSimplyConnected (connectedComponentIn (H \ (A ∪ B)) z))
    (hcpt : ∀ {U : Window} {φ : ℂ → ℂ},
      IsConformalBijection φ (points hWin) (points U) →
      ∀ {A : Layer}, P38.CellsInside U A → ∀ {z : ℂ},
      z ∈ H \ P25.setH φ A.trace →
      closure (pt '' (φ '' connectedComponentIn (H \ P25.setH φ A.trace) z)) ⊆
        onSphere U) : P1020.Gap4 := by
  intro hF hj D N
  let L : D.Ω → Layer := fun ω => P38.rootLayer D.U D.c (D.h ω)
  have hmap := P38.rootLayer_map hF.1 D.bounded D.c
  have hL : Measurable L := hmap.1.comp D.measurable_h
  have hP : TwoValuedCoupling D.U D.c (2 * heightGap) (2 * heightGap)
      (D.P.map fun ω => (D.h ω, L ω)) := by
    have he : D.P.map (fun ω => (D.h ω, L ω)) =
        (gffLaw D.U (fun _ => D.c)).map (fun k => (k, P38.rootLayer D.U D.c k)) := by
      rw [← D.law_h]
      exact (Measure.map_map (measurable_id.prodMk hmap.1) D.measurable_h).symm
    rw [he]
    exact hmap.2
  have hp : 0 < 2 * heightGap := mul_pos (by norm_num) P201.gap_pos
  have hab : |2 * heightGap| ≤ 2 * heightGap := (abs_of_pos hp).le
  let A : D.Ω → Set ℂ := fun ω => P25.setH N.chart (L ω).trace
  let gA : D.Ω → HField := fun ω => P25.meanH N.conformal (2 * heightGap) D.c (L ω)
  let vA : D.Ω → ℂ → ℝ := fun ω => P25.valH N.chart D.U (2 * heightGap) D.c (L ω)
  let record : MeasurableSpace D.Ω := MeasurableSpace.comap L inferInstance
  let : MeasurableSpace D.Ω := D.mΩ
  have hA : P25.LSet record D.P
      (fun ω => P25.fieldH N.conformal D.c (D.h ω)) A gA vA :=
    P25.lset N.conformal D.bounded.2 D.measurable_h hL hp.le hab hab hP
  have hh := P25.isGFF_fieldH N.conformal D.bounded.2 D.measurable_h D.law_h
  have hd : record ≤ MeasurableSpace.comap
      (fun ω => P25.fieldH N.conformal D.c (D.h ω)) inferInstance := by
    have hread : record ≤ MeasurableSpace.comap D.h inferInstance :=
      measurable_iff_comap_le.1 (hmap.1.comp (comap_measurable D.h))
    exact hread.trans (P25.comap_fieldH N.conformal D.h D.c)
  have hci : LQGMetric.CondIndepEv
      (MeasurableSpace.comap (fun ω => P25.fieldH N.conformal D.c (D.h ω)) inferInstance)
      record N.record D.P :=
    InteractingSLE.Sec6.condIndepEv_of_le_aeSigma hh.measurable.comap_le N.local_set.le
      (hd.trans fun E hE => ⟨E, hE, EventuallyEqSet.rfl⟩)
  have hcells : ∀ᵐ ω ∂D.P, ∀ z ∈ H \ (A ω ∪ N.B ω),
      IsSimplyConnected (connectedComponentIn (H \ (A ω ∪ N.B ω)) z) := by
    filter_upwards [hA.cells, N.local_set.cells] with ω h1 h2
    exact hgeo (hA.rel ω).2 (N.local_set.rel ω).2 h1 h2
  obtain ⟨gC, vC, hC⟩ := hj.1 D.Ω record N.record D.P
    (fun ω => P25.fieldH N.conformal D.c (D.h ω)) A N.B gA N.g vA N.v
    hh hA N.local_set hci hcells
  have hz : N.z ∈ H := N.z_inside
  have havoid : ∀ᵐ ω ∂D.P, N.z ∉ A ω := by
    have ha := P201.point_null D.bounded hp hp hP (N.conformal.2.mapsTo hz)
    have ha' := ae_of_ae_map (D.measurable_h.prodMk hL).aemeasurable ha
    exact ha'.mono fun ω hω hmem => hω hmem.2
  have hinside : ∀ᵐ ω ∂D.P, P38.CellsInside D.U (L ω) := by
    have hi := P38.ae_cellsInside D.bounded D.c hmap
    rw [← D.law_h] at hi
    exact ae_of_ae_map D.measurable_h.aemeasurable hi
  refine ⟨{
    record := record
    A := A
    gA := gA
    gC := gC
    vA := vA
    vC := vC
    local_set := hA
    union_set := hC
    bounded := fun δ hδ z => ae_of_all _ fun ω =>
      P25.pt_bound N.conformal hp.le (L ω) δ hδ z
    avoids := havoid
    values := ae_of_all _ fun ω y _ => P25.abs_lm hp.le (L ω) (N.chart y)
    compact := ?_ }⟩
  filter_upwards [hinside, havoid] with ω hi ha
  exact hcpt N.conformal hi ⟨hz, ha⟩

#print axioms Gap4_plan

end CriticalFK.P1099
