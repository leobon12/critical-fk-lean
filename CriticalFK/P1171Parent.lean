import CriticalFK.P1099Assembly
import CriticalFK.P1099Geometry
import CriticalFK.P1137Transport
import CriticalFK.P802
import CriticalFK.P201Window

/-! P1171: one parent. A random open set `E` in a bounded disk `U`, which is the free part of a
full record of the field with a constant mean `e` on `E` at distance at least one step from the
boundary value `c`, lies in ONE cell of the canonical first layer of `U`. No second disk law. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open SupercriticalConformalCovariance (IsConformalBijection)
open scoped Classical
namespace CriticalFK.P1171
open S10 P801 P1137

/-- A connected set off the trace, read in the chart, lies in one cell. -/
theorem image_subset_cell {U : Window} {φ : ℂ → ℂ}
    (hφ : IsConformalBijection φ (points hWin) (points U)) {A : Layer} {z : ℂ}
    (hz : z ∈ H \ P25.setH φ A.trace) :
    ∃ i, CellIndex U A i ∧
      φ '' connectedComponentIn (H \ P25.setH φ A.trace) z ⊆ points (S10.cell U A i) := by
  have hz' : φ z ∈ points U \ A.trace := (P25.setH_compl hφ A.trace ▸ hz).2
  obtain ⟨i, hi⟩ := P202.exists_cell hz'
  have hi' := P202.index_of_mem hi
  refine ⟨i, hi', ?_⟩
  have hc : ContinuousOn φ (H \ P25.setH φ A.trace) := hφ.1.continuousOn.mono sdiff_subset
  have him := hc.image_connectedComponentIn_subset hz
  have hmap : φ '' (H \ P25.setH φ A.trace) ⊆ points U \ A.trace := by
    rintro _ ⟨w, hw, rfl⟩
    exact (P25.setH_compl hφ A.trace ▸ hw).2
  have hm := him.trans (connectedComponentIn_mono (φ z) hmap)
  rw [P202.points_cell hi'] at hi ⊢
  rwa [connectedComponentIn_eq hi]

/-- **One parent, bounded disk.** -/
theorem parent_bounded (hF : S43.U6_1a) (hJ : FullRecordUnion)
    {Ω : Type} (𝒦 : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {U : Window} (hU : S43.BoundedDisk U) (c e : ℝ)
    (he : 2 * heightGap ≤ |e - c|) {h g : Ω → Fld U} {E : Ω → Window}
    (hl : P.map h = gffLaw U (fun _ => c)) (hR : FullRecord 𝒦 P U h g E)
    (hsub : ∀ ω, E ω ≤ U)
    (hconn : ∀ᵐ ω ∂P, (points (E ω)).Nonempty →
      IsConnected (points (E ω)) ∧ IsSimplyConnected (points (E ω)))
    (hmean : ∀ᵐ ω ∂P, ∀ φ : Test U, tsupport φ ⊆ points (E ω) → g ω φ = ∫ z, e * φ z) :
    ∀ᵐ ω ∂P, (points (E ω)).Nonempty →
      ∃ i, CellIndex U (P38.rootLayer U c (h ω)) i ∧
        E ω ≤ S10.cell U (P38.rootLayer U c (h ω)) i := by
  obtain ⟨φ, hφ⟩ := P25.exists_chart hU
  let L : Ω → Layer := fun ω => P38.rootLayer U c (h ω)
  have hmap := P38.rootLayer_map hF.1 hU c
  have hL : Measurable L := hmap.1.comp hR.hm
  have hP : TwoValuedCoupling U c (2 * heightGap) (2 * heightGap)
      (P.map fun ω => (h ω, L ω)) := by
    have h0 : P.map (fun ω => (h ω, L ω)) =
        (gffLaw U (fun _ => c)).map (fun k => (k, P38.rootLayer U c k)) := by
      rw [← hl]
      exact (Measure.map_map (measurable_id.prodMk hmap.1) hR.hm).symm
    rw [h0]; exact hmap.2
  have hp : 0 < 2 * heightGap := mul_pos (by norm_num) P201.gap_pos
  have hab : |2 * heightGap| ≤ 2 * heightGap := (abs_of_pos hp).le
  have hA := P25.lset (P := P) hφ hU.2 hR.hm hL hp.le hab hab hP
  have hh := P25.isGFF_fieldH (P := P) hφ hU.2 hR.hm hl
  let B : Ω → Set ℂ := fun ω => rem φ (E ω)
  have hharm : Harmonic (Set.univ : Set ℂ) (fun _ => e) := fun z _ =>
    InnerProductSpace.harmonicAt_const e
  have hcellE : ∀ᵐ ω ∂P, ∀ y ∈ points (E ω),
      IsSimplyConnected (connectedComponentIn (points (E ω)) y) := hconn.mono fun ω h y hy => by
    rw [(h ⟨y, hy⟩).1.isPreconnected.connectedComponentIn hy]
    exact (h ⟨y, hy⟩).2
  have hB : P25.LSet 𝒦 P (fun ω => P25.fieldH hφ c (h ω)) B
      (fun ω => P25.fieldH hφ c (g ω)) (fun _ _ => e - c) :=
    { le := hR.le
      meas := (measurable_rem hφ).comp hR.om
      rel := fun _ => rem_open hφ _
      gm := (measurable_fieldH hφ c).comp hR.gm
      cond := side_cond hφ hR hsub c
      harm := ae_of_all _ fun ω =>
        side_harmonic hφ (hsub ω) (fun z _ => hharm z trivial) c
      eq := hmean.mono fun ω hm ψ hψ =>
        side_mean hφ (hsub ω) c (fun z _ => hharm z trivial) hm ψ hψ
      cells := hcellE.mono fun ω h => side_cells hφ (hsub ω) h }
  have hd : MeasurableSpace.comap L inferInstance ≤ MeasurableSpace.comap
      (fun ω => P25.fieldH hφ c (h ω)) inferInstance :=
    (measurable_iff_comap_le.1 (hmap.1.comp (comap_measurable h))).trans
      (P25.comap_fieldH hφ h c)
  have hci : LQGMetric.CondIndepEv
      (MeasurableSpace.comap (fun ω => P25.fieldH hφ c (h ω)) inferInstance)
      (MeasurableSpace.comap L inferInstance) 𝒦 P :=
    InteractingSLE.Sec6.condIndepEv_of_le_aeSigma hh.measurable.comap_le hR.le
      (hd.trans fun S hS => ⟨S, hS, EventuallyEqSet.rfl⟩)
  have hcells : ∀ᵐ ω ∂P, ∀ z ∈ H \ (P25.setH φ (L ω).trace ∪ B ω),
      IsSimplyConnected (connectedComponentIn (H \ (P25.setH φ (L ω).trace ∪ B ω)) z) := by
    filter_upwards [hA.cells, hB.cells] with ω h1 h2
    exact P1099.union_cells (hA.rel ω).2 (hB.rel ω).2 h1 h2
  obtain ⟨gC, vC, hC⟩ := hJ Ω (MeasurableSpace.comap L inferInstance) 𝒦 P _ _ B _ _ _ _
    hh hA hB hci hcells
  -- one deterministic point
  have key : ∀ n, rationalPoint n ∈ points U → ∀ᵐ ω ∂P, rationalPoint n ∈ points (E ω) →
      ∃ i, CellIndex U (L ω) i ∧ E ω ≤ S10.cell U (L ω) i := by
    intro n hn
    obtain ⟨z, hz, hzn⟩ := hφ.2.surjOn hn
    have havoid : ∀ᵐ ω ∂P, z ∉ P25.setH φ (L ω).trace := by
      have ha := P201.point_null hU hp hp hP (hφ.2.mapsTo hz)
      exact (ae_of_ae_map (hR.hm.prodMk hL).aemeasurable ha).mono fun ω hω hm => hω hm.2
    have hzB : ∀ ω, rationalPoint n ∈ points (E ω) → z ∈ H \ B ω := fun ω hω => by
      show z ∈ H \ rem φ (E ω)
      rw [compl_rem hφ (hsub ω)]
      exact ⟨hz, by show φ z ∈ points (E ω); rw [hzn]; exact hω⟩
    let G : Set Ω := {ω | z ∉ B ω}
    have hG : MeasurableSet[𝒦] G := by
      have hGe : G = E ⁻¹' {W : Window | rationalPoint n ∈ points W} := by
        ext ω
        refine ⟨fun hω => ?_, fun hω => (hzB ω hω).2⟩
        have h1 : z ∈ H \ rem φ (E ω) := ⟨hz, hω⟩
        rw [compl_rem hφ (hsub ω)] at h1
        have h2 : φ z ∈ points (E ω) := h1.2
        rwa [hzn] at h2
      rw [hGe]
      exact hR.om (P201.meas_mem _)
    have hσ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 2 * heightGap ≤ σ * (e - c) := by
      rcases le_total 0 (e - c) with h0 | h0
      · exact ⟨1, Or.inl rfl, by rwa [one_mul, ← abs_of_nonneg h0]⟩
      · exact ⟨-1, Or.inr rfl, by rw [neg_one_mul, ← abs_of_nonpos h0]; exact he⟩
    obtain ⟨σ, hσ, hgap⟩ := hσ
    have hx := P1020.ae_component_subset P802.Extremal_of
      (MeasurableSpace.comap L inferInstance) 𝒦 _ P _ _ B _ _ gC _ _ vC
      hh hA hB hC le_sup_left le_sup_right (2 * heightGap) hp
      (fun δ hδ y => ae_of_all _ fun ω => P25.pt_bound hφ hp.le (L ω) δ hδ y)
      z hz havoid G hG (ae_of_all _ fun ω hω => hω) σ hσ
      (ae_of_all _ fun ω _ y _ _ => by
        have h1 := P25.abs_lm hp.le (U := U) (c := c) (L ω) (φ y)
        have h2 : σ * P25.valH φ U (2 * heightGap) c (L ω) y ≤ 2 * heightGap := by
          have h3 := abs_le.1 h1
          rcases hσ with rfl | rfl
          · rw [one_mul]; exact h3.2
          · rw [neg_one_mul]; exact neg_le.1 h3.1
        exact h2.trans hgap)
    filter_upwards [hx, havoid, hconn] with ω hω ha hcn hnE
    have hzB' := hzB ω hnE
    obtain ⟨i, hi, hcell⟩ := image_subset_cell hφ (A := L ω) ⟨hz, ha⟩
    refine ⟨i, hi, ?_⟩
    have hcon : IsConnected (H \ B ω) := side_connected hφ (hsub ω) (hcn ⟨_, hnE⟩).1
    have hs := hω hzB'.2
    rw [hcon.isPreconnected.connectedComponentIn hzB'] at hs
    intro x hx
    have hx' : x ∈ φ '' (H \ rem φ (E ω)) := by rw [image_rem hφ (hsub ω)]; exact hx
    exact hcell (image_mono hs hx')
  have hall := ae_all_iff.2 fun n => (Classical.em (rationalPoint n ∈ points U)).elim
    (fun hn => key n hn) (fun hn => ae_of_all P fun ω hω => (hn (hsub ω hω)).elim)
  filter_upwards [hall] with ω hω hne
  obtain ⟨n, hn⟩ := P202.denseRange_rationalPoint.exists_mem_open (E ω).isOpen hne
  exact hω n hn

end CriticalFK.P1171
