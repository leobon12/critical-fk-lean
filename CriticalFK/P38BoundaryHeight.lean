import CriticalFK.P38BoundaryChart
import CriticalFK.P38RecursiveLaw
import IGBlueprint.Lib.N62_5FinSep
import IGBlueprint.Lib.N64_1FinBdv
import IGBlueprint.Lib.N24_1FinFld

/-! Boundary heights are measurable readings of the field in the cell.
The reading uses countably many charts and one sequence of thin tests in
each chart, so it can be transferred through the random nesting tree. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open scoped Classical

namespace CriticalFK.P38
open MoT.S05M2

theorem pullAdd_zero_eq_distPullback {U V : Window} {f : ℂ → ℂ}
    (hf : IsConformalBijection f U V) (k : Fld V) :
    pullAdd U f (fun _ => 0) k = distPullback hf k := by
  obtain ⟨P, hPs, hPe, _, hPj⟩ := Lib.N4_6FieldCompose.pullAdd_rule
    hf.1 hf.2.injOn hf.2.mapsTo (b := fun _ => (0 : ℝ)) continuousOn_const
  apply Lib.N25_2.fld_ext
  intro φ
  have he : P φ = confPushTest hf φ := by
    ext w
    by_cases hw : w ∈ points V
    · obtain ⟨z, hz, rfl⟩ := hf.2.surjOn hw
      exact mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2
        (QuantumZipper.CA.deriv_ne_zero_of_injOn U.isOpen hf.1 hf.2.injOn hz)))
        ((hPj φ z hz).trans (Lib.N24_1Fin.confPush_gen hf φ hz).symm)
    · have hP0 : P φ w = 0 := image_eq_zero_of_notMem_tsupport (fun h => hw (by
        obtain ⟨z, hz, he⟩ := hPs φ h
        exact he ▸ hf.2.mapsTo hz))
      have hQ0 : confPushTest hf φ w = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hw ((confPushTest hf φ).tsupport_subset h))
      rw [hP0, hQ0]
  rw [hPe, he, distPullback_apply]
  simp

theorem measurableSet_boundary_average :
    MeasurableSet {p : ℝ × HField | p.2 ∈ Lib.N62_5Fin.Avg (0, 1) p.1} := by
  have hm : MeasurableSet {p : ℝ × HField |
      Tendsto (fun n => p.2 (asTest hWin (thinTest (Lib.N62_5Fin.tst (0, 1)) n)) - p.1)
        atTop (𝓝 0)} :=
    measurableSet_tendsto (𝓝 0) fun n =>
      ((LQGMetric.measurable_distOn_apply _).comp measurable_snd).sub measurable_fst
  convert hm using 1
  ext p
  change Tendsto _ atTop (𝓝 p.1) ↔ _
  exact ⟨fun hp => by simpa using hp.sub_const p.1,
    fun hp => by simpa using hp.add_const p.1⟩

def BoundaryHeight (U : Window) (c : ℝ) (k : Fld U) : Prop :=
  ∀ n : ℕ, Disky U (S10.rationalPoint n) →
    pullAdd hWin (boundaryChart U (S10.rationalPoint n)) (fun _ => 0) k ∈
      Lib.N62_5Fin.Avg (0, 1) c

theorem measurableLocal_boundaryHeight : MeasurableLocalProperty BoundaryHeight := by
  intro V
  have hle : MeasurableSet {p : Window × ℝ × Fld V | p.1 ≤ V} :=
    measurable_fst (Lib.N25_1.measurableSet_le_window V)
  have hn (n : ℕ) : MeasurableSet {p : Window × ℝ × Fld V | p.1 ≤ V ∧
      (Disky p.1 (S10.rationalPoint n) →
        pullAdd hWin (boundaryChart p.1 (S10.rationalPoint n)) (fun _ => 0)
          (restrictField p.1 p.2.2) ∈ Lib.N62_5Fin.Avg (0, 1) p.2.1)} := by
    let z := S10.rationalPoint n
    let E : Set (Window × ℝ × Fld V) := {p | p.1 ≤ V ∧ Disky p.1 z}
    have hE : MeasurableSet E := hle.inter ((measurable_fst.prodMk measurable_const) meas_disky)
    let F (p : E) : ChartDomain V z × Fld V := (⟨p.val.1, p.property⟩, p.val.2.2)
    have hF : Measurable F :=
      (measurable_subtype_coe.fst.subtype_mk).prodMk measurable_subtype_coe.snd.snd
    have hB : MeasurableSet {p : E |
        pullAdd hWin (boundaryChart p.val.1 z) (fun _ => 0) p.val.2.2 ∈
          Lib.N62_5Fin.Avg (0, 1) p.val.2.1} :=
      (measurable_subtype_coe.snd.fst.prodMk
        ((measurable_boundaryChart_pull V z).comp hF)) measurableSet_boundary_average
    convert hle.diff (hE.subtype_image hB.compl) using 1
    ext p
    constructor
    · rintro ⟨hp, ha⟩
      refine ⟨hp, ?_⟩
      rintro ⟨q, hq, he⟩
      subst p
      apply hq
      simp only [mem_ofPred_eq]
      rw [← boundaryChart_pull_restrict q.property.1 q.property.2]
      exact ha q.property.2
    · rintro ⟨hp, ha⟩
      refine ⟨hp, fun hd => ?_⟩
      rw [boundaryChart_pull_restrict hp hd]
      by_contra hb
      exact ha ⟨⟨p, hp, hd⟩, hb, rfl⟩
  have he : {p : Window × ℝ × Fld V |
      p.1 ≤ V ∧ BoundaryHeight p.1 p.2.1 (restrictField p.1 p.2.2)} =
      ⋂ n : ℕ, {p | p.1 ≤ V ∧ (Disky p.1 (S10.rationalPoint n) →
        pullAdd hWin (boundaryChart p.1 (S10.rationalPoint n)) (fun _ => 0)
          (restrictField p.1 p.2.2) ∈ Lib.N62_5Fin.Avg (0, 1) p.2.1)} := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter, BoundaryHeight]
    exact ⟨fun hp n => ⟨hp.1, hp.2 n⟩, fun hp => ⟨(hp 0).1, fun n => (hp n).2⟩⟩
  rw [he]
  exact MeasurableSet.iInter hn

theorem ae_boundaryHeight {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) :
    ∀ᵐ k ∂gffLaw U (fun _ => c), BoundaryHeight U c k := by
  apply ae_all_iff.2
  intro n
  by_cases hz : Disky U (S10.rationalPoint n)
  · have hf := boundaryChart_disk hU hz.1
    have he := gff_map_distPullback_const Lib.N7_1F.hWin_adm
      (P202.admissible_of_dirichlet (Or.inl hU)) hf c
    have ha : ∀ᵐ k ∂gffLaw hWin (fun _ => c), k ∈ Lib.N62_5Fin.Avg (0, 1) c := by
      filter_upwards [Lib.N64_1Fin.bv_const c] with k hk
      exact Lib.N62_5Fin.avg_of hk (by norm_num) (subset_univ _)
    rw [← he] at ha
    have hb := (ae_map_iff (measurable_distPullback hf).aemeasurable
      (Lib.N62_5Fin.meas_avg (0, 1) c)).1 ha
    filter_upwards [hb] with k hk
    intro _
    rwa [pullAdd_zero_eq_distPullback hf]
  · exact Filter.Eventually.of_forall fun _ hk => (hz hk).elim

theorem s43_ae_node_boundaryHeight (h : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) :
    ∀ᵐ k ∂gffLaw U (fun _ => c), ∀ s, ActiveNode U c k s →
      BoundaryHeight (nodeState U c k s).1 (nodeState U c k s).2
        (restrictField (nodeState U c k s).1 k) :=
  ae_all_node_properties h.1 measurableLocal_boundaryHeight
    (fun _ hV c => ae_boundaryHeight hV c) hU c

#print axioms pullAdd_zero_eq_distPullback
#print axioms measurableLocal_boundaryHeight
#print axioms ae_boundaryHeight
#print axioms s43_ae_node_boundaryHeight

end CriticalFK.P38
