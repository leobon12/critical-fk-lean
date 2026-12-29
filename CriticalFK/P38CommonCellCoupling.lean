import CriticalFK.P38PeriodicCellAgreement
import CriticalFK.P38NodeDomains
import CriticalFK.P38AnnularSeparation
import IGBlueprint.Lib.N79_1RulCryCmp

/-! A measurable common-cell event and the exact error estimate for the
loop coupling. Finding the common cell is a separate geometric obligation;
agreement of the restricted fields alone is not used as a substitute. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P38

def CommonCell (r : ℝ) (N U V : Window) (c b : ℝ)
    (k : Fld U) (l : Fld V) : Prop :=
  ∃ s t : List ℕ, ActiveNode U c k s ∧ ActiveNode V b l t ∧
    (nodeState U c k s).1 = (nodeState V b l t).1 ∧
    Metric.closedBall (0 : ℂ) r ⊆ points (nodeState U c k s).1 ∧
    (nodeState U c k s).1 ≤ N

theorem measurableSet_commonCell
    (hF : S10.TwoValuedFamilySpec S10.twoValuedFamily)
    (r : ℝ) (N U V : Window) (c b : ℝ) :
    MeasurableSet {p : Fld U × Fld V | CommonCell r N U V c b p.1 p.2} := by
  simp_rw [CommonCell, ofPred_exists]
  apply MeasurableSet.iUnion
  intro s
  apply MeasurableSet.iUnion
  intro t
  have h₁ : Measurable (fun p : Fld U × Fld V => (c, p.1)) :=
    measurable_const.prodMk measurable_fst
  have h₂ : Measurable (fun p : Fld U × Fld V => (b, p.2)) :=
    measurable_const.prodMk measurable_snd
  have hs := ((measurable_nodeState hF U s).comp h₁).fst
  have ht := ((measurable_nodeState hF V t).comp h₂).fst
  exact (h₁ (measurableSet_activeNode hF U s)).inter
    ((h₂ (measurableSet_activeNode hF V t)).inter
      ((Lib.N79_1Rul.Cry.measurableSet_eq hs ht).inter
        ((hs (Lib.N2_3.measurableSet_subset_window (isCompact_closedBall 0 r))).inter
          (hs (Lib.N25_1.measurableSet_le_window N)))))

theorem CommonCell.agree {r : ℝ} {N U V : Window} {c b : ℝ}
    {k : Fld U} {l : Fld V} {Γ Δ : ST3.LoopCollection}
    (hc : CommonCell r N U V c b k l)
    (hΓ : CellReading U c k Γ) (hΔ : CellReading V b l Δ)
    (hU : ∀ s, ActiveNode U c k s → S43.BoundedDisk (nodeState U c k s).1)
    (hNU : N ≤ U) (hNV : N ≤ V)
    (he : reduceField unsignedPeriod (restrictField N k) =
      reduceField unsignedPeriod (restrictField N l)) :
    localCollection (S43.disk r) Γ = localCollection (S43.disk r) Δ := by
  obtain ⟨s, t, hs, ht, hst, hi, ho⟩ := hc
  apply hΓ.agree_inside_common_domain hΔ hNU hNV ho (hU s hs) hs ht rfl hst.symm he
  exact image_mono (Metric.ball_subset_closedBall.trans hi)

theorem commonCell_loop_error_le (h : S43.U6_1a)
    {N U V : Window} (hU : S43.BoundedDisk U) (hV : S43.BoundedDisk V)
    (hNU : N ≤ U) (hNV : N ≤ V) (c b r : ℝ)
    (Q : ProbabilityMeasure (Fld U × Fld V))
    (hQ₁ : (Q : Measure (Fld U × Fld V)).map Prod.fst = gffLaw U (fun _ => c))
    (hQ₂ : (Q : Measure (Fld U × Fld V)).map Prod.snd = gffLaw V (fun _ => b)) :
    (Q : Measure (Fld U × Fld V)) {p | localCollection (S43.disk r) (nestingCollectionReader U c p.1) ≠
        localCollection (S43.disk r) (nestingCollectionReader V b p.2)} ≤
      (Q : Measure (Fld U × Fld V)) {p | reduceField unsignedPeriod (restrictField N p.1) ≠
        reduceField unsignedPeriod (restrictField N p.2)} +
      (Q : Measure (Fld U × Fld V)) {p | ¬ CommonCell r N U V c b p.1 p.2} := by
  have h₁ := s43_ae_cellReading h hU c
  have h₂ := s43_ae_cellReading h hV b
  have h₃ := s43_ae_node_boundedDisk h hU c
  rw [← hQ₁] at h₁ h₃
  rw [← hQ₂] at h₂
  refine (measure_mono_ae ?_).trans (measure_union_le _ _)
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h₁,
    ae_of_ae_map measurable_snd.aemeasurable h₂,
    ae_of_ae_map measurable_fst.aemeasurable h₃] with p hp hq hd
  intro hne
  by_cases he : reduceField unsignedPeriod (restrictField N p.1) =
      reduceField unsignedPeriod (restrictField N p.2)
  · exact Or.inr fun hc => hne (hc.agree hp hq hd hNU hNV he)
  · exact Or.inl he

theorem exists_loop_coupling_of_commonCell (h : S43.U6_1a)
    {N U V : Window} (hU : S43.BoundedDisk U) (hV : S43.BoundedDisk V)
    (hNU : N ≤ U) (hNV : N ≤ V) (r : ℝ)
    (Q : ProbabilityMeasure (Fld U × Fld V))
    (hQ₁ : (Q : Measure (Fld U × Fld V)).map Prod.fst = gffLaw U (fun _ => 0))
    (hQ₂ : (Q : Measure (Fld U × Fld V)).map Prod.snd = gffLaw V (fun _ => 0)) :
    ∃ P : ProbabilityMeasure (ST3.LoopCollection × ST3.LoopCollection),
      (P : Measure (ST3.LoopCollection × ST3.LoopCollection)).map Prod.fst = s43DiskLaw h U hU ∧
      (P : Measure (ST3.LoopCollection × ST3.LoopCollection)).map Prod.snd = s43DiskLaw h V hV ∧
      (P : Measure (ST3.LoopCollection × ST3.LoopCollection)) {p | ∃ a : ST3.NonconstantLoop, a.val.trace ⊆ S43.disk r ∧
        p.1.multiplicity a ≠ p.2.multiplicity a} ≤
        (Q : Measure (Fld U × Fld V)) {p | reduceField unsignedPeriod (restrictField N p.1) ≠
          reduceField unsignedPeriod (restrictField N p.2)} +
        (Q : Measure (Fld U × Fld V)) {p | ¬ CommonCell r N U V 0 0 p.1 p.2} := by
  let F := Prod.map (nestingCollectionReader U 0) (nestingCollectionReader V 0)
  have hF : Measurable F :=
    (measurable_nestingCollectionReader_at h.1 hU.2 0).prodMap
      (measurable_nestingCollectionReader_at h.1 hV.2 0)
  let P := Q.map F
  have hmap : (P : Measure (ST3.LoopCollection × ST3.LoopCollection)) = (Q : Measure (Fld U × Fld V)).map F :=
    ProbabilityMeasure.toMeasure_map Q
  refine ⟨P, ?_, ?_, ?_⟩
  · rw [hmap, Measure.map_map measurable_fst hF]
    change (Q : Measure (Fld U × Fld V)).map (nestingCollectionReader U 0 ∘ Prod.fst) = _
    rw [← Measure.map_map (measurable_nestingCollectionReader_at h.1 hU.2 0)
      measurable_fst, hQ₁]
    rfl
  · rw [hmap, Measure.map_map measurable_snd hF]
    change (Q : Measure (Fld U × Fld V)).map (nestingCollectionReader V 0 ∘ Prod.snd) = _
    rw [← Measure.map_map (measurable_nestingCollectionReader_at h.1 hV.2 0)
      measurable_snd, hQ₂]
    rfl
  · have hd : IsOpen (S43.disk r) :=
      OnePoint.isOpen_image_coe.2 Metric.isOpen_ball
    rw [hmap, Measure.map_apply hF (measurableSet_local_discrepancy hd)]
    have hevent : F ⁻¹' {p | ∃ a : ST3.NonconstantLoop,
        a.val.trace ⊆ S43.disk r ∧ p.1.multiplicity a ≠ p.2.multiplicity a} =
        {p : Fld U × Fld V |
          localCollection (S43.disk r) (nestingCollectionReader U 0 p.1) ≠
          localCollection (S43.disk r) (nestingCollectionReader V 0 p.2)} := by
      ext p
      exact (localCollection_ne_iff (S43.disk r) _ _).symm
    rw [hevent]
    exact commonCell_loop_error_le h hU hV hNU hNV 0 0 r Q hQ₁ hQ₂

#print axioms measurableSet_commonCell
#print axioms commonCell_loop_error_le
#print axioms exists_loop_coupling_of_commonCell

end CriticalFK.P38
