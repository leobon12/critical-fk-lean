import CriticalFK.P203SignedRestriction
import CriticalFK.P203SignedDiskLaw
import CriticalFK.P203JointVariation
import CriticalFK.P38NodeDomains
import IGBlueprint.Lib.N79_1RulCryCmp

/-! Joint local observations of the original field and signed counting
measure. The only geometric error left in the bound is the failure of a
common separating cell; it is not inferred from either loop marginal. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P203
open S10 P38

/-- The two trees have an active domain separating the observed ball from
the exterior of the field-comparison window. -/
def CommonSignedCell (r : ℝ) (N U V : Window) (c b : ℝ)
    (k : Fld U) (l : Fld V) : Prop :=
  ∃ s t : List ℕ, ActiveNode U c k s ∧ ActiveNode V b l t ∧
    (nodeState U c k s).1 = (nodeState V b l t).1 ∧
    Metric.closedBall (0 : ℂ) r ⊆ points (nodeState U c k s).1 ∧
    (nodeState U c k s).1 ≤ N

theorem measurableSet_commonSignedCell (h : S43.U6_1a)
    (r : ℝ) (N U V : Window) (c b : ℝ) :
    MeasurableSet {p : Fld U × Fld V | CommonSignedCell r N U V c b p.1 p.2} := by
  simp_rw [CommonSignedCell, ofPred_exists]
  apply MeasurableSet.iUnion
  intro s
  apply MeasurableSet.iUnion
  intro t
  have h₁ : Measurable (fun p : Fld U × Fld V => (c, p.1)) :=
    measurable_const.prodMk measurable_fst
  have h₂ : Measurable (fun p : Fld U × Fld V => (b, p.2)) :=
    measurable_const.prodMk measurable_snd
  have hs := ((measurable_nodeState h.1 U s).comp h₁).fst
  have ht := ((measurable_nodeState h.1 V t).comp h₂).fst
  exact (h₁ (measurableSet_activeNode h.1 U s)).inter
    ((h₂ (measurableSet_activeNode h.1 V t)).inter
      ((Lib.N79_1Rul.Cry.measurableSet_eq hs ht).inter
        ((hs (Lib.N2_3.measurableSet_subset_window (isCompact_closedBall 0 r))).inter
          (hs (Lib.N25_1.measurableSet_le_window N)))))

def signedLocalObservation (U N : Window) (c : ℝ) (O : Set ST3.Sphere)
    (k : Fld U) : LocalAuxiliaryField N × Measure S10.Wall :=
  (reduceField commonPeriod (restrictField N k),
    localWallCounting O (signedDiskSystem U c k))

theorem measurable_signedLocalObservation (h : S43.U6_1a)
    {U N : Window} (hU : Bornology.IsBounded (points U)) (hNU : N ≤ U)
    (c : ℝ) {O : Set ST3.Sphere} (hO : IsOpen O) :
    Measurable (signedLocalObservation U N c O) :=
  ((Lib.N21_2Fin.measurable_reduce _).comp
    (Lib.N25_2.measurable_restrictField hNU)).prodMk
      ((measurable_localWallCounting hO).comp
        ((measurable_signedDiskSystem h.1 hU).comp
          (measurable_const.prodMk measurable_id)))

theorem commonCell_signed_joint_error_le (h : S43.U6_1a)
    {N U V : Window} (hU : S43.BoundedDisk U) (hV : S43.BoundedDisk V)
    (hNU : N ≤ U) (hNV : N ≤ V) (c b r : ℝ)
    (Q : ProbabilityMeasure (Fld U × Fld V))
    (hQ₁ : (Q : Measure (Fld U × Fld V)).map Prod.fst = gffLaw U (fun _ => c))
    (hQ₂ : (Q : Measure (Fld U × Fld V)).map Prod.snd = gffLaw V (fun _ => b)) :
    (Q : Measure (Fld U × Fld V)) {p |
      signedLocalObservation U N c (S43.disk r) p.1 ≠
        signedLocalObservation V N b (S43.disk r) p.2} ≤
      (Q : Measure (Fld U × Fld V)) {p |
        reduceField commonPeriod (restrictField N p.1) ≠
          reduceField commonPeriod (restrictField N p.2)} +
      (Q : Measure (Fld U × Fld V)) {p | ¬ CommonSignedCell r N U V c b p.1 p.2} := by
  have h₁ := ae_signedCellReading h hU c
  have h₂ := ae_signedCellReading h hV b
  have h₃ := ae_localWallCounting_cell h hU c
  have h₄ := ae_localWallCounting_cell h hV b
  have h₅ := s43_ae_node_boundedDisk h hU c
  rw [← hQ₁] at h₁ h₃ h₅
  rw [← hQ₂] at h₂ h₄
  refine (measure_mono_ae ?_).trans (measure_union_le _ _)
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h₁,
    ae_of_ae_map measurable_snd.aemeasurable h₂,
    ae_of_ae_map measurable_fst.aemeasurable h₃,
    ae_of_ae_map measurable_snd.aemeasurable h₄,
    ae_of_ae_map measurable_fst.aemeasurable h₅] with p hk hl hkc hlc hd
  intro hne
  by_cases he : reduceField commonPeriod (restrictField N p.1) =
      reduceField commonPeriod (restrictField N p.2)
  · apply Or.inr
    rintro ⟨s, t, hs, ht, hst, hi, ho⟩
    apply hne
    apply Prod.ext he
    exact localWallCounting_eq_of_common_domain hk hl hkc hlc hNU hNV ho
      (hd s hs) hs ht rfl hst.symm he
      (image_mono (Metric.ball_subset_closedBall.trans hi))
  · exact Or.inl he

/-- Total variation of the complete local pair, under any coupling of the
two original fields. No independence of the decorations is introduced. -/
theorem signedLocal_tv_le (h : S43.U6_1a)
    {N U V : Window} (hU : S43.BoundedDisk U) (hV : S43.BoundedDisk V)
    (hNU : N ≤ U) (hNV : N ≤ V) (c b r : ℝ)
    (Q : ProbabilityMeasure (Fld U × Fld V))
    (hQ₁ : (Q : Measure (Fld U × Fld V)).map Prod.fst = gffLaw U (fun _ => c))
    (hQ₂ : (Q : Measure (Fld U × Fld V)).map Prod.snd = gffLaw V (fun _ => b)) :
    tv ((gffLaw U (fun _ => c)).map (signedLocalObservation U N c (S43.disk r)))
      ((gffLaw V (fun _ => b)).map (signedLocalObservation V N b (S43.disk r))) ≤
      ((Q : Measure (Fld U × Fld V)) {p |
        reduceField commonPeriod (restrictField N p.1) ≠
          reduceField commonPeriod (restrictField N p.2)}).toReal +
      ((Q : Measure (Fld U × Fld V)) {p | ¬ CommonSignedCell r N U V c b p.1 p.2}).toReal := by
  have hO : IsOpen (S43.disk r) := OnePoint.isOpen_image_coe.2 Metric.isOpen_ball
  have ht := tv_le_of_coupling (Q : Measure (Fld U × Fld V)) _ _ hQ₁ hQ₂
    (measurable_signedLocalObservation h hU.2 hNU c hO)
    (measurable_signedLocalObservation h hV.2 hNV b hO)
  have hb := ENNReal.toReal_mono (by finiteness)
    (commonCell_signed_joint_error_le h hU hV hNU hNV c b r Q hQ₁ hQ₂)
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at hb
  exact ht.trans hb

/-- The complete signed disk samples can be retained in the same coupling.
This is stronger than a coupling of the unmarked loop marginals. -/
theorem signedDiskLaw_coupling (h : S43.U6_1a)
    {U V : Window} (hU : S43.BoundedDisk U) (hV : S43.BoundedDisk V)
    (c b : ℝ) (Q : ProbabilityMeasure (Fld U × Fld V))
    (hQ₁ : (Q : Measure (Fld U × Fld V)).map Prod.fst = gffLaw U (fun _ => c))
    (hQ₂ : (Q : Measure (Fld U × Fld V)).map Prod.snd = gffLaw V (fun _ => b)) :
    ∃ P : ProbabilityMeasure ((Fld U × WallSystem) × (Fld V × WallSystem)),
      (P : Measure ((Fld U × WallSystem) × (Fld V × WallSystem))).map Prod.fst =
        (signedDiskLaw h U hU c : Measure (Fld U × WallSystem)) ∧
      (P : Measure ((Fld U × WallSystem) × (Fld V × WallSystem))).map Prod.snd =
        (signedDiskLaw h V hV b : Measure (Fld V × WallSystem)) ∧
      (P : Measure ((Fld U × WallSystem) × (Fld V × WallSystem))) =
        (Q : Measure (Fld U × Fld V)).map
        (fun p => (signedDiskSample U c p.1, signedDiskSample V b p.2)) := by
  exact decorate_coupling Q _ _ hQ₁ hQ₂
    ((measurable_signedDiskSystem h.1 hU.2).comp (measurable_const.prodMk measurable_id))
    ((measurable_signedDiskSystem h.1 hV.2).comp (measurable_const.prodMk measurable_id))

end CriticalFK.P203
