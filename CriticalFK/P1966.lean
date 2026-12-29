import CriticalFK.P1942Plan
import CriticalFK.P1966Split
import CriticalFK.P1966Decor

/-! P1966: **`P1942.Gap4`**: in the frame of three free marks J' splits into a coin and two free fields, independent of skeleton and marks. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1966
open ST3 S08 S48 P495 P1699 P1816 P1942
open S44 (levelLaw)
open S10 (AuxiliaryField)

/-- Moved loop, moved flag, moved charts: read from skeleton and marks. -/
def frame (w : Skel × P1699.Marks) : Side × (Bool → SphereClosureMap) :=
  (moveSide w.2 w.1.1.2,fun s => P622.moveClosure (ST2.normalizingMap w.2) (w.1.2.2 s))

theorem frame_measurable : Measurable frame := by
  refine sideOf_measurable.prodMk (Measurable.of_eval fun s => ?_)
  have h : Measurable fun w : Skel × P1699.Marks => (w.1.2.2 s,w.2) := ((measurable_pi_apply s).comp measurable_fst.snd.snd).prodMk measurable_snd
  exact P782.measurable_moveClosure.comp h

theorem charts_of {r : CutRecord} (h : RecordGood r) : SideCharts r.1.2.2.1 r.1.2.2.2 r.2.2.1 := fun b => by
  refine ⟨h.chart_injective b, ?_⟩
  obtain ⟨M, φ, h1, h2, h3, h4, h5, -⟩ := h.cut b
  refine ⟨M, φ, h1, h2, h3, h4.trans ?_, h5⟩
  have e : recordSide r b = xor r.1.2.2.2 b := by cases b <;> simp [recordSide]
  exact congrArg (sideDomain r.1.2.2.1) e

theorem skel_marks_measurable : Measurable fun x : CutRecord × P1699.Marks => (skel x.1,x.2) :=
  (skel_measurable.comp measurable_fst).prodMk measurable_snd

theorem frames_standard : StandardBorelSpace (Side × (Bool → SphereClosureMap)) := by
  have := side_standard
  have := P189.closure_standard
  infer_instance

instance half_prob : IsProbabilityMeasure halfLaw := by
  have : IsProbabilityMeasure (levelLaw 0) := inferInstance
  have : IsProbabilityMeasure S48.fairBit := inferInstance
  unfold halfLaw; infer_instance

/-- A finite law of moved loop, flag and charts for which `IsHalves.free` may be used. -/
theorem frames_exist {J : Measure CutRecord} (hJ : IsRec J) : ∃ ν : Measure (Side × (Bool → SphereClosureMap)), IsFiniteMeasure ν ∧
    (skelMarks J).map frame ≪ ν ∧ ν.map Prod.fst ≪ criticalDecoratedPalm.map (fun d => d.2.2) ∧ ∀ᵐ k ∂ν, SideCharts k.1.1 k.1.2 k.2 := by
  have := hJ.sigma
  have := P189.record_standard
  have := frames_standard
  have mw := skel_marks_measurable
  have mf : Measurable fun x : CutRecord × P1699.Marks => frame (skel x.1,x.2) := frame_measurable.comp mw
  refine ⟨(J ⊗ₘ freeMarks).toFinite.map fun x => frame (skel x.1,x.2), Measure.isFiniteMeasure_map _ _, ?_, ?_, ?_⟩
  · rw [skelMarks, Measure.map_map frame_measurable mw]
    exact (absolutelyContinuous_toFinite _).map mf
  · have m2 : Measurable fun x : CutRecord × P1699.Marks => P623.movedPalm x.1.1 x.2 := P782.measurable_moveRecord.fst
    rw [← hJ.moved, Measure.map_map (by fun_prop) m2, Measure.map_map measurable_fst mf]
    exact (toFinite_absolutelyContinuous _).map (measurable_fst.comp mf)
  · refine P192.ae_map_push mf ?_
    exact (toFinite_absolutelyContinuous _).ae_le (hJ.good'.mono fun x h => charts_of h)

/-- The loops of the record in the new frame are the loops of J'. -/
theorem drawn_loops [IsMarkovKernel P1853.seenKernel] {Q : Kernel (Loop × Bool) AuxiliaryField} (hQ : IsHalves Q) {J : Measure CutRecord} (hJ : IsRec J) :
    ∀ᵐ y ∂drawn J, (P782.moveRecord y.1).1.2.1 = loopsOf y.2 := by
  have := hJ.sigma
  have m5 : Measurable fun x : CutRecord × P1699.Marks => (P782.moveRecord x).1 := P782.measurable_moveRecord.fst
  have e : (drawn J).map (fun y => ((P782.moveRecord y.1).1,y.2)) = signedPalm := by
    refine (compProd_push (κ := seenAt) m5).trans ?_
    rw [signedPalm, ← hJ.moved]; rfl
  have m6 : Measurable fun y : (CutRecord × P1699.Marks) × AuxiliaryField => ((P782.moveRecord y.1).1,y.2) := (m5.comp measurable_fst).prodMk measurable_snd
  have h := hQ.loops
  rw [← e] at h
  exact ae_of_ae_map m6.aemeasurable h

theorem half_loops : ∀ᵐ v ∂halfLaw, ∀ b, P650.LoopsIn (P650.nst (v.2 b)) := by
  refine Measure.quasiMeasurePreserving_snd.ae (p := fun v : Bool → Fld dWin => ∀ b, P650.LoopsIn (P650.nst (v b))) ?_
  exact ae_all_iff.2 fun b => (Measure.quasiMeasurePreserving_eval (fun _ : Bool => levelLaw 0) b).ae P650.ae_loopsIn

/-- The nested loops of the fields are the loops of the record: one side, one chart, one collection of traces. -/
theorem loops_same {r : CutRecord} {Γ : LoopCollection} (h : RecordGood r) (e : r.1.2.1 = Γ) {Δ : LoopCollection} (b : Bool) (hΔ : P650.LoopsIn Δ)
    (d : InteriorDecoration Γ Δ (sideDomain r.1.2.2.1 (xor r.1.2.2.2 b)) (r.2.2.1 b)) : r.2.2.2 b = Δ := by
  have d2 := h.decoration b
  have es : recordSide r b = xor r.1.2.2.2 b := by cases b <;> simp [recordSide]
  rw [e, es] at d2
  exact decor_eq (h.chart_injective b) d2 d ⟨⟨(h.disk_loops b).1, (h.regular b).2.2.2.2.1.2⟩, (h.disk_loops b).2⟩ hΔ

/-- **The reading F** on (skeleton, marks, J'), before it is carried to the records. -/
theorem reading_exists {Q : Kernel (Loop × Bool) AuxiliaryField} (hQ : IsHalves Q) (hN : Nested Q) {J : Measure CutRecord} (hJ : IsRec J) (iQ : IsMarkovKernel Q) :
    ∃ G : (Skel × P1699.Marks) × AuxiliaryField → Bool × (Bool → Fld dWin), Measurable G ∧
      (skelMarks J ⊗ₘ Q.comap (fun w => moveSide w.2 w.1.1.2) sideOf_measurable).map (fun q => (q.1,G q)) = (skelMarks J).prod halfLaw ∧
      (∀ᵐ q ∂skelMarks J ⊗ₘ Q.comap (fun w => moveSide w.2 w.1.1.2) sideOf_measurable, ReadsAt q.2 (frame q.1).1.1 (frame q.1).2 (G q)) ∧
      ∀ᵐ q ∂skelMarks J ⊗ₘ Q.comap (fun w => moveSide w.2 w.1.1.2) sideOf_measurable, ∀ v, ReadsAt q.2 (frame q.1).1.1 (frame q.1).2 v → ∀ b,
        InteriorDecoration (loopsOf q.2) (P650.nst (v.2 b)) (sideDomain (frame q.1).1.1 (xor (frame q.1).1.2 b)) ((frame q.1).2 b) ∧
          (P650.nst (v.2 b)).IsSimpleDisjoint := by
  have := hJ.sigma
  have : StandardBorelSpace (Fld dWin) := LQGMetric.standardBorelSpace_distOn dWin
  have sW : SFinite (skelMarks J) := by unfold skelMarks; infer_instance
  obtain ⟨ν, fν, ac, n1, n2⟩ := frames_exist hJ
  obtain ⟨F, mF, F1, F2⟩ := hQ.free ν inferInstance n1 n2
  have N2 := hN ν inferInstance n1 n2
  exact ⟨fun q => F (frame q.1,q.2), mF.comp ((frame_measurable.comp measurable_fst).prodMk measurable_snd), pulled_law mF F1 frame_measurable ac,
    pulled_ae (p := fun y => ReadsAt y.2 y.1.1.1 y.1.2 (F y)) frame_measurable ac F2,
    pulled_ae (p := fun y => ∀ v, ReadsAt y.2 y.1.1.1 y.1.2 v → ∀ b, InteriorDecoration (loopsOf y.2) (P650.nst (v.2 b))
      (sideDomain y.1.1.1 (xor y.1.1.2 b)) (y.1.2 b) ∧ (P650.nst (v.2 b)).IsSimpleDisjoint) frame_measurable ac N2⟩

/-- **`P1942.Gap4`**. -/
theorem Gap4_of (h9 : CriticalFK.S08.P5_9) (hC : CriticalFK.S02.CLE4SphereLaw) (h6 : CriticalFK.S10.P6_1) : CriticalFK.P1942.Gap4 := by
  intro Q hQ hN J hJ hl
  have iQ := hQ.markov
  have := hJ.sigma
  have := seen_markov hC h6
  have hlaw := split_law hC (loopsOf_measurable h6) (side_sigma h9 hJ) hQ (palm_good hC h9) hJ hl
  have mD : Measurable fun y : (CutRecord × P1699.Marks) × AuxiliaryField => ((skel y.1.1,y.1.2),y.2) :=
    (skel_marks_measurable.comp measurable_fst).prodMk measurable_snd
  obtain ⟨G, mG, law, reads, nest⟩ := reading_exists hQ hN hJ iQ
  rw [← hlaw] at law reads nest
  have hin : ∀ᵐ q ∂(drawn J).map (fun y => ((skel y.1.1,y.1.2),y.2)), ∀ b, P650.LoopsIn (P650.nst ((G q).2 b)) := by
    have h1 : ∀ᵐ q ∂(skelMarks J).prod halfLaw, ∀ b, P650.LoopsIn (P650.nst (q.2.2 b)) := Measure.quasiMeasurePreserving_snd.ae half_loops
    rw [← law] at h1
    exact ae_of_ae_map (measurable_fst.prodMk mG).aemeasurable h1
  have hgood : ∀ᵐ y ∂drawn J, RecordGood (P782.moveRecord y.1) := by
    have e : (drawn J).map Prod.fst = J ⊗ₘ freeMarks := Measure.fst_compProd _ _
    exact ae_of_ae_map measurable_fst.aemeasurable (by rw [e]; exact hJ.good')
  have a5 := ae_of_ae_map mD.aemeasurable reads
  have a4 := ae_of_ae_map mD.aemeasurable nest
  refine ⟨fun y => G ((skel y.1.1,y.1.2),y.2), ⟨mG.comp mD, ?_, ?_, a5⟩⟩
  · rw [Measure.map_map (measurable_fst.prodMk mG) mD] at law
    exact law
  · filter_upwards [drawn_loops hQ hJ, ae_of_ae_map mD.aemeasurable hin, hgood, a4, a5] with y b1 b2 b3 b4 b5 b
    exact loops_same b3 b1 b (b2 b) (b4 _ b5 b).1

end CriticalFK.P1966
#print axioms CriticalFK.P1966.Gap4_of
