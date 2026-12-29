import CriticalFK.P1699Pair
import CriticalFK.P1699Even
import CriticalFK.P1699Cells
import CriticalFK.P1637Tree
import CriticalFK.P1637Bare
import CriticalFK.P1361Tight

/-! P1699: the kernel from the pair of fans to the embedded sphere: a cut record given its two rooted disks, a frame with red third
mark, and last three free area marks. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical ProbabilityTheory
namespace CriticalFK.P1699
open ST3 S08 S48 P495 I01 P1637

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- A record, the label of the start of the ring, the frame. -/
abbrev Draw := (CutRecord × ℝ) × Marks

def recordOf (a : Draw) : CutRecord := P782.moveRecord (a.1.1, a.2)

theorem recordOf_measurable : Measurable recordOf :=
  P782.measurable_moveRecord.comp (measurable_fst.fst.prodMk measurable_snd)

/-- The two rooted root disks of a pair of fans. -/
def rootsOf (Φ : FanSpace T Z) (q : Core Z) : LoopDisk × LoopDisk := (Φ.rooted (q.2.2 false) [], Φ.rooted (q.2.2 true) [])

theorem rootsOf_measurable {Φ : FanSpace T Z} (h : IsFan Φ) (h0 : Φ.start = none) : Measurable (rootsOf Φ) := by
  have m := (rooted_law h h0).1
  exact (m.comp ((measurable_pi_apply false).comp measurable_snd.snd)).prodMk (m.comp ((measurable_pi_apply true).comp measurable_snd.snd))

def heightOf (s : ℝ) (r : CutRecord) : ℝ := Real.log s - Real.log r.2.1.1.1

/-- The embedded sphere which is read off. -/
def body (Φ : FanSpace T Z) (q : Core Z) (a : Draw) (m : Marks) : EmbeddedPart :=
  ((((((recordOf a).1.1, (recordOf a).1.2.1), m), ((recordOf a).1.2.2.1, false)), heightOf q.2.1 a.1.1),
    placesM Φ (q.2.2, (recordOf a).2.2.1))

theorem body_measurable {Φ : FanSpace T Z} (h : IsFan Φ) : Measurable fun v : Core Z × Draw × Marks => body Φ v.1 v.2.1 v.2.2 := by
  have m1 : Measurable fun v : Core Z × Draw × Marks => recordOf v.2.1 := recordOf_measurable.comp measurable_snd.fst
  have m2 : Measurable fun v : Core Z × Draw × Marks => heightOf v.1.2.1 v.2.1.1.1 := by
    have l1 : Measurable fun v : Core Z × Draw × Marks => v.1.2.1 := by fun_prop
    have l2 : Measurable fun v : Core Z × Draw × Marks => v.2.1.1.1.2.1.1.1 := by fun_prop
    exact (Real.measurable_log.comp l1).sub (Real.measurable_log.comp l2)
  have m3 : Measurable fun v : Core Z × Draw × Marks => placesM Φ (v.1.2.2, (recordOf v.2.1).2.2.1) :=
    (placesM_measurable h).comp ((by fun_prop : Measurable fun v : Core Z × Draw × Marks => v.1.2.2).prodMk m1.snd.snd.fst)
  exact ((((m1.fst.fst.prodMk m1.fst.snd.fst).prodMk measurable_snd.snd).prodMk (m1.fst.snd.snd.fst.prodMk measurable_const)).prodMk m2).prodMk m3

section kernel
variable (κ : Kernel (LoopDisk × LoopDisk) (CutRecord × ℝ))

/-- The record given the disks, then the frame. -/
def drawK : Kernel (LoopDisk × LoopDisk) Draw := κ ⊗ₖ redMarks.comap (fun v => v.2.1.1) (by fun_prop)

/-- Then the free marks. -/
def lastMarks : Kernel Draw Marks := P782.palmMarks.comap (fun a => (recordOf a).1) recordOf_measurable.fst
instance : IsMarkovKernel lastMarks := by unfold lastMarks; infer_instance

def allK : Kernel (LoopDisk × LoopDisk) (Draw × Marks) := drawK κ ⊗ₖ lastMarks.comap Prod.snd measurable_snd

instance [IsMarkovKernel κ] : IsMarkovKernel (drawK κ) := by unfold drawK; infer_instance
instance [IsMarkovKernel κ] : IsMarkovKernel (allK κ) := by unfold allK; infer_instance

theorem drawK_lintegral [IsMarkovKernel κ] (y : LoopDisk × LoopDisk) {f : Draw → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ a, f a ∂drawK κ y = ∫⁻ x, ∫⁻ p, f (x, p) ∂redMarks x.1.1 ∂κ y := by
  unfold drawK
  rw [Kernel.lintegral_compProd _ _ _ hf]; rfl

theorem allK_lintegral [IsMarkovKernel κ] (y : LoopDisk × LoopDisk) {f : Draw × Marks → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ a, f a ∂allK κ y = ∫⁻ a, ∫⁻ m, f (a, m) ∂P782.palmMarks (recordOf a).1 ∂drawK κ y := by
  unfold allK
  rw [Kernel.lintegral_compProd _ _ _ hf]; rfl

variable {Φ : FanSpace T Z} (h : IsFan Φ) (h0 : Φ.start = none)

/-- **The kernel.** -/
def embedK : Kernel (Core Z) EmbeddedPart :=
  (Kernel.id ×ₖ (allK κ).comap (rootsOf Φ) (rootsOf_measurable h h0)).map fun v => body Φ v.1 v.2.1 v.2.2

instance [IsMarkovKernel κ] : IsMarkovKernel (embedK κ h h0) := by
  unfold embedK; exact Kernel.IsMarkovKernel.map _ (body_measurable h)

theorem embedK_apply [IsMarkovKernel κ] (q : Core Z) : embedK κ h h0 q = (allK κ (rootsOf Φ q)).map fun v => body Φ q v.1 v.2 := by
  unfold embedK
  rw [Kernel.map_apply _ (body_measurable h), Kernel.prod_apply, Kernel.id_apply, Kernel.comap_apply, Measure.dirac_prod,
    Measure.map_map (body_measurable h) measurable_prodMk_left]
  rfl

theorem embedK_lintegral [IsMarkovKernel κ] (q : Core Z) {f : EmbeddedPart → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ E, f E ∂embedK κ h h0 q = ∫⁻ a, ∫⁻ m, f (body Φ q a m) ∂P782.palmMarks (recordOf a).1 ∂drawK κ (rootsOf Φ q) := by
  have hb : Measurable fun v : Draw × Marks => body Φ q v.1 v.2 := (body_measurable h).comp (measurable_prodMk_left (x := q))
  rw [embedK_apply, lintegral_map hf hb]
  exact allK_lintegral κ _ (hf.comp hb)

/-- The marks are free. -/
theorem embedK_marks [IsMarkovKernel κ] (q : Core Z) : FreeMarks (embedK κ h h0 q) := by
  intro A B hA hB
  have hA' : MeasurableSet (erase ⁻¹' A) := erase_measurable hA
  have hS : MeasurableSet {E | erase E ∈ A ∧ marksOf E ∈ B} := hA'.inter (marksOf_measurable hB)
  have hg : Measurable fun E => (erase ⁻¹' A).indicator (fun E => ST2.threeAreaMarks (areaOf E) B) E := (marks_measurable hB).indicator hA'
  rw [← lintegral_indicator_one hS, ← lintegral_indicator hA', embedK_lintegral κ h h0 q (measurable_one.indicator hS),
    embedK_lintegral κ h h0 q hg]
  refine lintegral_congr fun a => ?_
  have he : ∀ m m', erase (body Φ q a m) = erase (body Φ q a m') := fun m m' => rfl
  let m₀ : Marks := fun _ => OnePoint.infty
  by_cases hc : erase (body Φ q a m₀) ∈ A
  · have e1 : ∀ m, {E | erase E ∈ A ∧ marksOf E ∈ B}.indicator (1 : EmbeddedPart → ℝ≥0∞) (body Φ q a m) = B.indicator 1 m := fun m => by
      have : (body Φ q a m ∈ {E | erase E ∈ A ∧ marksOf E ∈ B}) ↔ m ∈ B := ⟨fun k => k.2, fun k => ⟨hc, k⟩⟩
      simp only [indicator, this]; rfl
    have e2 : ∀ m, (erase ⁻¹' A).indicator (fun E => ST2.threeAreaMarks (areaOf E) B) (body Φ q a m) =
        P782.palmMarks (recordOf a).1 B := fun m => indicator_of_mem (s := erase ⁻¹' A) (show erase (body Φ q a m) ∈ A from hc) _
    simp only [e1, e2, lintegral_indicator_one hB, lintegral_const, measure_univ, mul_one]
  · have e1 : ∀ m, {E | erase E ∈ A ∧ marksOf E ∈ B}.indicator (1 : EmbeddedPart → ℝ≥0∞) (body Φ q a m) = 0 := fun m =>
      indicator_of_notMem (fun k => hc k.1) _
    have e2 : ∀ m, (erase ⁻¹' A).indicator (fun E => ST2.threeAreaMarks (areaOf E) B) (body Φ q a m) = 0 := fun m =>
      indicator_of_notMem (s := erase ⁻¹' A) (show ¬ erase (body Φ q a m) ∈ A from hc) _
    simp only [e1, e2]

/-! The sphere which is read off is the sphere of the record with the cells glued by its own weld, seen in the frame. -/

/-- The cells glued by the weld of the record, before the change of frame. -/
def cellsOf (Φ : FanSpace T Z) (q : Core Z) (r : CutRecord) (A : S12.Address) : Set ST1.Sphere := gluedCell Φ q.2 r.2.2.1 A

theorem cellsOf_closed {q : Core Z} (hs : ∀ s a, P660.GoodStep T (Φ.node (q.2.2 s) a)) (r : CutRecord) (A : S12.Address) :
    IsClosed (cellsOf Φ q r A) := by
  have h1 : ContinuousOn (closureExtension (r.2.2.1 (P661.sideOf A).1)) (Metric.closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (r.2.2.1 (P661.sideOf A).1).continuous.congr fun z => ?_
    exact (show closureExtension (r.2.2.1 (P661.sideOf A).1) z.1 = _ from dite_eq_left z.2).symm
  have h2 : IsCompact (Φ.view (q.2.2 (P661.sideOf A).1) (P661.sideOf A).2 '' Metric.closedBall 0 1) :=
    (isCompact_closedBall _ _).image_of_continuousOn (view_continuous (hs _) _ [])
  exact (h2.image_of_continuousOn (h1.mono (image_subset_iff.2 (P660.view_maps (hs _) _ [])))).isClosed

theorem body_places {q : Core Z} (hs : ∀ s a, P660.GoodStep T (Φ.node (q.2.2 s) a))
    (hk : ∀ s a, Φ.path (q.2.2 s) a ∈ P660.RankSet) (x : CutRecord × ℝ) (p : Marks) :
    placesM Φ (q.2.2, (recordOf (x, p)).2.2.1) = placesIn (cellsOf Φ q x.1) p := by
  rw [places_eq (q := q.2) hs hk]
  funext A i
  have e : gluedCell Φ q.2 (recordOf (x, p)).2.2.1 A = (ST2.normalizingMap p).symm '' cellsOf Φ q x.1 A := by
    unfold cellsOf gluedCell
    refine Eq.trans (image_congr fun w hw => ?_) (image_image _ _ _).symm
    exact P622.closure_move _ _ ((image_subset_iff.2 (P660.view_maps (hs _) _ [])) hw)
  simp only [placesOf, placesIn, e]

theorem body_framed {q : Core Z} (hs : ∀ s a, P660.GoodStep T (Φ.node (q.2.2 s) a))
    (hk : ∀ s a, Φ.path (q.2.2 s) a ∈ P660.RankSet) (x : CutRecord × ℝ) (p m : Marks) :
    body Φ q (x, p) m = framed x.1.1 (heightOf q.2.1 x.1) (cellsOf Φ q x.1) p m := by
  unfold body framed
  rw [body_places hs hk]; rfl

/-- The frame is even as soon as the fans and the records are good. -/
theorem embedK_face [IsMarkovKernel κ] {q : Core Z} (hs : ∀ s a, P660.GoodStep T (Φ.node (q.2.2 s) a))
    (hk : ∀ s a, Φ.path (q.2.2 s) a ∈ P660.RankSet) (hq : ∀ᵐ x ∂κ (rootsOf Φ q), PalmGood x.1.1) : EvenFace (embedK κ h h0 q) := by
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  have hr : Measurable fun w : MarkedTarget × Placements => redMass w.1 := redMass_measurable.comp measurable_fst
  have hR : Measurable fun w : MarkedTarget × Placements => redMass w.1 * φ w := hr.mul hφ
  have hb : Measurable fun v : Draw × Marks => body Φ q v.1 v.2 := (body_measurable h).comp (measurable_prodMk_left (x := q))
  have hI : Measurable (thirdRed.indicator fun E => φ (faceOf .marks E)) := (hφ.comp (faceOf_measurable _)).indicator thirdRed_measurable
  have e0 : ∫⁻ w, φ w ∂((embedK κ h h0 q).map (faceOf .sphere)).withDensity (fun w => redMass w.1) =
      ∫⁻ E, redMass (faceOf .sphere E).1 * φ (faceOf .sphere E) ∂embedK κ h h0 q :=
    (lintegral_withDensity_eq_lintegral_mul _ hr hφ).trans (lintegral_map hR (faceOf_measurable _))
  rw [e0, lintegral_map hφ (faceOf_measurable _), ← lintegral_indicator thirdRed_measurable,
    embedK_lintegral κ h h0 q hI, embedK_lintegral κ h h0 q (f := fun E => redMass (faceOf .sphere E).1 * φ (faceOf .sphere E))
      (hR.comp (faceOf_measurable _))]
  have n1 : Measurable fun a : Draw => ∫⁻ m, redMass (faceOf .sphere (body Φ q a m)).1 * φ (faceOf .sphere (body Φ q a m)) ∂lastMarks a :=
    (hR.comp ((faceOf_measurable _).comp hb)).lintegral_kernel_prod_right'
  have n2 : Measurable fun a : Draw => ∫⁻ m, thirdRed.indicator (fun E => φ (faceOf .marks E)) (body Φ q a m) ∂lastMarks a :=
    (hI.comp hb).lintegral_kernel_prod_right'
  refine (drawK_lintegral κ _ n1).trans (Eq.trans ?_ (drawK_lintegral κ _ n2).symm)
  refine lintegral_congr_ae (hq.mono fun x hx => ?_)
  simp only [body_framed hs hk]
  exact even_fibre hx (heightOf q.2.1 x.1) (cellsOf_closed hs x.1) hφ

end kernel

end CriticalFK.P1699
#print axioms CriticalFK.P1699.embedK_marks
#print axioms CriticalFK.P1699.embedK_face
