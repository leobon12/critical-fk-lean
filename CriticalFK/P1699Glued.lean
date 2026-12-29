import CriticalFK.P1699Joint

/-! P1699: the sphere drawn by the kernel is glued from the pair of fans; its frame is even. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical ProbabilityTheory
namespace CriticalFK.P1699
open ST3 S08 S48 P495 I01 P1637

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z}

/-- The laws of the draws: seen from its frame a drawn record is good, with the blue flag. -/
theorem draw_good {ρ : Measure (CutRecord × ℝ)} [IsProbabilityMeasure ρ] {J : Measure CutRecord} [SigmaFinite J] (hg : ∀ᵐ r ∂J, PalmGood r.1)
    (h1 : ρ ≪ J.prod P494.unif) (hr : ∀ᵐ x ∂J ⊗ₘ freeMarks, RecordGood (P782.moveRecord x)) :
    ∀ᵐ a ∂ρ ⊗ₘ redMarks.comap (fun x : CutRecord × ℝ => x.1.1) (by fun_prop), RecordGood (recordOf a) ∧ (recordOf a).1.2.2.2 = false := by
  have fρ : IsFiniteMeasure ρ := ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  have sρ : SigmaFinite ρ := IsFiniteMeasure.toSigmaFinite ρ
  have s2 : SFinite ρ := inferInstance
  have pu : IsProbabilityMeasure P494.unif := inferInstance
  let F' : Kernel (CutRecord × ℝ) Marks := freeMarks.comap Prod.fst measurable_fst
  have a1 : ((J.prod P494.unif) ⊗ₘ F').map (fun v => (v.1.1, v.2)) = J ⊗ₘ freeMarks := by
    have := P599.map_compProd_pull (J.prod P494.unif) F' freeMarks (φ := Prod.fst) measurable_fst.aemeasurable (ae_of_all _ fun _ => rfl)
    rw [this, Measure.map_fst_prod, measure_univ, one_smul]
  have a2 : ∀ᵐ v ∂(J.prod P494.unif) ⊗ₘ F', RecordGood (recordOf v) := by
    rw [← a1] at hr
    exact ae_of_ae_map (by fun_prop : Measurable fun v : (CutRecord × ℝ) × Marks => (v.1.1, v.2)).aemeasurable hr
  have a3 : ρ ⊗ₘ redMarks.comap (fun x : CutRecord × ℝ => x.1.1) (by fun_prop) ≪ (J.prod P494.unif) ⊗ₘ F' :=
    h1.compProd (ae_of_all _ fun x => red_ac x.1.1)
  have a4 : ∀ᵐ v ∂ρ ⊗ₘ redMarks.comap (fun x : CutRecord × ℝ => x.1.1) (by fun_prop), RecordGood (recordOf v) := a3.ae_le a2
  refine a4.and ?_
  have hF : MeasurableSet {a : Draw | (recordOf a).1.2.2.2 = false} :=
    recordOf_measurable.fst.snd.snd.snd (measurableSet_singleton false)
  refine (Measure.ae_compProd_iff hF).2 ?_
  filter_upwards [h1.ae_le (Measure.quasiMeasurePreserving_fst.ae hg)] with x hx
  have hx0 : redProb x.1.1 ≠ 0 := by rw [redProb_eq]; exact (hx.sides _).ne'
  refine (red_ae hx0 (S := {p | (recordOf (x, p)).1.2.2.2 = false}) (measurable_prodMk_left hF)).2 ?_
  exact hx.distinct.mono fun p hp hq => (moved_red hx hp hq).2

/-- The law of pair and sphere is the image of the law of the draws. -/
theorem embedK_push {κ : Kernel (LoopDisk × LoopDisk) (CutRecord × ℝ)} [IsMarkovKernel κ] (h : IsFan Φ) (h0 : Φ.start = none) :
    coreLaw Φ ⊗ₘ embedK κ h h0 = (coreLaw Φ ⊗ₘ (allK κ).comap (rootsOf Φ) (rootsOf_measurable h h0)).map
      fun w => (w.1, body Φ w.1 w.2.1 w.2.2) := by
  have hp := coreLaw_prob h
  let F : Core Z × Draw × Marks → Core Z × EmbeddedPart := fun w => (w.1, body Φ w.1 w.2.1 w.2.2)
  have mF : Measurable F := measurable_fst.prodMk (body_measurable h)
  refine Measure.ext fun A hA => ?_
  rw [Measure.map_apply mF hA, Measure.compProd_apply hA]
  refine Eq.trans ?_ (Measure.compProd_apply (mF hA)).symm
  refine lintegral_congr fun q => ?_
  have hb : Measurable fun v : Draw × Marks => body Φ q v.1 v.2 := (body_measurable h).comp (measurable_prodMk_left (x := q))
  rw [embedK_apply, Measure.map_apply hb (measurable_prodMk_left hA)]
  rfl

section
variable {ρ : Measure (CutRecord × ℝ)} [IsProbabilityMeasure ρ] {κ : Kernel (LoopDisk × LoopDisk) (CutRecord × ℝ)} [IsMarkovKernel κ]
  (hκ : twoDisks ⊗ₘ κ = ρ.map fun x => (diskPair x, x)) {J : Measure CutRecord} [SigmaFinite J] (hg : ∀ᵐ r ∂J, PalmGood r.1)
  (h1 : ρ ≪ J.prod P494.unif)
include hκ hg h1

/-- **The glued sphere.** -/
theorem embedK_glued [StandardBorelSpace Z] (h : IsFan Φ) (h0 : Φ.start = none) (hr : ∀ᵐ x ∂J ⊗ₘ freeMarks, RecordGood (P782.moveRecord x)) :
    ∀ᵐ s ∂(coreLaw Φ ⊗ₘ embedK κ h h0), Glued Φ s.1 s.2 := by
  have hp := coreLaw_prob h
  have mR := rootsOf_measurable h h0
  have := P189.record_standard
  have : PolishSpace LoopCollection := collection_polish
  have : PolishSpace Loop := loop_polish
  let K₁ : Kernel (Core Z) (Draw × Marks) := (allK κ).comap (rootsOf Φ) mR
  let Λ : Measure (Core Z × Draw × Marks) := coreLaw Φ ⊗ₘ K₁
  let F : Core Z × Draw × Marks → Core Z × EmbeddedPart := fun w => (w.1, body Φ w.1 w.2.1 w.2.2)
  have mF : Measurable F := measurable_fst.prodMk (body_measurable h)
  have e : coreLaw Φ ⊗ₘ embedK κ h h0 = Λ.map F := embedK_push h h0
  have hdraw := draw_good hg h1 hr
  have hd : ∀ᵐ w ∂Λ, RecordGood (recordOf w.2.1) ∧ (recordOf w.2.1).1.2.2.2 = false := by
    rw [← draw_law hκ h h0] at hdraw
    exact ae_of_ae_map (by fun_prop : Measurable fun w : Core Z × Draw × Marks => w.2.1).aemeasurable hdraw
  -- the disks agree
  have hY : ∀ᵐ w ∂Λ, diskPair w.2.1.1 = rootsOf Φ w.1 := by
    have := P494.standard_loops
    have hS : MeasurableSet {w : Core Z × Draw × Marks | diskPair w.2.1.1 = rootsOf Φ w.1} :=
      measurableSet_eq_fun (diskPair_measurable.comp measurable_snd.fst.fst) (mR.comp measurable_fst)
    refine (Measure.ae_compProd_iff hS).2 ?_
    have hf := fibre_disks hκ
    rw [← roots_law h h0] at hf
    exact (ae_of_ae_map mR.aemeasurable hf).mono fun q hq => allK_ae hq
  have hfan := (length_positive h h0).and ((fans_both h (P660.fan_good h)).and (fans_both h ((P908.paths_ae h).mono fun z hz a => (hz a).2)))
  have key : ∀ᵐ w ∂Λ, Glued Φ (F w).1 (F w).2 := by
    filter_upwards [hd, hY, P599.ae_fst_compProd (coreLaw Φ) K₁ hfan] with w ⟨hw, hf⟩ hy ⟨hq, hs, hk⟩
    have hl : 0 < (recordOf w.2.1).2.1.1.1 := hw.valid.1.1
    refine ⟨(recordOf w.2.1).2.2.1, glued_of_good (u := w.2.1.1.2) h0 hw hf hq (fun side => ?_) rfl rfl ?_ fun A i => ?_⟩
    · cases side
      · exact (congrArg Prod.fst hy).symm
      · exact (congrArg Prod.snd hy).symm
    · change (recordOf w.2.1).2.1.1.1 * Real.exp (Real.log w.1.2.1 - Real.log (recordOf w.2.1).2.1.1.1) = w.1.2.1
      rw [Real.exp_sub, Real.exp_log hq, Real.exp_log hl]
      field_simp
    · exact congrFun (congrFun (places_eq (q := w.1.2) hs hk (recordOf w.2.1).2.2.1) A) i
  rw [e]
  have hne : Nonempty (Core Z × Draw × Marks) := (Λ.nonempty_of_neZero)
  exact MoT.S15O3.ae_map_law mF.aemeasurable key

omit [SigmaFinite J] in
/-- The frame is even for almost every pair. -/
theorem embedK_even (h : IsFan Φ) (h0 : Φ.start = none) : ∀ᵐ q ∂coreLaw Φ, EvenFace (embedK κ h h0 q) := by
  have pu : IsProbabilityMeasure P494.unif := inferInstance
  have hx : ∀ᵐ x ∂ρ, PalmGood x.1.1 := h1.ae_le (Measure.quasiMeasurePreserving_fst.ae hg)
  have hf := fibre_ae hκ hx
  rw [← roots_law h h0] at hf
  filter_upwards [ae_of_ae_map (rootsOf_measurable h h0).aemeasurable hf, fans_both h (P660.fan_good h),
    fans_both h ((P908.paths_ae h).mono fun z hz a => (hz a).2)] with q hq hs hk
  exact embedK_face κ h h0 hs hk hq

end

end CriticalFK.P1699
#print axioms CriticalFK.P1699.embedK_glued
#print axioms CriticalFK.P1699.embedK_even
