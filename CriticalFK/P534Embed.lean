import CriticalFK.P534Unit
import CriticalFK.P1699
import CriticalFK.P1700Final
import CriticalFK.P1701

/-! P534: **the embedding kernel of `P1699` under a pair law of total area one**. The kernel reads a pair only through its length and its two rooted
disks, so its properties hold for every law which is equivalent to the free one on the rooted disks. The height is 0. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal Classical ProbabilityTheory
namespace CriticalFK.P534
open ST3 S08 S48 P495 I01 P1637 P1699

section draw
variable {ρ : Measure (CutRecord × ℝ)} [IsProbabilityMeasure ρ] {κ : Kernel (LoopDisk × LoopDisk) (CutRecord × ℝ)} [IsMarkovKernel κ]
  (hκ : twoDisks ⊗ₘ κ = ρ.map fun x => (diskPair x, x))
include hκ

/-- What holds for almost every record and frame holds for almost every draw over almost every pair of disks; the exceptional draws lie in
one measurable set. -/
theorem fibre_draw {p : Draw → Prop} (hp : ∀ᵐ a ∂ρ ⊗ₘ redMarks.comap (fun x : CutRecord × ℝ => x.1.1) (by fun_prop), p a) :
    ∃ N : Set Draw, MeasurableSet N ∧ (∀ a ∉ N, p a) ∧ ∀ᵐ y ∂twoDisks, ∀ᵐ v ∂allK κ y, v.1 ∉ N := by
  have fρ : IsFiniteMeasure ρ := ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hp)
  have h2 : ∀ᵐ a ∂ρ ⊗ₘ redMarks.comap (fun x : CutRecord × ℝ => x.1.1) (by fun_prop), a ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  refine ⟨N, hNm, fun a ha => by_contra fun hc => ha (hN hc), ?_⟩
  filter_upwards [fibre_ae hκ (Measure.ae_ae_of_ae_compProd h2)] with y hy
  have h3 : ∫⁻ a, N.indicator 1 a ∂drawK κ y = 0 := by
    rw [draw_null y (measurable_one.indicator hNm)]
    filter_upwards [hy] with x hx
    filter_upwards [hx] with p hp
    exact indicator_of_notMem hp _
  rw [lintegral_indicator_one hNm] at h3
  have e1 : (allK κ y).map Prod.fst = drawK κ y := by
    rw [← Kernel.fst_apply]; unfold allK; rw [Kernel.fst_compProd]
  rw [← e1] at h3
  exact ae_of_ae_map measurable_fst.aemeasurable (measure_eq_zero_iff_ae_notMem.1 h3)

end draw

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} {μ : Measure (Core Z)}

theorem UnitCore.roots (hμ : UnitCore Φ μ) (h : IsFan Φ) (h0 : Φ.start = none) {p : LoopDisk × LoopDisk → Prop} (hp : ∀ᵐ y ∂twoDisks, p y) :
    ∀ᵐ q ∂μ, p (rootsOf Φ q) := ae_of_ae_map (rootsOf_measurable h h0).aemeasurable (hμ.small.ae_le hp)

/-- One draw over a good pair gives a glued sphere. -/
theorem body_glued (h0 : Φ.start = none) {q : Core Z} (hq : 0 < q.2.1) (hs : ∀ s a, P660.GoodStep T (Φ.node (q.2.2 s) a))
    (hk : ∀ s a, Φ.path (q.2.2 s) a ∈ P660.RankSet) {a : Draw} (hw : RecordGood (recordOf a)) (hf : (recordOf a).1.2.2.2 = false)
    (hy : diskPair a.1 = rootsOf Φ q) (m : Marks) : Glued Φ q (body Φ q a m) := by
  have hl : 0 < (recordOf a).2.1.1.1 := hw.valid.1.1
  refine ⟨(recordOf a).2.2.1, glued_of_good (u := a.1.2) h0 hw hf hq (fun side => ?_) rfl rfl ?_ fun A i => ?_⟩
  · cases side
    · exact (congrArg Prod.fst hy).symm
    · exact (congrArg Prod.snd hy).symm
  · change (recordOf a).2.1.1.1 * Real.exp (Real.log q.2.1 - Real.log (recordOf a).2.1.1.1) = q.2.1
    rw [Real.exp_sub, Real.exp_log hq, Real.exp_log hl]
    field_simp
  · exact congrFun (congrFun (places_eq (q := q.2) hs hk (recordOf a).2.2.1) A) i

section kernel
variable {ρ : Measure (CutRecord × ℝ)} [IsProbabilityMeasure ρ] {κ : Kernel (LoopDisk × LoopDisk) (CutRecord × ℝ)} [IsMarkovKernel κ]
  (hκ : twoDisks ⊗ₘ κ = ρ.map fun x => (diskPair x, x)) {J : Measure CutRecord} [SigmaFinite J] (hg : ∀ᵐ r ∂J, PalmGood r.1)
  (h1 : ρ ≪ J.prod P494.unif)
include hκ hg h1

/-- **The glued sphere**, for a pair of area one. -/
theorem unit_glued [StandardBorelSpace Z] (hμ : UnitCore Φ μ) (h : IsFan Φ) (h0 : Φ.start = none)
    (hr : ∀ᵐ x ∂J ⊗ₘ freeMarks, RecordGood (P782.moveRecord x)) : ∀ᵐ s ∂(μ ⊗ₘ embedK κ h h0), Glued Φ s.1 s.2 := by
  have := P189.record_standard
  have : PolishSpace LoopCollection := collection_polish
  have : PolishSpace Loop := loop_polish
  have := P494.standard_loops
  have hp := hμ.prob
  have mR := rootsOf_measurable h h0
  let K₁ : Kernel (Core Z) (Draw × Marks) := (allK κ).comap (rootsOf Φ) mR
  let Λ : Measure (Core Z × Draw × Marks) := μ ⊗ₘ K₁
  let F : Core Z × Draw × Marks → Core Z × EmbeddedPart := fun w => (w.1, body Φ w.1 w.2.1 w.2.2)
  have mF : Measurable F := measurable_fst.prodMk (body_measurable h)
  have e : μ ⊗ₘ embedK κ h h0 = Λ.map F := by
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [Measure.lintegral_compProd hf, lintegral_map hf mF]
    refine Eq.trans ?_ (Measure.lintegral_compProd (hf.comp mF)).symm
    refine lintegral_congr fun q => ?_
    have hb : Measurable fun v : Draw × Marks => body Φ q v.1 v.2 := (body_measurable h).comp (measurable_prodMk_left (x := q))
    rw [embedK_apply]
    exact lintegral_map (f := fun E => f (q, E)) (hf.comp measurable_prodMk_left) hb
  obtain ⟨N, hN, hN1, hN2⟩ := fibre_draw hκ (draw_good hg h1 hr)
  have hd : ∀ᵐ w ∂Λ, w.2.1 ∉ N := by
    have hS : MeasurableSet {w : Core Z × Draw × Marks | w.2.1 ∉ N} := (measurable_snd.fst hN).compl
    exact (Measure.ae_compProd_iff hS).2 (hμ.roots h h0 hN2)
  have hY : ∀ᵐ w ∂Λ, diskPair w.2.1.1 = rootsOf Φ w.1 := by
    have hS : MeasurableSet {w : Core Z × Draw × Marks | diskPair w.2.1.1 = rootsOf Φ w.1} :=
      measurableSet_eq_fun (diskPair_measurable.comp measurable_snd.fst.fst) (mR.comp measurable_fst)
    exact (Measure.ae_compProd_iff hS).2 ((hμ.roots h h0 (fibre_disks hκ)).mono fun q hq => allK_ae hq)
  have hfan := (hμ.pos h).and ((hμ.fan h (P660.fan_good h)).and (hμ.fan h ((P908.paths_ae h).mono fun z hz a => (hz a).2)))
  have key : ∀ᵐ w ∂Λ, Glued Φ (F w).1 (F w).2 := by
    filter_upwards [hd, hY, P599.ae_fst_compProd μ K₁ hfan] with w hw hy ⟨hq, hs, hk⟩
    exact body_glued h0 hq hs hk (hN1 _ hw).1 (hN1 _ hw).2 hy w.2.2
  rw [e]
  have hne : Nonempty (Core Z × Draw × Marks) := nonempty_of_isProbabilityMeasure Λ
  exact MoT.S15O3.ae_map_law mF.aemeasurable key

/-- **The class of the marked sphere**, for a pair of area one. -/
theorem unit_class (h2 : J.prod P494.unif ≪ ρ) (hJ : (J ⊗ₘ freeMarks).map (fun x => P623.movedPalm x.1.1 x.2) = criticalDecoratedPalm)
    (hμ : UnitCore Φ μ) (h : IsFan Φ) (h0 : Φ.start = none) {N : Set S09.SphereMarked} (hN : MeasurableSet N) :
    ((μ ⊗ₘ embedK κ h h0).map fun s => s.2.1.1) N = 0 ↔ S09.sphereMarkedLaw.restrict {z | z.2.2 = false} N = 0 := by
  have hp := hμ.prob
  have hc := coreLaw_prob h
  have mr := rootsOf_measurable h h0
  have hN' : MeasurableSet (N ×ˢ (univ : Set ℝ)) := hN.prod .univ
  have k1 := frameSet_measurable hN'
  -- the frame set does not see the length
  have hfree : ∀ s x, (s, x) ∈ frameSet (N ×ˢ (univ : Set ℝ)) ↔ ((1 : ℝ), x) ∈ frameSet (N ×ˢ (univ : Set ℝ)) := fun s x => by
    simp only [← frameSet_iff, ← markSet_iff]
    refine eventually_congr (ae_of_all _ fun p => eventually_congr (ae_of_all _ fun m => ?_))
    simp only [mem_prod, mem_univ, and_true]
    exact Iff.rfl
  let S : Set (CutRecord × ℝ) := Prod.mk (1 : ℝ) ⁻¹' frameSet (N ×ˢ (univ : Set ℝ))
  have hS : MeasurableSet S := measurable_prodMk_left k1
  let A : Set (LoopDisk × LoopDisk) := {y | κ y Sᶜ = 0}
  have hA : MeasurableSet A := (Kernel.measurable_coe κ hS.compl) (measurableSet_singleton 0)
  have hAi : ∀ y, y ∈ A ↔ ∀ᵐ x ∂κ y, x ∈ S := fun y => Iff.rfl
  have step : ∀ (ν : Measure (Core Z)) [IsProbabilityMeasure ν], ((ν ⊗ₘ embedK κ h h0).map fun s => s.2.1) (N ×ˢ (univ : Set ℝ)) = 0 ↔
      ν.map (rootsOf Φ) Aᶜ = 0 := fun ν _ => by
    have mp : Measurable fun s : Core Z × EmbeddedPart => s.2.1 := measurable_snd.fst
    rw [Measure.map_apply mp hN', Measure.compProd_apply (mp hN'), Measure.map_apply mr hA.compl]
    refine (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left (mp hN'))).trans ?_
    refine Iff.trans ?_ (measure_eq_zero_iff_ae_notMem (s := rootsOf Φ ⁻¹' Aᶜ)).symm
    refine eventually_congr (ae_of_all _ fun q => (embedK_null h h0 hN' q).trans ?_)
    simp only [mem_preimage, mem_compl_iff, not_not, hAi]
    exact eventually_congr (ae_of_all _ fun x => hfree _ x)
  have e1 : ((μ ⊗ₘ embedK κ h h0).map fun s => s.2.1.1) N = ((μ ⊗ₘ embedK κ h h0).map fun s => s.2.1) (N ×ˢ (univ : Set ℝ)) := by
    rw [Measure.map_apply (measurable_snd.fst.fst) hN, Measure.map_apply (measurable_snd.fst) hN']
    congr 1; ext s; simp
  have e2 : (coreLaw Φ).map (rootsOf Φ) Aᶜ = 0 ↔ μ.map (rootsOf Φ) Aᶜ = 0 := by
    rw [roots_law h h0]; exact ⟨fun a => hμ.small a, fun a => hμ.large a⟩
  rw [e1, step μ, ← e2, ← step (coreLaw Φ), embedK_class hκ hg h1 h2 hJ h h0 hN', pairContinuumClass, Measure.prod_prod, measure_univ, mul_one]

end kernel

theorem root_total (h0 : Φ.start = none) (z : Z) :
    (Φ.rooted z []).totalArea = (T.disk (Φ.node z [])).totalArea := by
  rw [P660.rooted_eq h0]
  rfl

/-- The height of a glued sphere of total area one. -/
theorem unit_height (h0 : Φ.start = none) {q : Core Z}
    (ha : q.2.1 ^ 2 * ((rootsOf Φ q).1.totalArea + (rootsOf Φ q).2.totalArea) = 1) {E : EmbeddedPart} (hE : Glued Φ q E) : E.1.2 = 0 := by
  obtain ⟨e, -, -, hf⟩ := hE
  have h1 := hf.total
  rw [Fintype.sum_bool] at h1
  unfold rootsOf at ha
  rw [root_total h0, root_total h0] at ha
  have h2 : Real.exp (2 * E.1.2) = 1 := by
    rw [← h1, ← ha]
    unfold rootDisk
    ring
  have := Real.exp_eq_one_iff _ |>.1 h2
  linarith

end CriticalFK.P534
#print axioms CriticalFK.P534.unit_glued
#print axioms CriticalFK.P534.unit_class
#print axioms CriticalFK.P534.unit_height
