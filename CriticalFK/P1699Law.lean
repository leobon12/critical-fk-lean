import CriticalFK.P1699Joint
import CriticalFK.P1699Class

/-! P1699: the law of marked sphere and height under the kernel has the null sets of `pairContinuumClass`. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical ProbabilityTheory
namespace CriticalFK.P1699
open ST3 S08 S48 P495 I01 P1637

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z}

/-- Sphere, marks, central loop, height: what the kernel reads off the length s, the draw a and the marks m. -/
def seen (s : ℝ) (a : Draw) (m : Marks) : S09.SphereMarked × ℝ :=
  ((((((recordOf a).1.1, (recordOf a).1.2.1), m), ((recordOf a).1.2.2.1, false))), heightOf s a.1.1)

theorem seen_measurable : Measurable fun v : (ℝ × Draw) × Marks => seen v.1.1 v.1.2 v.2 := by
  have m1 : Measurable fun v : (ℝ × Draw) × Marks => recordOf v.1.2 := recordOf_measurable.comp measurable_fst.snd
  have l1 : Measurable fun v : (ℝ × Draw) × Marks => v.1.1 := by fun_prop
  have l2 : Measurable fun v : (ℝ × Draw) × Marks => v.1.2.1.1.2.1.1.1 := by fun_prop
  have m2 : Measurable fun v : (ℝ × Draw) × Marks => heightOf v.1.1 v.1.2.1.1 := (Real.measurable_log.comp l1).sub (Real.measurable_log.comp l2)
  exact (((m1.fst.fst.prodMk m1.fst.snd.fst).prodMk measurable_snd).prodMk (m1.fst.snd.snd.fst.prodMk measurable_const)).prodMk m2

/-- Almost no marks lead to N. -/
def markSet (N : Set (S09.SphereMarked × ℝ)) : Set (ℝ × Draw) := {v | P782.palmMarks (recordOf v.2).1 {m | seen v.1 v.2 m ∈ N} = 0}

/-- Almost no frame and marks lead to N. -/
def frameSet (N : Set (S09.SphereMarked × ℝ)) : Set (ℝ × CutRecord × ℝ) :=
  {v | redMarks v.2.1.1 {p | (v.1, (v.2, p)) ∈ (markSet N)ᶜ} = 0}

theorem markSet_measurable {N : Set (S09.SphereMarked × ℝ)} (hN : MeasurableSet N) : MeasurableSet (markSet N) :=
  (Kernel.measurable_kernel_prodMk_left (κ := lastMarks.comap (Prod.snd : ℝ × Draw → Draw) measurable_snd) (seen_measurable hN)) (measurableSet_singleton 0)

theorem markSet_iff {N : Set (S09.SphereMarked × ℝ)} (s : ℝ) (a : Draw) :
    (∀ᵐ m ∂P782.palmMarks (recordOf a).1, seen s a m ∉ N) ↔ (s, a) ∈ markSet N :=
  (measure_eq_zero_iff_ae_notMem (s := {m | seen s a m ∈ N})).symm

theorem frameSet_measurable {N : Set (S09.SphereMarked × ℝ)} (hN : MeasurableSet N) : MeasurableSet (frameSet N) := by
  have k : MeasurableSet {w : (ℝ × CutRecord × ℝ) × Marks | (w.1.1, (w.1.2, w.2)) ∈ (markSet N)ᶜ} :=
    (by fun_prop : Measurable fun w : (ℝ × CutRecord × ℝ) × Marks => (w.1.1, (w.1.2, w.2))) (markSet_measurable hN).compl
  exact (Kernel.measurable_kernel_prodMk_left (κ := redMarks.comap (fun v : ℝ × CutRecord × ℝ => v.2.1.1) (by fun_prop)) k) (measurableSet_singleton 0)

theorem frameSet_iff {N : Set (S09.SphereMarked × ℝ)} (s : ℝ) (x : CutRecord × ℝ) :
    (∀ᵐ p ∂redMarks x.1.1, (s, (x, p)) ∈ markSet N) ↔ (s, x) ∈ frameSet N := Iff.rfl

theorem draw_null {κ : Kernel (LoopDisk × LoopDisk) (CutRecord × ℝ)} [IsMarkovKernel κ] (y : LoopDisk × LoopDisk) {G : Draw → ℝ≥0∞}
    (hG : Measurable G) : ∫⁻ a, G a ∂drawK κ y = 0 ↔ ∀ᵐ x ∂κ y, ∀ᵐ p ∂redMarks x.1.1, G (x, p) = 0 := by
  have g : Measurable fun x : CutRecord × ℝ => ∫⁻ p, G (x, p) ∂redMarks x.1.1 :=
    hG.lintegral_kernel_prod_right' (κ := redMarks.comap (fun x : CutRecord × ℝ => x.1.1) (by fun_prop))
  rw [drawK_lintegral κ y hG, lintegral_eq_zero_iff g]
  exact eventually_congr (ae_of_all _ fun x => lintegral_eq_zero_iff (hG.comp measurable_prodMk_left))

/-- The mass of the marks which lead to N. -/
def markMass (N : Set (S09.SphereMarked × ℝ)) (s : ℝ) (a : Draw) : ℝ≥0∞ := lastMarks a {m | seen s a m ∈ N}

theorem seen_slice (s : ℝ) : Measurable fun v : Draw × Marks => seen s v.1 v.2 :=
  Measurable.comp (g := fun v : (ℝ × Draw) × Marks => seen v.1.1 v.1.2 v.2) (f := fun v : Draw × Marks => ((s, v.1), v.2))
    seen_measurable (by fun_prop)

theorem markMass_measurable {N : Set (S09.SphereMarked × ℝ)} (hN : MeasurableSet N) (s : ℝ) : Measurable (markMass N s) :=
  Kernel.measurable_kernel_prodMk_left (κ := lastMarks) (seen_slice s hN)

theorem embedK_mass {κ : Kernel (LoopDisk × LoopDisk) (CutRecord × ℝ)} [IsMarkovKernel κ] (h : IsFan Φ) (h0 : Φ.start = none)
    {N : Set (S09.SphereMarked × ℝ)} (hN : MeasurableSet N) (q : Core Z) :
    embedK κ h h0 q ((fun E : EmbeddedPart => E.1) ⁻¹' N) = ∫⁻ a, markMass N q.2.1 a ∂drawK κ (rootsOf Φ q) := by
  have mN : MeasurableSet ((fun E : EmbeddedPart => E.1) ⁻¹' N) := measurable_fst hN
  have hb : Measurable fun v : Draw × Marks => body Φ q v.1 v.2 := (body_measurable h).comp (measurable_prodMk_left (x := q))
  rw [embedK_apply, Measure.map_apply hb mN]
  exact Kernel.compProd_apply (hb mN) _ _ _

/-- The null sets of the kernel. -/
theorem embedK_null {κ : Kernel (LoopDisk × LoopDisk) (CutRecord × ℝ)} [IsMarkovKernel κ] (h : IsFan Φ) (h0 : Φ.start = none)
    {N : Set (S09.SphereMarked × ℝ)} (hN : MeasurableSet N) (q : Core Z) :
    embedK κ h h0 q ((fun E : EmbeddedPart => E.1) ⁻¹' N) = 0 ↔ ∀ᵐ x ∂κ (rootsOf Φ q), (q.2.1, x) ∈ frameSet N := by
  rw [embedK_mass h h0 hN q, draw_null _ (markMass_measurable hN _)]
  exact Iff.rfl

section
variable {ρ : Measure (CutRecord × ℝ)} [IsProbabilityMeasure ρ] {κ : Kernel (LoopDisk × LoopDisk) (CutRecord × ℝ)} [IsMarkovKernel κ]
  (hκ : twoDisks ⊗ₘ κ = ρ.map fun x => (diskPair x, x)) {J : Measure CutRecord} [SigmaFinite J] (hg : ∀ᵐ r ∂J, PalmGood r.1)
  (h1 : ρ ≪ J.prod P494.unif)
include hκ hg h1

/-- **The class of the law.** -/
theorem embedK_class (h2 : J.prod P494.unif ≪ ρ) (hJ : (J ⊗ₘ freeMarks).map (fun x => P623.movedPalm x.1.1 x.2) = criticalDecoratedPalm)
    (h : IsFan Φ) (h0 : Φ.start = none) {N : Set (S09.SphereMarked × ℝ)} (hN : MeasurableSet N) :
    ((coreLaw Φ ⊗ₘ embedK κ h h0).map fun s => s.2.1) N = 0 ↔ pairContinuumClass N = 0 := by
  have hp := coreLaw_prob h
  have h3 := P1361.mixedLength_prob
  have fρ : IsFiniteMeasure ρ := ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  have sρ : SigmaFinite ρ := IsFiniteMeasure.toSigmaFinite ρ
  have s2 : SFinite ρ := inferInstance
  have e2 : ((coreLaw Φ ⊗ₘ embedK κ h h0).map fun s => s.2.1) N = 0 ↔ ∀ᵐ q ∂coreLaw Φ, ∀ᵐ x ∂κ (rootsOf Φ q), (q.2.1, x) ∈ frameSet N := by
    have mp : Measurable fun s : Core Z × EmbeddedPart => s.2.1 := measurable_snd.fst
    rw [Measure.map_apply mp hN, Measure.compProd_apply (mp hN)]
    refine (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left (mp hN))).trans ?_
    exact eventually_congr (ae_of_all _ fun q => embedK_null h h0 hN q)
  rw [e2, length_record hκ h h0 (frameSet_measurable hN), moved_null hg hJ h1 h2 hN,
    Measure.ae_ae_comm (p := fun (s : ℝ) (x : CutRecord × ℝ) => (s, x) ∈ frameSet N) (frameSet_measurable hN)]
  refine eventually_congr (ae_of_all _ fun x => ?_)
  simp only [← frameSet_iff]
  have k : MeasurableSet {v : ℝ × Marks | (v.1, (x, v.2)) ∈ markSet N} := (by fun_prop : Measurable fun v : ℝ × Marks => (v.1, (x, v.2))) (markSet_measurable hN)
  rw [Measure.ae_ae_comm (p := fun (s : ℝ) (p : Marks) => (s, (x, p)) ∈ markSet N) k]
  simp only [← markSet_iff]
  rfl
end

end CriticalFK.P1699
#print axioms CriticalFK.P1699.embedK_class
