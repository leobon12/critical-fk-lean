import CriticalFK.P1979Defs
import CriticalFK.P1908

/-! P1979: **the pair of area one is the mixed pair with a density and another length** (`unitFans_core`), and the kernel of P1699 follows it: the draw reads the two
root disks only, the length moves the height (`unit_law`). So nothing of the kernel has to be chosen again. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1979
open I01 S08 S48 P1637 P1699

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z}

/-- The density on the pairs of fans. -/
def coreWeight (Φ : FanSpace T Z) (q : Core Z) : ℝ≥0∞ := H23.unitWeight (rootsOf Φ q)

theorem coreWeight_meas (h : IsFan Φ) (h0 : Φ.start = none) : Measurable (coreWeight Φ) := P1908.unitWeight_measurable.comp (rootsOf_measurable h h0)
theorem unitCore_meas (h : IsFan Φ) (h0 : Φ.start = none) : Measurable (unitCore Φ) :=
  measurable_fst.prodMk ((P494.measurable_scaleOf.comp (rootsOf_measurable h h0)).prodMk measurable_snd.snd)

/-- Before the normalization. -/
theorem raw_core (h : IsFan Φ) (h0 : Φ.start = none) :
    ((coreLaw Φ).withDensity (coreWeight Φ)).map (unitCore Φ) = fairBit.prod ((P1908.fans Φ).map (P1908.withLength Φ)) := by
  have p1 : IsProbabilityMeasure Φ.law := h.2.2.2.1
  have p2 := P1361.mixedLength_prob
  have p3 := fairBit_prob
  have mW := P1908.withLength_measurable h h0
  have mw : Measurable fun z : Z × Z => H23.unitWeight (H23.rootsAt Φ z) := P1908.unitWeight_measurable.comp (P1908.rootsAt_measurable h h0)
  have fF : IsFiniteMeasure (P1908.fans Φ) := ⟨lt_top_iff_ne_top.2 (P1908.fans_mass h h0 ▸ P1908.raw_finite)⟩
  have mC := unitCore_meas h h0
  have m1 := coreWeight_meas h h0
  have mP : Measurable fun v : Z × Z => P534.putSide false v.1 v.2 := P534.putSide_measurable false
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf mC, lintegral_prod _ hf.aemeasurable]
  refine (lintegral_withDensity_eq_lintegral_mul (coreLaw Φ) m1 (hf.comp mC)).trans ?_
  unfold coreLaw pairFanLaw
  rw [lintegral_prod _ (m1.mul (hf.comp mC)).aemeasurable]
  refine lintegral_congr fun b => ?_
  have k1 : Measurable fun x : ℝ × (Bool → Z) => (coreWeight Φ * (f ∘ unitCore Φ)) (b,x) := (m1.mul (hf.comp mC)).comp measurable_prodMk_left
  have k2 : Measurable fun x : ℝ × (Bool → Z) => f (b,x) := hf.comp measurable_prodMk_left
  rw [lintegral_prod _ k1.aemeasurable, lintegral_map k2 mW]
  have e : ∀ s : ℝ, ∫⁻ z, (coreWeight Φ * (f ∘ unitCore Φ)) (b,s,z) ∂(Measure.pi fun _ : Bool => Φ.law) =
      ∫⁻ z, f (b,P1908.withLength Φ z) ∂P1908.fans Φ := fun s => by
    have k3 : Measurable fun z : Bool → Z => (coreWeight Φ * (f ∘ unitCore Φ)) (b,s,z) := k1.comp measurable_prodMk_left
    rw [← P534.putSide_law Φ.law false, lintegral_map k3 mP]
    unfold P1908.fans
    exact (lintegral_withDensity_eq_lintegral_mul (Φ.law.prod Φ.law) mw (k2.comp mW)).symm
  simp only [e]
  rw [lintegral_const, measure_univ, mul_one]

/-- **The pair of area one, read from the mixed pair.** -/
theorem unitFans_core (h : IsFan Φ) (h0 : Φ.start = none) :
    H23.unitFans Φ = (S09.normalizedFinite ((coreLaw Φ).withDensity (coreWeight Φ))).map (unitCore Φ) := by
  have p3 := fairBit_prob
  have mW := P1908.withLength_measurable h h0
  have fF : IsFiniteMeasure (P1908.fans Φ) := ⟨lt_top_iff_ne_top.2 (P1908.fans_mass h h0 ▸ P1908.raw_finite)⟩
  rw [P1908.normalized_map _ (unitCore_meas h h0), raw_core h h0]
  change fairBit.prod ((S09.normalizedFinite (P1908.fans Φ)).map (P1908.withLength Φ)) = _
  unfold S09.normalizedFinite
  have e : (fairBit.prod ((P1908.fans Φ).map (P1908.withLength Φ))) univ = P1908.fans Φ univ := by
    rw [← univ_prod_univ, Measure.prod_prod, measure_univ, one_mul, Measure.map_apply mW .univ, preimage_univ]
  rw [e, Measure.map_smul _ mW.aemeasurable, Measure.prod_smul_right]

/-- The body of the draw for the new length. -/
theorem body_unit (q : Core Z) (a : Draw) (m : P1699.Marks) :
    body Φ (unitCore Φ q) a m = lift (Real.log (P494.scaleOf (rootsOf Φ q)) - Real.log q.2.1) (body Φ q a m) := by
  have e : heightOf (P494.scaleOf (rootsOf Φ q)) a.1.1 = heightOf q.2.1 a.1.1 + (Real.log (P494.scaleOf (rootsOf Φ q)) - Real.log q.2.1) := by
    unfold heightOf; ring
  show ((((((recordOf a).1.1, (recordOf a).1.2.1), m), ((recordOf a).1.2.2.1, false)), heightOf (P494.scaleOf (rootsOf Φ q)) a.1.1), _) = _
  rw [e]; rfl

/-- Pair and sphere with the new length. -/
def unitPair (Φ : FanSpace T Z) (s : Core Z × EmbeddedPart) : Core Z × EmbeddedPart :=
  (unitCore Φ s.1,lift (Real.log (P494.scaleOf (rootsOf Φ s.1)) - Real.log s.1.2.1) s.2)

theorem unitPair_meas (h : IsFan Φ) (h0 : Φ.start = none) : Measurable (unitPair Φ) := by
  have m0 : Measurable fun s : Core Z × EmbeddedPart => Real.log (P494.scaleOf (rootsOf Φ s.1)) - Real.log s.1.2.1 :=
    (Real.measurable_log.comp (P494.measurable_scaleOf.comp ((rootsOf_measurable h h0).comp measurable_fst))).sub (Real.measurable_log.comp measurable_fst.snd.fst)
  refine ((unitCore_meas h h0).comp measurable_fst).prodMk ?_
  exact ((measurable_snd.fst.fst).prodMk (measurable_snd.fst.snd.add m0)).prodMk measurable_snd.snd

theorem lift_meas (c : ℝ) : Measurable (lift c) :=
  (measurable_fst.fst.prodMk (measurable_fst.snd.add_const c)).prodMk measurable_snd

section general
variable {X A : Type} [MeasurableSpace X] [MeasurableSpace A] {m : Measure X} [IsProbabilityMeasure m] {K : Kernel X A} [IsMarkovKernel K] {w : X → ℝ≥0∞}

/-- A density which reads the first variable does not change the kernel. -/
theorem density_mass (hw : Measurable w) : ((m ⊗ₘ K).withDensity fun s => w s.1) univ = (m.withDensity w) univ := by
  have m2 : Measurable fun s : X × A => w s.1 := hw.comp measurable_fst
  rw [withDensity_apply _ .univ, withDensity_apply _ .univ, Measure.restrict_univ, Measure.restrict_univ, Measure.lintegral_compProd m2]
  refine lintegral_congr fun q => ?_
  show ∫⁻ _, w q ∂K q = _
  rw [lintegral_const, measure_univ, mul_one]

/-- A map P over the map C which carries the kernel into itself. -/
theorem density_push (hw : Measurable w) [IsFiniteMeasure (m.withDensity w)] {C : X → X} (hC : Measurable C) {P : X × A → X × A} (hP : Measurable P)
    (e : ∀ q, ∀ f : X × A → ℝ≥0∞, Measurable f → ∫⁻ a, f (P (q,a)) ∂K q = ∫⁻ a, f (C q,a) ∂K (C q)) :
    ((m ⊗ₘ K).withDensity fun s => w s.1).map P = ((m.withDensity w).map C) ⊗ₘ K := by
  have m2 : Measurable fun s : X × A => w s.1 := hw.comp measurable_fst
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have g1 : Measurable fun q : X => ∫⁻ E, f (q,E) ∂K q := hf.lintegral_kernel_prod_right'
  rw [lintegral_map hf hP, Measure.lintegral_compProd hf, lintegral_map g1 hC]
  refine (lintegral_withDensity_eq_lintegral_mul (m ⊗ₘ K) m2 (hf.comp hP)).trans
    (Eq.trans ?_ (lintegral_withDensity_eq_lintegral_mul m hw (g1.comp hC)).symm)
  rw [Measure.lintegral_compProd (m2.mul (hf.comp hP))]
  refine lintegral_congr fun q => ?_
  show ∫⁻ E, w q * f (P (q,E)) ∂K q = w q * ∫⁻ E, f (C q,E) ∂K (C q)
  have k1 : Measurable fun E : A => f (P (q,E)) := (hf.comp hP).comp measurable_prodMk_left
  rw [lintegral_const_mul _ k1, e q f hf]
end general

section
variable {κ : Kernel (LoopDisk × LoopDisk) (CutRecord × ℝ)} [IsMarkovKernel κ] (h : IsFan Φ) (h0 : Φ.start = none)

/-- **The kernel of P1699 follows the length**: the draw does not see it. -/
theorem embed_unit (q : Core Z) : embedK κ h h0 (unitCore Φ q) = (embedK κ h h0 q).map (lift (Real.log (P494.scaleOf (rootsOf Φ q)) - Real.log q.2.1)) := by
  have b1 : Measurable fun v : Draw × P1699.Marks => body Φ q v.1 v.2 := (body_measurable h).comp (measurable_prodMk_left (x := q))
  have er : rootsOf Φ (unitCore Φ q) = rootsOf Φ q := rfl
  rw [embedK_apply, embedK_apply, er, Measure.map_map (lift_meas _) b1]
  exact congrArg (fun F => Measure.map F _) (funext fun v => body_unit q v.1 v.2)

theorem embed_int (q : Core Z) (f : Core Z × EmbeddedPart → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ E, f (unitPair Φ (q,E)) ∂embedK κ h h0 q = ∫⁻ E, f (unitCore Φ q,E) ∂embedK κ h h0 (unitCore Φ q) := by
  have k : Measurable fun E : EmbeddedPart => f (unitCore Φ q,E) := hf.comp measurable_prodMk_left
  rw [embed_unit]
  exact (lintegral_map k (lift_meas (Real.log (P494.scaleOf (rootsOf Φ q)) - Real.log q.2.1))).symm

/-- **The law of the pair of area one with its sphere.** -/
theorem unit_law :
    (S09.normalizedFinite ((coreLaw Φ ⊗ₘ embedK κ h h0).withDensity fun s => coreWeight Φ s.1)).map (unitPair Φ) = H23.unitFans Φ ⊗ₘ embedK κ h h0 := by
  have hp := coreLaw_prob h
  have mP := unitPair_meas (Φ := Φ) h h0
  have mC := unitCore_meas (Φ := Φ) h h0
  have m1 := coreWeight_meas (Φ := Φ) h h0
  have f1 : IsFiniteMeasure ((coreLaw Φ).withDensity (coreWeight Φ)) := ⟨by
    rw [withDensity_apply _ .univ, Measure.restrict_univ]
    refine lt_of_le_of_lt (lintegral_mono fun q => P1908.unitWeight_le _) ?_
    rw [lintegral_one, measure_univ]; exact ENNReal.one_lt_top⟩
  rw [unitFans_core h h0]
  unfold S09.normalizedFinite
  rw [density_mass m1, Measure.map_smul _ mP.aemeasurable, density_push m1 mC mP (embed_int h h0), Measure.map_smul _ mC.aemeasurable, Measure.compProd_smul_left]
end

end CriticalFK.P1979
