import CriticalFK.P493Kernels

/-! Exact laws for the reservoir obtained from an open step. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P493
open S48

variable {Ω : Type} [MeasurableSpace Ω]

def tapedOutside (O : OpenStep Ω) (T : TreeSpace Ω) (n : ℕ)
    (N : O.Out → ℕ) (s a : O.Out → ℝ) (R : O.Out → Ω → Set ℂ) : Outside Ω where
  Out := O.Out × Tape
  space := inferInstance
  law := O.law.prod tapeLaw
  p z := O.per n z.1
  N z := N z.1
  s z := s z.1
  a z := a z.1
  R z ω := R z.1 ω
  fill z C := (O.fill n z.1 (C, z.2)).1
  limit z ω := T.disk (O.tree z.1 ω)

theorem tapedOutside_measurable {O : OpenStep Ω} {T : TreeSpace Ω}
    {d : ℕ} {pick : S07.CornerPath → Option ℕ} {k : ℕ → ℕ}
    (hO : O.Valid T d pick k) (hT : IsDiskTree T) (n : ℕ)
    {N : O.Out → ℕ} {s a : O.Out → ℝ} (R : O.Out → Ω → Set ℂ)
    (hN : Measurable N) (hs : Measurable s) (ha : Measurable a) :
    let A := tapedOutside O T n N s a R
    StandardBorelSpace A.Out ∧ IsProbabilityMeasure A.law ∧
    Measurable A.p ∧ Measurable A.N ∧ Measurable A.s ∧ Measurable A.a ∧
    Measurable (Function.uncurry A.fill) ∧ Measurable (Function.uncurry A.limit) := by
  haveI := hO.1
  haveI := hO.2.1
  refine ⟨?_, ?_, (hO.2.2.1 n).comp measurable_fst,
    hN.comp measurable_fst, hs.comp measurable_fst, ha.comp measurable_fst, ?_, ?_⟩
  · change StandardBorelSpace (O.Out × Tape)
    unfold Tape
    infer_instance
  · change IsProbabilityMeasure (O.law.prod tapeLaw)
    infer_instance
  · exact (hO.2.2.2.1 n).fst.comp
      (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd))
  · exact hT.2.1.comp (hO.2.2.2.2.1.comp
      (measurable_fst.fst.prodMk measurable_snd))

theorem tapedOutside_finite_law {O : OpenStep Ω} {T : TreeSpace Ω}
    {d : ℕ} {pick : S07.CornerPath → Option ℕ} {k : ℕ → ℕ}
    (hO : O.Valid T d pick k) (n : ℕ)
    (N : O.Out → ℕ) (s a : O.Out → ℝ) (R : O.Out → Ω → Set ℂ) :
    let A := tapedOutside O T n N s a R
    (filled A.law A.p).map (Function.uncurry A.fill) = bareLaw (k n) := by
  haveI := hO.2.1
  change (filled (O.law.prod tapeLaw) (fun z => O.per n z.1)).map
      (fun z => (O.fill n z.1.1 (z.2, z.1.2)).1) = _
  rw [filled_tape_map O.law (f := fun z => (O.fill n z.1 z.2).1)
    (hO.2.2.1 n) (hO.2.2.2.1 n).fst]
  have hm : Measurable fun o => (finiteLaw (O.per n o)).map (O.fill n o) :=
    measurable_countable_map finiteLaw (hO.2.2.1 n) (hO.2.2.2.1 n)
  have he := congrArg (Measure.map (Prod.fst : FDisk → S08.Filling))
    (hO.2.2.2.2.2.1 n)
  rw [map_bind_measure O.law hm measurable_fst] at he
  have hcomp (o : O.Out) :
      ((finiteLaw (O.per n o)).map (O.fill n o)).map Prod.fst =
        (finiteLaw (O.per n o)).map (fun C => (O.fill n o C).1) := by
    have hf : Measurable (O.fill n o) :=
      (hO.2.2.2.1 n).comp (measurable_const.prodMk measurable_id)
    exact Measure.map_map measurable_fst hf
  simp_rw [hcomp] at he
  simpa only [Function.comp_def, finiteLaw, Measure.map_fst_prod,
    measure_univ, one_smul, bareLaw] using he

theorem tapedOutside_limit_law {O : OpenStep Ω} {T : TreeSpace Ω}
    {d : ℕ} {pick : S07.CornerPath → Option ℕ} {k : ℕ → ℕ}
    (hO : O.Valid T d pick k) (hT : IsDiskTree T) (n : ℕ)
    (N : O.Out → ℕ) (s a : O.Out → ℝ) (R : O.Out → Ω → Set ℂ) :
    let A := tapedOutside O T n N s a R
    (A.law.prod T.law).map (Function.uncurry A.limit) = unitLaw := by
  haveI := hO.2.1
  haveI := hT.1
  have hm : Measurable (fun z : O.Out × Ω => T.disk (O.tree z.1 z.2)) :=
    hT.2.1.comp hO.2.2.2.2.1
  change (((O.law.prod tapeLaw).prod T.law).map
    ((fun z : O.Out × Ω => T.disk (O.tree z.1 z.2)) ∘ fun z => (z.1.1, z.2))) = _
  rw [← Measure.map_map hm (measurable_fst.fst.prodMk measurable_snd), forget_noise_law]
  change (O.law.prod T.law).map (T.disk ∘ Function.uncurry O.tree) = _
  rw [← Measure.map_map hT.2.1 hO.2.2.2.2.1, hO.2.2.2.2.2.2.1, hT.2.2.2.2.2.1]

theorem tapedOutside_volume {O : OpenStep Ω} {T : TreeSpace Ω}
    (n k : ℕ) (N : O.Out → ℕ) (s a : O.Out → ℝ) (R : O.Out → Ω → Set ℂ)
    (hN : ∀ᵐ o ∂O.law, (N o + O.per n o) % 2 = k % 2 ∧
      ∀ C : FDisk, C.1.1 = O.per n o → (O.fill n o C).1.1 = k ∧
        S03.diskVolume (O.fill n o C).1.2 = N o + S03.diskVolume C.1.2) :
    let A := tapedOutside O T n N s a R
    ∀ᵐ z ∂A.law, (A.N z + A.p z) % 2 = k % 2 ∧
      ∀ C : S08.Filling, C.1 = A.p z → (A.fill z C).1 = k ∧
        S03.diskVolume (A.fill z C).2 = A.N z + S03.diskVolume C.2 := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hN] with z hz
  exact ⟨hz.1, fun C hC => hz.2 (C, z.2) hC⟩

theorem tapedOutside_area {O : OpenStep Ω} {T : TreeSpace Ω}
    [IsProbabilityMeasure O.law] [IsProbabilityMeasure T.law]
    (n : ℕ) (N : O.Out → ℕ) (s a : O.Out → ℝ) (R : O.Out → Ω → Set ℂ)
    (ha : ∀ᵐ z ∂O.law.prod T.law, (T.disk (O.tree z.1 z.2)).totalArea =
      a z.1 + s z.1 ^ 2 * (T.disk z.2).totalArea) :
    let A := tapedOutside O T n N s a R
    ∀ᵐ z ∂A.law.prod T.law, (A.limit z.1 z.2).totalArea =
      A.a z.1 + A.s z.1 ^ 2 * (T.disk z.2).totalArea := by
  apply ae_of_ae_map (μ := (O.law.prod tapeLaw).prod T.law)
    (p := fun z : O.Out × Ω => (T.disk (O.tree z.1 z.2)).totalArea =
      a z.1 + s z.1 ^ 2 * (T.disk z.2).totalArea)
    (measurable_fst.fst.prodMk measurable_snd).aemeasurable
  rw [forget_noise_law]
  exact ha

#print axioms tapedOutside_finite_law
#print axioms tapedOutside_limit_law
end CriticalFK.P493
