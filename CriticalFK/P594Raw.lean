import CriticalFK.P594Limit

/-! P594: Borel readings of the raw sample, and the exact identity in real numbers. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical BoundedContinuousFunction
namespace CriticalFK.P594
open I01

/-- Two finite measures agree when all products of bounded continuous functions do. -/
theorem ext_products {Z T : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [HasOuterApproxClosed Z] [TopologicalSpace T] [MeasurableSpace T] [BorelSpace T]
    [HasOuterApproxClosed T] {μ ν : Measure (Z × T)} [IsFiniteMeasure μ]
    (h : ∀ (f : Z →ᵇ ℝ≥0) (g : T →ᵇ ℝ≥0),
      ∫⁻ p, (f p.1 : ℝ≥0∞) * g p.2 ∂μ = ∫⁻ p, (f p.1 : ℝ≥0∞) * g p.2 ∂ν) : μ = ν := by
  let e : (Z × T) ≃ᵐ ((Unit → Z) × (Unit → T)) :=
    .symm <| .prodCongr (.funUnique ..) (.funUnique ..)
  rw [← e.map_measurableEquiv_injective.eq_iff]
  refine Measure.ext_of_lintegral_prod_mul_prod_boundedContinuousFunction fun f g ↦ ?_
  rw [lintegral_map_equiv, lintegral_map_equiv]
  simpa [e] using! h (f ()) (g ())

def realOf {Z : Type*} [TopologicalSpace Z] (f : Z →ᵇ ℝ≥0) : Z →ᵇ ℝ :=
  ⟨⟨fun x => (f x : ℝ), by fun_prop⟩, f.map_bounded'⟩

@[simp] theorem realOf_apply {Z : Type*} [TopologicalSpace Z] (f : Z →ᵇ ℝ≥0) (x : Z) :
    realOf f x = (f x : ℝ) := rfl

theorem ofReal_three (a b : ℝ≥0) {w : ℝ} : ENNReal.ofReal ((b : ℝ) * ((a : ℝ) * w)) =
    (a : ℝ≥0∞) * b * ENNReal.ofReal w := by
  rw [ENNReal.ofReal_mul (NNReal.coe_nonneg b), ENNReal.ofReal_mul (NNReal.coe_nonneg a),
    ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_coe_nnreal]
  ring

theorem lintegral_weighted {Z T S : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
    [OpensMeasurableSpace Z] [TopologicalSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]
    [MeasurableSpace S] {μ : Measure S} [IsFiniteMeasure μ] {W : S → ℝ} (hW : AEMeasurable W μ)
    (h0 : ∀ s, 0 ≤ W s) {K : ℝ} (hK : ∀ s, W s ≤ K) {q : S → Z} {t : S → T}
    (hq : AEMeasurable q μ) (ht : AEMeasurable t μ) (f : Z →ᵇ ℝ≥0) (g : T →ᵇ ℝ≥0) :
    ∫⁻ p, (f p.1 : ℝ≥0∞) * g p.2 ∂(μ.withDensity fun s => ENNReal.ofReal (W s)).map
        (fun s => (q s,t s)) =
      ENNReal.ofReal (∫ s, realOf g (t s) * (realOf f (q s) * W s) ∂μ) := by
  have hac := withDensity_absolutelyContinuous μ fun s => ENNReal.ofReal (W s)
  have hf : Measurable fun x => (f x : ℝ≥0∞) := (f.continuous.measurable).coe_nnreal_ennreal
  have hg : Measurable fun x => (g x : ℝ≥0∞) := (g.continuous.measurable).coe_nnreal_ennreal
  have hfg : Measurable fun p : Z × T => (f p.1 : ℝ≥0∞) * g p.2 :=
    (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  have hi : Integrable (fun s => realOf g (t s) * (realOf f (q s) * W s)) μ := by
    refine Integrable.of_bound (C := ‖realOf g‖ * (‖realOf f‖ * K)) ?_ (.of_forall fun s => ?_)
    · exact (((realOf g).continuous.measurable.comp_aemeasurable ht).mul
        (((realOf f).continuous.measurable.comp_aemeasurable hq).mul hW)).aestronglyMeasurable
    · rw [norm_mul, norm_mul]
      have hw : ‖W s‖ ≤ K := by rw [Real.norm_eq_abs, abs_of_nonneg (h0 s)]; exact hK s
      gcongr
      · exact (realOf g).norm_coe_le_norm _
      · exact (realOf f).norm_coe_le_norm _
  have h1 := ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun s =>
    mul_nonneg (NNReal.coe_nonneg _) (mul_nonneg (NNReal.coe_nonneg _) (h0 s)))
  have h2 : ∫⁻ s, (f (q s, t s).1 : ℝ≥0∞) * g (q s, t s).2
        ∂(μ.withDensity fun s => ENNReal.ofReal (W s)) =
        ∫⁻ s, ENNReal.ofReal (W s) * ((f (q s) : ℝ≥0∞) * g (t s)) ∂μ :=
    lintegral_withDensity_eq_lintegral_mul₀ hW.ennreal_ofReal
      (hfg.comp_aemeasurable (hq.prodMk ht))
  rw [lintegral_map' hfg.aemeasurable ((hq.prodMk ht).mono_ac hac), h1]
  refine h2.trans (lintegral_congr fun s => ?_)
  simp only [realOf_apply, ofReal_three]
  rw [mul_comm]

section Raw
variable {c : FiniteChartCode} {P : ℝ} {r : ∀ b, LocalReading c b}

theorem measurable_rawLocal (hb : HoleBorel) (hP : 1 < P) (hr : ∀ b, Measurable (r b)) :
    Measurable (rawLocal c P r) :=
  (continuous_localOf c).measurable.comp (hb c 0 P r hP hr []).2.2.2.2

theorem measurable_rawNodes (hb : HoleBorel) (hP : 1 < P) (hr : ∀ b, Measurable (r b))
    (E : Finset S12.Address) :
    Measurable fun w : PalmSample × MosaicMarks => rawNodes E P w.1 :=
  measurable_pi_iff.2 fun e => (measurable_pi_apply e.val).comp
    (measurable_fst.comp (hb c 0 P r hP hr []).2.2.2.2)

theorem measurable_sphereSize : Measurable sphereSize :=
  P191.measurable_sigma_out _ fun k =>
    (measurable_const : Measurable fun _ => 2 * (k + 1))

theorem measurable_filled (hb : HoleBorel) (hP : 1 < P) (hr : ∀ b, Measurable (r b))
    (E : Finset S12.Address) (l : S12.Address) (M : ℕ) :
    Measurable fun w : PalmSample × MosaicMarks => filledNodes E P l M w.1 := by
  refine measurable_pi_iff.2 fun e => ?_
  have h1 := (measurable_pi_apply e.val).comp
    (measurable_fst.comp (hb c 0 P r hP hr []).2.2.2.2)
  have h2 : Measurable fun w : PalmSample × MosaicMarks => ENNReal.ofReal
      (pairAreaUnit P * ((diskSize e w.1 : ℝ) + M - sphereSize w.1)) := by
    have a1 : Measurable fun n : ℕ => (n : ℝ) := measurable_of_countable _
    have a2 : Measurable fun w : PalmSample × MosaicMarks => (diskSize e w.1 : ℝ) :=
      a1.comp ((hb c 0 P r hP hr e).2.2.2.1.comp measurable_fst)
    have a3 : Measurable fun w : PalmSample × MosaicMarks => (sphereSize w.1 : ℝ) :=
      a1.comp (measurable_sphereSize.comp measurable_fst)
    exact (((a2.add_const (M : ℝ)).sub a3).const_mul _).ennreal_ofReal
  unfold filledNodes
  split_ifs with h
  · exact continuous_setArea.measurable.comp (h2.prodMk h1)
  · exact h1

theorem measurable_perim (hb : HoleBorel) (hP : 1 < P) (hr : ∀ b, Measurable (r b))
    (a : S12.Address) : Measurable fun w : PalmSample × MosaicMarks => diskPerimeter a w.1 :=
  measurable_snd.snd.fst.comp (hb c 0 P r hP hr a).2.2.1

theorem measurable_weight (hb : HoleBorel) (hP : 1 < P) (hr : ∀ b, Measurable (r b))
    (E : Finset S12.Address) (m k : ℕ) :
    Measurable fun w => firstWeight (rawCut c E m P w) k := by
  have h : ∀ i, Measurable fun w => rawCut c E m P w i := fun i => by
    unfold rawCut
    have hn : Measurable fun n : ℕ => cutoff m ((n : ℝ) / P) := measurable_of_countable _
    by_cases ha : Active E (addr i)
    · simp only [ha, true_and]
      exact Measurable.ite (hb c 0 P r hP hr (addr i)).2.1
        (hn.comp (measurable_perim hb hP hr (addr i))) measurable_const
    · simp only [ha, false_and, ite_false]
      exact measurable_const
  exact (h k).mul (Finset.measurable_fun_prod _ fun i _ => measurable_const.sub (h i))

/-- N times the mass of the residual volume when the sphere gets 2N triangles. -/
def residual (N : ℕ) (l : S12.Address) (x : PalmSample) : ℝ :=
  (N : ℝ) * S03.volumeMass (diskPerimeter l x)
    (2 * (N : ℤ) - ((sphereSize x - diskSize l x : ℕ) : ℤ))

theorem residual_nonneg (N : ℕ) (l : S12.Address) (x : PalmSample) : 0 ≤ residual N l x :=
  mul_nonneg N.cast_nonneg ENNReal.toReal_nonneg

theorem measurable_residual (hb : HoleBorel) (hP : 1 < P) (hr : ∀ b, Measurable (r b))
    (N : ℕ) (l : S12.Address) :
    Measurable fun w : PalmSample × MosaicMarks => residual N l w.1 := by
  have h : Measurable fun q : ℕ × ℕ => (N : ℝ) * S03.volumeMass q.1 (2 * (N : ℤ) - (q.2 : ℤ)) :=
    measurable_of_countable _
  exact h.comp (measurable_snd.snd.comp (hb c 0 P r hP hr l).2.2.1)

theorem parity (l : S12.Address) {x : PalmSample} (h : diskSize l x ≤ sphereSize x) :
    Even (((sphereSize x - diskSize l x : ℕ) : ℤ) + (diskPerimeter l x : ℤ)) := by
  have hp : ((diskSize l x : ℕ) : ℤ) % 2 = (diskPerimeter l x : ℤ) % 2 := by
    unfold diskSize diskPerimeter
    cases finiteCaller x l with
    | none => rfl
    | some d => exact P71.volume_mod_two d.disk.filling.2
  rw [Int.even_iff]
  have hs : sphereSize x = 2 * (x.1 + 1) := rfl
  omega

/-- `exact_weighted` in real numbers. -/
theorem exact_real [IsFiniteMeasure (pairLaw P)] (hb : HoleBorel) (hf : FreshHole) (hP : 1 < P) (hr : ∀ b, Measurable (r b))
    (bound : ℕ) {E : Finset S12.Address} {m k n : ℕ} (hk : Active E (addr k))
    (h0 : pairLaw P (sizeSet n) ≠ 0) (h1 : pairLaw P (sizeSet n) ≠ ⊤)
    (f : (E → Node) →ᵇ ℝ≥0) (g : LocalPart c →ᵇ ℝ≥0) :
    ∫ w in rawChart c bound P, realOf g (rawLocal c P r w) * (realOf f (rawNodes E P w.1) *
        firstWeight (rawCut c E m P w) k) ∂(exactPalmLaw n P).prod mosaicMarkLaw =
      (pairLaw P (sizeSet n))⁻¹.toReal / ((n + 1 : ℕ) : ℝ) *
        ∫ w in rawChart c bound P, realOf g (rawLocal c P r w) *
          (realOf f (filledNodes E P (addr k) (2 * (n + 1)) w.1) *
            (firstWeight (rawCut c E m P w) k * residual (n + 1) (addr k) w.1))
          ∂(pairLaw P).prod mosaicMarkLaw := by
  have m1 := (realOf g).continuous.measurable.comp (measurable_rawLocal hb hP hr)
  have m2 := (realOf f).continuous.measurable.comp (measurable_rawNodes hb hP hr E)
  have m3 := (realOf f).continuous.measurable.comp
    (measurable_filled hb hP hr E (addr k) (2 * (n + 1)))
  have m4 := measurable_weight hb hP hr E m k
  have m5 := measurable_residual hb hP hr (n + 1) (addr k)
  have w0 : ∀ w, 0 ≤ firstWeight (rawCut c E m P w) k := fun w =>
    firstWeight_nonneg (rawCut_nonneg E m w) (rawCut_le E m w) k
  have hN : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have i1 := integral_eq_lintegral_of_nonneg_ae
    (μ := ((exactPalmLaw n P).prod mosaicMarkLaw).restrict (rawChart c bound P))
    (f := fun w => realOf g (rawLocal c P r w) * (realOf f (rawNodes E P w.1) *
        firstWeight (rawCut c E m P w) k)) (.of_forall fun w => mul_nonneg (NNReal.coe_nonneg _)
      (mul_nonneg (NNReal.coe_nonneg _) (w0 w))) (m1.mul (m2.mul m4)).aestronglyMeasurable
  have i2 := integral_eq_lintegral_of_nonneg_ae
    (μ := ((pairLaw P).prod mosaicMarkLaw).restrict (rawChart c bound P))
    (f := fun w => realOf g (rawLocal c P r w) *
          (realOf f (filledNodes E P (addr k) (2 * (n + 1)) w.1) *
            (firstWeight (rawCut c E m P w) k * residual (n + 1) (addr k) w.1)))
    (.of_forall fun w => mul_nonneg (NNReal.coe_nonneg _)
      (mul_nonneg (NNReal.coe_nonneg _) (mul_nonneg (w0 w) (residual_nonneg _ _ _))))
      (m1.mul (m3.mul (m4.mul m5))).aestronglyMeasurable
  rw [i1, i2]
  simp only [realOf_apply, ofReal_three]
  have e := exact_weighted hb hf (bound := bound) (m := m) hP hr hk h0 h1 (fun v => (f v : ℝ≥0∞))
    (f.continuous.measurable).coe_nnreal_ennreal (fun v => (g v : ℝ≥0∞))
    (g.continuous.measurable).coe_nnreal_ennreal
  rw [e, ENNReal.toReal_mul]
  have e2 : ∀ w : PalmSample × MosaicMarks,
      (f (filledNodes E P (addr k) (2 * (n + 1)) w.1) : ℝ≥0∞) * g (rawLocal c P r w) *
        ENNReal.ofReal (firstWeight (rawCut c E m P w) k * residual (n + 1) (addr k) w.1) =
      ((n + 1 : ℕ) : ℝ≥0∞) * ((f (filledNodes E P (addr k) (2 * (n + 1)) w.1) : ℝ≥0∞) *
        g (rawLocal c P r w) * ENNReal.ofReal (firstWeight (rawCut c E m P w) k) *
        ENNReal.ofReal (S03.volumeMass (diskPerimeter (addr k) w.1) (((2 * (n + 1) : ℕ) : ℤ) -
          ((sphereSize w.1 - diskSize (addr k) w.1 : ℕ) : ℤ)))) := by
    intro w
    rw [ENNReal.ofReal_mul (w0 w), residual, ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
    push_cast
    ring
  simp only [e2]
  rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _), ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ← mul_assoc, div_mul_cancel₀ _ hN]

end Raw
end CriticalFK.P594
