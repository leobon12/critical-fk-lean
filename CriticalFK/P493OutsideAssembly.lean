import CriticalFK.P493Outside

/-! Assemble an outside once its two geometric exceptional sets are supplied. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P493
open S48
variable {Ω : Type} [MeasurableSpace Ω]

theorem tapedOutside_good {O : OpenStep Ω} {T : TreeSpace Ω}
    {d : ℕ} {pick : S07.CornerPath → Option ℕ} {k : ℕ → ℕ}
    (hO : O.Valid T d pick k) (hT : IsDiskTree T) (n : ℕ)
    (N : O.Out → ℕ) (s a : O.Out → ℝ) (R : O.Out → Ω → Set ℂ)
    (hN : Measurable N) (hs : Measurable s) (ha : Measurable a)
    {ε c δ : ℝ}
    (hv : ∀ᵐ o ∂O.law, (N o + O.per n o) % 2 = k n % 2 ∧
      ∀ C : FDisk, C.1.1 = O.per n o → (O.fill n o C).1.1 = k n ∧
        S03.diskVolume (O.fill n o C).1.2 = N o + S03.diskVolume C.1.2)
    (harea : ∀ᵐ z ∂O.law.prod T.law,
      (T.disk (O.tree z.1 z.2)).totalArea = a z.1 + s z.1 ^ 2 * (T.disk z.2).totalArea)
    (hnum : O.law {o | ¬ (c ≤ s o ∧ s o ≤ ε ∧ |(O.per n o : ℝ) / k n - s o| < δ ∧
      |N o * areaUnit (k n) - a o| < δ)} ≤ ENNReal.ofReal ε)
    (U : Set (O.Out × Ω)) (W : Set (O.Out × FDisk))
    (hU : MeasurableSet U) (hW : MeasurableSet W)
    (hUprob : (O.law.prod T.law) U ≤ ENNReal.ofReal ε)
    (hWprob : (O.law.bind fun o => (finiteLaw (O.per n o)).map (fun C => (o, C))) W ≤
      ENNReal.ofReal ε)
    (hgeo : ∀ o ω C, C.1.1 = O.per n o → (o, ω) ∉ U → (o, C) ∉ W →
      R o ω ⊆ Metric.closedBall 0 1 ∧ Metric.diam (R o ω) < ε ∧
        NearOff ε (R o ω) (O.fill n o C).1 (T.disk (O.tree o ω))) :
    (tapedOutside O T n N s a R).Good T ε c δ (k n) := by
  haveI := hO.2.1
  haveI := hT.1
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    tapedOutside_measurable hO hT n R hN hs ha
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8,
    tapedOutside_finite_law hO n N s a R,
    tapedOutside_limit_law hO hT n N s a R,
    tapedOutside_volume n (k n) N s a R hv,
    tapedOutside_area n N s a R harea, ?_, ?_⟩
  · let B : Set O.Out := {o | ¬ (c ≤ s o ∧ s o ≤ ε ∧
      |(O.per n o : ℝ) / k n - s o| < δ ∧ |N o * areaUnit (k n) - a o| < δ)}
    have hp' : Measurable (fun o => (O.per n o : ℝ)) :=
      (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (hO.2.2.1 n)
    have hN' : Measurable (fun o => (N o : ℝ)) :=
      (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp hN
    have hB : MeasurableSet B := ((measurableSet_le measurable_const hs).inter
      ((measurableSet_le hs measurable_const).inter
        ((measurableSet_lt ((hp'.div_const _).sub hs).abs measurable_const).inter
          (measurableSet_lt ((hN'.mul_const _).sub ha).abs measurable_const)))).compl
    change (O.law.prod tapeLaw) (Prod.fst ⁻¹' B) ≤ _
    rw [← Measure.map_apply measurable_fst hB, Measure.map_fst_prod,
      measure_univ, one_smul]
    exact hnum
  · let π : (O.Out × Tape) × Ω → O.Out × Ω := fun z => (z.1.1, z.2)
    let ψ : (O.Out × Tape) × S08.Filling → O.Out × FDisk :=
      fun z => (z.1.1, (z.2, z.1.2))
    have hπ : Measurable π := measurable_fst.fst.prodMk measurable_snd
    have hψ : Measurable ψ :=
      measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd)
    refine ⟨π ⁻¹' U, ψ ⁻¹' W, hπ hU, hψ hW, ?_, ?_, ?_⟩
    · change ((O.law.prod tapeLaw).prod T.law) (π ⁻¹' U) ≤ _
      rw [← Measure.map_apply hπ hU, forget_noise_law]
      exact hUprob
    · change filled (O.law.prod tapeLaw) (fun z => O.per n z.1) (ψ ⁻¹' W) ≤ _
      rw [← Measure.map_apply hψ hW]
      have hmap := filled_tape_map O.law (f := fun z : O.Out × FDisk => z)
        (hO.2.2.1 n) measurable_id
      change (filled (O.law.prod tapeLaw) (fun z => O.per n z.1)).map ψ = _ at hmap
      rw [hmap]
      exact hWprob
    · rintro ⟨o, tape⟩ ω C hC hU' hW'
      exact hgeo o ω (C, tape) hC hU' hW'

#print axioms tapedOutside_good
end CriticalFK.P493
