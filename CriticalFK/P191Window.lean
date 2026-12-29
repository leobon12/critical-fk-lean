import CriticalFK.P189Length
import CriticalFK.P170Cut

/-! The counting intensity of the critical sphere is finite on a compact window of perimeters. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P191
open S08 S09

theorem areaDensity_le {a s v : ℝ} (ha : 0 < a) (hs : a ≤ s) :
    S04.areaDensity 1 s v ≤ ENNReal.ofReal (a ^ (-2 : ℤ)) := by
  have hs0 := ha.trans_le hs
  unfold S04.areaDensity
  split_ifs with hv
  · apply ENNReal.ofReal_le_ofReal
    have e : s ^ (2 * (1 : ℝ)) / Real.Gamma 1 * v ^ (-1 - (1 : ℝ)) * Real.exp (-(s ^ 2) / v) =
        s ^ (-2 : ℤ) * ((s ^ 2 / v) ^ 2 * Real.exp (-(s ^ 2 / v))) := by
      rw [Real.Gamma_one, show (2 * (1 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show (-1 - (1 : ℝ)) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, neg_div,
        zpow_neg, zpow_neg]
      norm_cast
      field_simp
    have hx : 0 ≤ s ^ 2 / v := by positivity
    have h1 : (s ^ 2 / v) ^ 2 * Real.exp (-(s ^ 2 / v)) ≤ 1 := by
      have h2 := Real.add_one_le_exp (s ^ 2 / v / 2)
      have h3 : (s ^ 2 / v / 2) ^ 2 ≤ Real.exp (s ^ 2 / v / 2) ^ 2 / 4 := by
        have h4 : s ^ 2 / v / 2 ≤ Real.exp (s ^ 2 / v / 2) / 2 := by
          have h5 := Real.two_mul_le_exp (x := s ^ 2 / v / 2)
          linarith
        calc _ ≤ (Real.exp (s ^ 2 / v / 2) / 2) ^ 2 := by gcongr
          _ = _ := by ring
      have h6 : Real.exp (s ^ 2 / v / 2) ^ 2 = Real.exp (s ^ 2 / v) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [h6] at h3
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      nlinarith
    rw [e]
    calc _ ≤ s ^ (-2 : ℤ) * 1 := by gcongr
      _ ≤ a ^ (-2 : ℤ) := by
        rw [mul_one, zpow_neg, zpow_neg]
        norm_cast
        gcongr
  · exact zero_le

theorem palmDensity_le {a C : ℝ} {p : ℝ × ℝ} (ha : 0 < a) (hC : 0 ≤ C) (hs : a ≤ p.1) :
    palmDensity 1 C p ≤ ENNReal.ofReal (C * a ^ (-5 : ℤ)) * ENNReal.ofReal (a ^ (-2 : ℤ)) *
      ENNReal.ofReal (a ^ (-2 : ℤ)) := by
  unfold palmDensity
  split_ifs with h
  · refine mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (areaDensity_le ha hs))
      (areaDensity_le ha hs)
    gcongr
    rw [show (-2 * (1 : ℝ) - 3) = ((-5 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_neg]
    norm_cast
    gcongr
  · exact zero_le

theorem palmWindow_finite {a b C : ℝ} (ha : 0 < a) (hC : 0 ≤ C) :
    palmParameterLaw 1 C {p | a ≤ p.1 ∧ p.1 ≤ b} < ⊤ := by
  have hm : MeasurableSet {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ b} :=
    (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const)
  let K := ENNReal.ofReal (C * a ^ (-5 : ℤ)) * ENNReal.ofReal (a ^ (-2 : ℤ)) *
      ENNReal.ofReal (a ^ (-2 : ℤ))
  rw [palmParameterLaw, withDensity_apply _ hm]
  calc _ ≤ ∫⁻ p in {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ b},
        (Icc a b ×ˢ Icc (0 : ℝ) 1).indicator (fun _ => K) p := by
        refine setLIntegral_mono' hm fun p hp => ?_
        by_cases hv : 0 < p.2 ∧ p.2 < 1
        · rw [indicator_of_mem (show p ∈ Icc a b ×ˢ Icc (0 : ℝ) 1 from ⟨hp, hv.1.le, hv.2.le⟩)]
          exact palmDensity_le ha hC hp.1
        · rw [palmDensity, ite_eq_right fun h => hv h.2]; exact zero_le
    _ ≤ ∫⁻ p, (Icc a b ×ˢ Icc (0 : ℝ) 1).indicator (fun _ => K) p := setLIntegral_le_lintegral _ _
    _ = K * volume (Icc a b ×ˢ Icc (0 : ℝ) 1) :=
        lintegral_indicator_const (measurableSet_Icc.prod measurableSet_Icc) _
    _ < ⊤ := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
        finiteness

theorem pairWindow_finite (h4 : CriticalFK.S04.U4_3_intrinsic_version) {a b : ℝ} (ha : 0 < a) :
    quantumPairLaw 2 criticalPalmConstant {p | a ≤ p.1.1 ∧ p.1.1 ≤ b} < ⊤ := by
  by_cases hex : ∃ K, IsDiskAreaKernel 2 K
  · obtain ⟨q1, -⟩ := P189.pair_facts_of h4
      (by rw [show diskAreaKernel 2 = hex.choose from dite_eq_left hex]; exact hex.choose_spec)
    have hm : MeasurableSet {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ b} :=
      (measurableSet_le measurable_const measurable_fst).inter
        (measurableSet_le measurable_fst measurable_const)
    have h := palmWindow_finite (b := b) ha (C := criticalPalmConstant) (by unfold criticalPalmConstant; positivity)
    rwa [← q1, Measure.map_apply measurable_fst hm] at h
  · have e : diskAreaKernel 2 = fun _ _ => 0 := dite_eq_right hex
    have e0 : quantumPairLaw 2 criticalPalmConstant = 0 := by
      unfold quantumPairLaw matchedPairLaw
      rw [e]
      simp
    rw [e0]
    simp

/-- Forgetting the three area marks. -/
theorem marked_forget {P : Measure ST2.State} {ν : Measure ST3.LoopCollection}
    {W : Set (ST2.State × ST3.Loop)} (hW : MeasurableSet W) :
    P189.markedOf P ν {y | (y.1.1.1, y.2.1) ∈ W} = decoratedLoopPalm P ν (P189.forget ⁻¹' W) := by
  have m1 : MeasurableSet {y : SphereMarked | (y.1.1.1, y.2.1) ∈ W} :=
    (by fun_prop : Measurable fun y : SphereMarked => (y.1.1.1, y.2.1)) hW
  have mK := P170.decorated_measurable
  let F : ST2.State × ST3.LoopCollection → ℝ≥0∞ := fun x =>
    (((loopCounting x.2).prod fairSide).map (fun y => (x.1, x.2, y.1, y.2))) (P189.forget ⁻¹' W)
  have mF : Measurable F := (Measure.measurable_coe (P189.measurable_forget hW)).comp mK
  have e1 (y : SphereSample) : (((loopCounting y.1.2).prod fairSide).map (fun p => (y, p)))
      {y | (y.1.1.1, y.2.1) ∈ W} = F y.1 := by
    have m2 : Measurable (fun p : ST3.Loop × Bool => (y.1.1, y.1.2, p.1, p.2)) := by fun_prop
    simp only [F]
    rw [Measure.map_apply measurable_prodMk_left m1, Measure.map_apply m2 (P189.measurable_forget hW)]
    rfl
  rw [P189.markedOf, Measure.bind_apply m1 P189.marking_measurable.aemeasurable]
  simp_rw [e1]
  rw [P189.samplingOf, Measure.lintegral_bind (f := fun y : SphereSample => F y.1)
    P189.sampling_measurable.aemeasurable
    (mF.comp measurable_fst).aemeasurable, decoratedLoopPalm,
    Measure.bind_apply (P189.measurable_forget hW) mK.aemeasurable]
  refine lintegral_congr fun x => ?_
  have := P49.threeAreaMarks_probability (x.1.2 : Measure ST3.Sphere)
  rw [lintegral_map (f := fun y : SphereSample => F y.1) (mF.comp measurable_fst) measurable_prodMk_left]
  simp [F]

/-- The counting intensity of a window is the mass of the window for the pair law, for any laws
with the cut identity. -/
theorem window_mass {P : Measure ST2.State} {ν νd : Measure ST3.LoopCollection}
    [IsProbabilityMeasure νd] (h1 : CutIdentity 2 criticalPalmConstant P ν νd)
    (h2 : CriticalFK.S04.U4_3_intrinsic_version) (a b : ℝ) :
    P189.markedOf P ν {y | a ≤ intrinsicLength y.1.1.1 y.2.1 ∧ intrinsicLength y.1.1.1 y.2.1 ≤ b} =
      quantumPairLaw 2 criticalPalmConstant {p | a ≤ p.1.1 ∧ p.1.1 ≤ b} := by
  obtain ⟨J, j1, j2, j3, j4, j5⟩ := h1
  obtain ⟨sq, q2⟩ := P189.pair_facts h2
  have j2' : J.map (fun r => (r.2.1, r.2.2.2)) =
    (quantumPairLaw 2 criticalPalmConstant).prod (Measure.pi fun _ : Bool => νd) := j2
  have sJ : SigmaFinite J := SigmaFinite.of_map _ j5 (by rw [j2']; infer_instance)
  have proper : ∀ᵐ r ∂J, ProperPair r.2.1 := by
    refine ae_of_ae_map (p := fun q : QuantumPair × (Bool → ST3.LoopCollection) => ProperPair q.1) j5 ?_
    rw [j2']; exact Measure.quasiMeasurePreserving_fst.ae q2
  have len : ∀ᵐ r ∂J, intrinsicLength (P189.forget r.1).1 (P189.forget r.1).2 = r.2.1.1.1 := by
    filter_upwards [j3, proper] with r hr hp
    exact P189.intrinsicLength_eq h2 _ _ _ _ _ hr.1 hp
  have := P189.record_standard
  have := P189.state_standard
  have : PolishSpace ST3.Loop := ST3.loop_polish
  obtain ⟨L, mL, hL⟩ := P189.borel_version J (g := fun r : CutRecord => P189.forget r.1)
    (P189.measurable_forget.comp measurable_fst)
    (m := fun r : CutRecord => r.2.1.1.1) (by fun_prop) (F := fun x => intrinsicLength x.1 x.2) (by
      filter_upwards [j3, len] with r hr hp using ⟨hp, hr.1.1⟩)
  have e : J.map (fun r : CutRecord => P189.forget r.1) = (decoratedLoopPalm P ν).map P189.forget := by
    rw [← show J.map Prod.fst = decoratedLoopPalm P ν from j1,
      Measure.map_map P189.measurable_forget measurable_fst]; rfl
  have hLJ : ∀ᵐ r ∂J, intrinsicLength (P189.forget r.1).1 (P189.forget r.1).2 =
      L (P189.forget r.1) :=
    (ae_of_ae_map (P189.measurable_forget.comp measurable_fst).aemeasurable hL).mono fun r hr => hr.1
  rw [e] at hL
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hL)
  have good : ∀ x ∉ N, intrinsicLength x.1 x.2 = L x := fun x hx => by
    by_contra hc; exact hx (hN fun h => hc h.1)
  let W : Set (ST2.State × ST3.Loop) := {x | a ≤ L x ∧ L x ≤ b}
  have mW : MeasurableSet W := (measurableSet_le measurable_const mL).inter
    (measurableSet_le mL measurable_const)
  have n0 : P189.markedOf P ν {y | (y.1.1.1, y.2.1) ∈ N} = 0 := by
    rw [marked_forget hNm, ← Measure.map_apply P189.measurable_forget hNm]; exact hN0
  have mV : MeasurableSet {q : QuantumPair × (Bool → ST3.LoopCollection) |
      a ≤ q.1.1.1 ∧ q.1.1.1 ≤ b} := by
    have m : Measurable fun q : QuantumPair × (Bool → ST3.LoopCollection) => q.1.1.1 := by fun_prop
    exact (measurableSet_le measurable_const m).inter (measurableSet_le m measurable_const)
  have n1 : ∀ᵐ y ∂P189.markedOf P ν, intrinsicLength y.1.1.1 y.2.1 = L (y.1.1.1, y.2.1) :=
    (measure_eq_zero_iff_ae_notMem.1 n0).mono fun y hy => good _ hy
  calc
    _ = P189.markedOf P ν {y | (y.1.1.1, y.2.1) ∈ W} := by
        refine measure_congr ?_
        filter_upwards [n1] with y hy
        apply propext
        change (a ≤ intrinsicLength y.1.1.1 y.2.1 ∧ intrinsicLength y.1.1.1 y.2.1 ≤ b) ↔
          (a ≤ L (y.1.1.1, y.2.1) ∧ L (y.1.1.1, y.2.1) ≤ b)
        rw [hy]
    _ = J {r | P189.forget r.1 ∈ W} := by
        rw [marked_forget mW, ← show J.map Prod.fst = decoratedLoopPalm P ν from j1,
          Measure.map_apply measurable_fst (P189.measurable_forget mW)]; rfl
    _ = J {r | a ≤ r.2.1.1.1 ∧ r.2.1.1.1 ≤ b} := by
        refine measure_congr ?_
        filter_upwards [hLJ, len] with r h1 h2
        apply propext
        change (a ≤ L (P189.forget r.1) ∧ L (P189.forget r.1) ≤ b) ↔ _
        rw [← h1, h2]
    _ = quantumPairLaw 2 criticalPalmConstant {p | a ≤ p.1.1 ∧ p.1.1 ≤ b} := by
        rw [show J {r | a ≤ r.2.1.1.1 ∧ r.2.1.1.1 ≤ b} = J.map (fun r => (r.2.1, r.2.2.2))
            {q | a ≤ q.1.1.1 ∧ q.1.1.1 ≤ b} from (Measure.map_apply_of_aemeasurable j5 mV).symm, j2',
          show {q : QuantumPair × (Bool → ST3.LoopCollection) | a ≤ q.1.1.1 ∧ q.1.1.1 ≤ b} =
            {p : QuantumPair | a ≤ p.1.1 ∧ p.1.1 ≤ b} ×ˢ univ by ext; simp,
          Measure.prod_prod, measure_univ, mul_one]

theorem sphereWindow_finite (h1 : CriticalFK.S08.P5_9) (h2 : CriticalFK.S04.U4_3_intrinsic_version)
    {a b : ℝ} (ha : 0 < a) : IsFiniteMeasure (sphereWindowLaw a b) := by
  constructor
  rw [sphereWindowLaw, Measure.restrict_apply_univ]
  exact (window_mass h1.1 h2 a b).trans_lt (pairWindow_finite h2 ha)

/-- The jointly measurable area kernels exist: otherwise the chosen kernel is zero and does not
disintegrate a probability law. -/
theorem kernel_exists (h3 : CriticalFK.S08.U5_9_measurable) : IsDiskAreaKernel 2 (diskAreaKernel 2) := by
  rcases P170.kernel_cases 2 with h | h
  · exact h
  · exfalso
    obtain ⟨-, e1, e2, -⟩ := h3.2.2.2.2.2.2 1 one_pos
    rw [h] at e2
    have e3 : S04.criticalDisk 1 = 0 := by rw [e2]; simp
    rw [e3, Measure.map_zero] at e1
    have e4 : ∀ᵐ v ∂S04.diskAreaLaw 1 1, False := by rw [← e1]; simp
    have e5 := P189.ae_area one_pos e4
    have e6 : volume (Ioi (0 : ℝ)) = 0 := measure_mono_null (fun v hv => fun h => h hv) e5
    simp at e6

/-- The mass of the window of the sphere. -/
theorem sphereWindow_mass (h1 : CriticalFK.S08.P5_9) (h2 : CriticalFK.S04.U4_3_intrinsic_version)
    (h3 : CriticalFK.S08.U5_9_measurable) (a b : ℝ) :
    sphereWindowLaw a b univ = palmParameterLaw 1 criticalPalmConstant {p | a ≤ p.1 ∧ p.1 ≤ b} := by
  have hm : MeasurableSet {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ b} :=
    (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const)
  rw [sphereWindowLaw, Measure.restrict_apply_univ, ← (P189.pair_facts_of h2 (kernel_exists h3)).1,
    Measure.map_apply measurable_fst hm]
  exact window_mass h1.1 h2 a b

#print axioms window_mass
#print axioms kernel_exists
end CriticalFK.P191
