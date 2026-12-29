import CriticalFK.P494Pair

/-! P494: integration against the pair law in homogeneous coordinates. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P494
open S04 S08

attribute [local instance] standard_state

/-- Two unit disks and a phase, given both areas. -/
def baseK : Kernel (ℝ × ℝ) ((DiskState × DiskState) × ℝ) :=
  ((ker.comap Prod.fst measurable_fst) ×ₖ (ker.comap Prod.snd measurable_snd)) ×ₖ (Kernel.const _ phaseLaw)

instance : IsMarkovKernel baseK := by unfold baseK; infer_instance

theorem baseK_apply (p : ℝ × ℝ) : baseK p = ((ker p.1).prod (ker p.2)).prod phaseLaw := by
  simp only [baseK, Kernel.prod_apply, Kernel.comap_apply, Kernel.const_apply]

/-- Both disks scaled. -/
def scaleBoth (A : ℝ) (z : (DiskState × DiskState) × ℝ) : (DiskState × DiskState) × ℝ :=
  ((scaleDisk A z.1.1, scaleDisk A z.1.2), z.2)

theorem measurable_scaleBoth : Measurable fun p : ℝ × ((DiskState × DiskState) × ℝ) => scaleBoth p.1 p.2 :=
  ((measurable_scaleDisk.comp (measurable_fst.prodMk measurable_snd.fst.fst)).prodMk
    (measurable_scaleDisk.comp (measurable_fst.prodMk measurable_snd.fst.snd))).prodMk measurable_snd.snd

theorem measurable_scaleBothAt (A : ℝ) : Measurable (scaleBoth A) := measurable_scaleBoth.comp measurable_prodMk_left

theorem pairK_base (s v : ℝ) : pairK (s, v) = (baseK (v / s ^ 2, (1 - v) / s ^ 2)).map (scaleBoth (s ^ 2)) := by
  have m := measurable_scaleAt (s ^ 2)
  rw [pairK_apply, baseK_apply]
  simp only [scaled]
  rw [Measure.map_prod_map _ _ m m]
  conv_lhs => rw [← Measure.map_id (μ := phaseLaw)]
  rw [Measure.map_prod_map _ _ (m.prodMap m) measurable_id]
  rfl

/-- The unit pair in the window `J`: scale, and the pair scaled to volume one. -/
def unitPair (e : DiskState × DiskState) : ℝ := diskArea e.1 + diskArea e.2

theorem pair_integral {J : Set ℝ} (hJ : MeasurableSet J) (hJ0 : J ⊆ Ioi 0) (hf : IsFiniteMeasure (scaleLaw J)) {F : QuantumPair → ℝ≥0∞}
    (hF : Measurable F) : ∫⁻ q, J.indicator 1 q.1.1 * F q ∂quantumPairLaw 2 criticalPalmConstant =
      ∫⁻ x, ∫⁻ y, weight J (x + y) * ∫⁻ z, F ((1 / Real.sqrt (x + y), (1 / Real.sqrt (x + y)) ^ 2 * x),
        scaleBoth ((1 / Real.sqrt (x + y)) ^ 2) z) ∂baseK (x, y) ∂unitArea ∂unitArea := by
  let G : ℝ × (ℝ × ℝ) → ℝ≥0∞ := fun p => ∫⁻ z, F ((p.1, p.1 ^ 2 * p.2.1), scaleBoth (p.1 ^ 2) z) ∂baseK p.2
  have mI : Measurable (J.indicator (1 : ℝ → ℝ≥0∞)) := measurable_one.indicator hJ
  have mG : Measurable G := by
    have mH : Measurable fun q : (ℝ × (ℝ × ℝ)) × ((DiskState × DiskState) × ℝ) =>
        F ((q.1.1, q.1.1 ^ 2 * q.1.2.1), scaleBoth (q.1.1 ^ 2) q.2) :=
      hF.comp ((by fun_prop : Measurable fun q : (ℝ × (ℝ × ℝ)) × ((DiskState × DiskState) × ℝ) => (q.1.1, q.1.1 ^ 2 * q.1.2.1)).prodMk
        (measurable_scaleBoth.comp ((measurable_fst.fst.pow_const 2).prodMk measurable_snd)))
    exact Measurable.lintegral_kernel_prod_right' (κ := baseK.comap Prod.snd measurable_snd) mH
  rw [← two_areas hJ hJ0 hf mG, pair_eq]
  have := P189.palm_sigma criticalPalmConstant
  have mF : Measurable fun q : QuantumPair => J.indicator 1 q.1.1 * F q := (mI.comp measurable_fst.fst).mul hF
  rw [Measure.lintegral_compProd mF]
  have mF2 : Measurable fun p : ℝ × ℝ => ∫⁻ z, J.indicator 1 p.1 * F (p, z) ∂pairK p :=
    Measurable.lintegral_kernel_prod_right' (κ := pairK) mF
  rw [palmParameterLaw, lintegral_withDensity_eq_lintegral_mul _ measurable_palm mF2, Measure.volume_eq_prod,
    lintegral_prod _ (measurable_palm.mul mF2).aemeasurable]
  have mR : Measurable fun t : ℝ => ∫⁻ v, ENNReal.ofReal (S03.d t v) * (ENNReal.ofReal (S03.d t (1 - v)) * G (t, (v / t ^ 2, (1 - v) / t ^ 2))) := by
    refine Measurable.lintegral_prod_right' (f := fun p : ℝ × ℝ => ENNReal.ofReal (S03.d p.1 p.2) *
      (ENNReal.ofReal (S03.d p.1 (1 - p.2)) * G (p.1, (p.2 / p.1 ^ 2, (1 - p.2) / p.1 ^ 2)))) ?_
    have m1 : Measurable fun p : ℝ × ℝ => S03.d p.1 p.2 := P189.measurable_d
    have m2 : Measurable fun p : ℝ × ℝ => S03.d p.1 (1 - p.2) := P189.measurable_d.comp (by fun_prop : Measurable fun p : ℝ × ℝ => (p.1, 1 - p.2))
    have m3 : Measurable fun p : ℝ × ℝ => G (p.1, (p.2 / p.1 ^ 2, (1 - p.2) / p.1 ^ 2)) :=
      mG.comp (by fun_prop : Measurable fun p : ℝ × ℝ => (p.1, (p.2 / p.1 ^ 2, (1 - p.2) / p.1 ^ 2)))
    exact m1.ennreal_ofReal.mul (m2.ennreal_ofReal.mul m3)
  have hw : Measurable fun s : ℝ => ENNReal.ofReal (cp * s ^ (-5 : ℤ)) := by fun_prop
  rw [scaleLaw, lintegral_withDensity_eq_lintegral_mul _ hw mR, ← lintegral_indicator hJ]
  refine lintegral_congr fun s => ?_
  by_cases hs : s ∈ J
  · have hs0 : 0 < s := hJ0 hs
    rw [indicator_of_mem hs, Pi.mul_apply, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun v => ?_
    have e1 : ∫⁻ z, J.indicator 1 s * F ((s, v), z) ∂pairK (s, v) = G (s, (v / s ^ 2, (1 - v) / s ^ 2)) := by
      have m4 : Measurable fun z => F ((s, v), z) := hF.comp measurable_prodMk_left
      simp only [G, indicator_of_mem hs, Pi.one_apply, one_mul]
      rw [pairK_base, lintegral_map m4 (measurable_scaleBothAt _), mul_div_cancel₀ _ (by positivity : s ^ 2 ≠ 0)]
    rw [Pi.mul_apply, palm_density_eq hs0]
    simp only
    rw [e1]; ring
  · rw [indicator_of_notMem hs]
    simp [indicator_of_notMem hs]

/-- Both areas are read from the two disks. -/
theorem two_disks {W : (ℝ × ℝ) × (DiskState × DiskState) → ℝ≥0∞} (hW : Measurable W) :
    ∫⁻ x, ∫⁻ y, ∫⁻ e, W ((x, y), e) ∂(ker x).prod (ker y) ∂unitArea ∂unitArea =
      ∫⁻ e₁, ∫⁻ e₂, W ((diskArea e₁, diskArea e₂), (e₁, e₂)) ∂diskLaw 2 1 ∂diskLaw 2 1 := by
  have mA := P170.measurable_diskArea
  have i1 : Measurable fun q : (ℝ × DiskState) × (ℝ × DiskState) => W ((q.1.1, q.2.1), (q.1.2, q.2.2)) :=
    hW.comp ((measurable_fst.fst.prodMk measurable_snd.fst).prodMk (measurable_fst.snd.prodMk measurable_snd.snd))
  have h1 : ∀ e₁ : DiskState, ∫⁻ e₂, W ((diskArea e₁, diskArea e₂), (e₁, e₂)) ∂diskLaw 2 1 =
      ∫⁻ p, W ((diskArea e₁, p.1), (e₁, p.2)) ∂joint 1 := fun e₁ => by
    have m : Measurable fun p : ℝ × DiskState => W ((diskArea e₁, p.1), (e₁, p.2)) := i1.comp (measurable_prodMk_left (x := (diskArea e₁, e₁)))
    rw [joint, lintegral_map m measurable_mark]
  have m2 : Measurable fun q : ℝ × DiskState => ∫⁻ p, W ((q.1, p.1), (q.2, p.2)) ∂joint 1 := Measurable.lintegral_prod_right' i1
  simp_rw [h1]
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ × DiskState → ℝ≥0∞, ∀ q, Φ q = ∫⁻ p, W ((q.1, p.1), (q.2, p.2)) ∂joint 1 := ⟨_, fun _ => rfl⟩
  have mΦ : Measurable Φ := by rw [show Φ = _ from funext hΦ]; exact m2
  have h2 : ∫⁻ e₁, ∫⁻ p, W ((diskArea e₁, p.1), (e₁, p.2)) ∂joint 1 ∂diskLaw 2 1 = ∫⁻ x, ∫⁻ e₁, Φ (x, e₁) ∂ker x ∂unitArea := by
    have e1 := Measure.lintegral_compProd (μ := unitArea) (κ := ker) mΦ
    rw [ker_spec, joint, lintegral_map mΦ measurable_mark] at e1
    rw [← e1]
    exact lintegral_congr fun e₁ => (hΦ (diskArea e₁, e₁)).symm
  rw [h2]
  refine lintegral_congr fun x => ?_
  have h3 : ∀ e₁ : DiskState, Φ (x, e₁) = ∫⁻ y, ∫⁻ e₂, W ((x, y), (e₁, e₂)) ∂ker y ∂unitArea := fun e₁ => by
    have m : Measurable fun p : ℝ × DiskState => W ((x, p.1), (e₁, p.2)) := i1.comp (measurable_prodMk_left (x := (x, e₁)))
    rw [hΦ, ← ker_spec, Measure.lintegral_compProd m]
  simp_rw [h3]
  have m4 : Measurable fun q : (DiskState × ℝ) × DiskState => W ((x, q.1.2), (q.1.1, q.2)) :=
    hW.comp ((measurable_const.prodMk measurable_fst.snd).prodMk (measurable_fst.fst.prodMk measurable_snd))
  have m5 : Measurable fun q : DiskState × ℝ => ∫⁻ e₂, W ((x, q.2), (q.1, e₂)) ∂ker q.2 :=
    Measurable.lintegral_kernel_prod_right' (κ := ker.comap Prod.snd measurable_snd) m4
  rw [lintegral_lintegral_swap (f := fun (e₁ : DiskState) (y : ℝ) => ∫⁻ e₂, W ((x, y), (e₁, e₂)) ∂ker y) m5.aemeasurable]
  refine lintegral_congr fun y => ?_
  exact lintegral_prod _ (hW.comp measurable_prodMk_left).aemeasurable

/-- **The pair law from two independent unit disks.** -/
theorem pair_disks {J : Set ℝ} (hJ : MeasurableSet J) (hJ0 : J ⊆ Ioi 0) (hf : IsFiniteMeasure (scaleLaw J)) {F : QuantumPair → ℝ≥0∞}
    (hF : Measurable F) : ∫⁻ q, J.indicator 1 q.1.1 * F q ∂quantumPairLaw 2 criticalPalmConstant =
      ∫⁻ e₁, ∫⁻ e₂, weight J (diskArea e₁ + diskArea e₂) * ∫⁻ φ, F ((1 / Real.sqrt (diskArea e₁ + diskArea e₂),
          (1 / Real.sqrt (diskArea e₁ + diskArea e₂)) ^ 2 * diskArea e₁),
        scaleBoth ((1 / Real.sqrt (diskArea e₁ + diskArea e₂)) ^ 2) ((e₁, e₂), φ)) ∂phaseLaw ∂diskLaw 2 1 ∂diskLaw 2 1 := by
  rw [pair_integral hJ hJ0 hf hF]
  have mS : Measurable fun q : ((ℝ × ℝ) × (DiskState × DiskState)) × ℝ => 1 / Real.sqrt (q.1.1.1 + q.1.1.2) :=
    (by fun_prop : Measurable fun x : ℝ => 1 / Real.sqrt x).comp (measurable_fst.fst.fst.add measurable_fst.fst.snd)
  have m1 : Measurable fun q : ((ℝ × ℝ) × (DiskState × DiskState)) × ℝ => F ((1 / Real.sqrt (q.1.1.1 + q.1.1.2),
      (1 / Real.sqrt (q.1.1.1 + q.1.1.2)) ^ 2 * q.1.1.1), scaleBoth ((1 / Real.sqrt (q.1.1.1 + q.1.1.2)) ^ 2) (q.1.2, q.2)) :=
    hF.comp ((mS.prodMk ((mS.pow_const 2).mul measurable_fst.fst.fst)).prodMk
      (measurable_scaleBoth.comp ((mS.pow_const 2).prodMk (measurable_fst.snd.prodMk measurable_snd))))
  have m2 : Measurable fun p : (ℝ × ℝ) × (DiskState × DiskState) => weight J (p.1.1 + p.1.2) :=
    (measurable_weight hJ).comp (measurable_fst.fst.add measurable_fst.snd)
  have mW := m2.mul (Measurable.lintegral_prod_right' (ν := phaseLaw) m1)
  refine Eq.trans ?_ (two_disks mW)
  refine lintegral_congr fun x => lintegral_congr fun y => ?_
  simp only [Pi.mul_apply]
  have m3 : Measurable fun q : (DiskState × DiskState) × ℝ => F ((1 / Real.sqrt (x + y), (1 / Real.sqrt (x + y)) ^ 2 * x),
      scaleBoth ((1 / Real.sqrt (x + y)) ^ 2) q) := hF.comp (measurable_const.prodMk (measurable_scaleBothAt _))
  rw [lintegral_const_mul _ (Measurable.lintegral_prod_right' (ν := phaseLaw) m3), baseK_apply, lintegral_prod _ m3.aemeasurable]

end CriticalFK.P494
