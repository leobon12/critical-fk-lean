import CriticalFK.P205Shift
import CriticalFK.P205Pair
import CriticalFK.P200Field

/-! U6.1e: the bounded density of a constant-data field on a compact collar. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal

namespace CriticalFK.P205
open S10 IGBlueprint.Lib LQGMetric LQGMetric.MarkovZB QuantumZipper QuantumZipper.K3 InteractingSLE.GFF

variable {U V : Window}

theorem mass_asTest (h : V ≤ U) (φ : Test V) : mass (asTest U φ) = mass φ :=
  integral_congr_ae (.of_forall fun z => N4_7.asTest_apply h φ z)

/-- The class on `V` of a field of `U` plus the constant `c`. -/
def readShift (U V : Window) (c : ℝ) (g : Fld U) : LocalAuxiliaryField V :=
  reduceField commonPeriod (restrictField V (shift g c))

theorem measurable_readShift (h : V ≤ U) (c : ℝ) : Measurable (readShift U V c) :=
  (N21_2Fin.measurable_reduce _).comp ((N25_2.measurable_restrictField h).comp
    (N25_2.measurable_shiftMap.comp (measurable_id.prodMk measurable_const)))

theorem readShift_period (h : V ≤ U) (c : ℝ) (j : ℤ) (g : Fld U) :
    readShift U V (c + j * commonPeriod) g = readShift U V c g := by
  have e : restrictField V (shift g (c + j * commonPeriod)) =
      shift (restrictField V (shift g c)) (j * commonPeriod) := N25_2Pin.fld_ext fun φ => by
    rw [N4_7.restrictField_apply h, N25_2Pin.shift_apply, N25_2Pin.shift_apply,
      N4_7.restrictField_apply h, N25_2Pin.shift_apply, mass_asTest h]
    ring
  unfold readShift
  rw [e, N28_4Fin.reduce_shift_int]

theorem gffLaw_const (hU : ZBAdmissible U) (c : ℝ) {A : Set (Fld U)} (hA : MeasurableSet A) :
    gffLaw U (fun _ => c) A = gffLaw U (fun _ => 0) ((fun g => shift g c) ⁻¹' A) := by
  have hc : LocallyIntegrableOn (fun _ : ℂ => c) (points U) :=
    continuousOn_const.locallyIntegrableOn U.isOpen.measurableSet
  have h := N25_2.isZeroBoundaryGFF_gffLaw hU hc
  have hs : Measurable fun g : Fld U => shift g c :=
    N25_2.measurable_shiftMap.comp (measurable_id.prodMk measurable_const)
  rw [← N25_2.map_eq_gffLaw_zero hU h, Measure.map_apply h.measurable (hs hA)]
  congr 1
  ext g
  simp [shift]

/-- Fields which on `V` are a compactly supported function of energy at most `n ^ 2`. -/
def Tame (U V : Window) (n : ℕ) : Set PlaneField :=
  {y | ∃ θ : zsSub (U : Set ℂ), ‖gradLin U θ‖ ≤ n ∧
    ∀ φ : Test V, y (asTest ⊤ φ) = ∫ z, θ.1 z * φ z}

theorem harmonic_tame (hc : IsCompact (closure (points V))) (hVU : closure (points V) ⊆ points U)
    {y : PlaneField} (hy : HarmonicDist y (points U)) : ∃ n, y ∈ Tame U V n := by
  obtain ⟨g, hg, hr⟩ := hy
  obtain ⟨f, hf, he⟩ := N25_2.exists_cutoff hc hVU hg
  obtain ⟨n, hn⟩ := exists_nat_ge ‖gradLin U ⟨f, hf⟩‖
  refine ⟨n, ⟨f, hf⟩, hn, fun φ => ?_⟩
  have h1 (z : ℂ) : asTest ⊤ φ z = φ z := N4_7.asTest_apply le_top φ z
  have h2 : (asTest ⊤ φ : ℂ → ℝ) = φ := funext h1
  rw [hr _ (by rw [h2]; exact φ.tsupport_subset.trans (subset_closure.trans hVU))]
  refine integral_congr_ae (.of_forall fun z => ?_)
  show g z * asTest ⊤ φ z = f z * φ z
  rw [h1]
  by_cases hz : z ∈ points V
  · rw [he z hz]
  · rw [image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h), mul_zero, mul_zero]

theorem asTest_asTest (h : V ≤ U) (φ : Test V) : asTest ⊤ (asTest U φ) = asTest ⊤ φ :=
  DFunLike.ext _ _ fun z => by
    rw [N4_7.asTest_apply le_top, N4_7.asTest_apply h, N4_7.asTest_apply le_top]

/-- The fibre estimate. -/
theorem fibre_bound (hU : ZBAdmissible U) (hne : (points U).Nonempty) (hle : V ≤ U)
    {κ : zsSub (U : Set ℂ)} (hκ : ∀ z ∈ points V, κ.1 z = 1) {n : ℕ} {y : PlaneField}
    (hy : y ∈ Tame U V n) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ commonPeriod)
    {μ : Measure PlaneField} (hμ : μ.map (restrictField U) = gffLaw U fun _ => 0)
    {S : Set (LocalAuxiliaryField V)} (hS : MeasurableSet S) :
    ENNReal.ofReal (2 * Real.exp (-((n + commonPeriod * ‖gradLin U κ‖) ^ 2 / 2))) *
        gffLaw U (fun _ => 0) (readShift U V c ⁻¹' S) ≤
      μ {x | localField V (reduceField commonPeriod (x + y)) ∈ S} +
        μ {x | localField V (reduceField commonPeriod (shift (x - y) (2 * c))) ∈ S} := by
  obtain ⟨θ, hθ, hr⟩ := hy
  set f : zsSub (U : Set ℂ) := θ - c • κ with hf
  have hQ := (N25_2.isZeroBoundaryGFF_gffLaw_zero hU).process
  have hA := measurable_readShift hle c hS
  have hres : Measurable (restrictField (U := ⊤) U) := N25_2.measurable_restrictField le_top
  have hE : dirichletEnergyOn (points U) f.1 ≤
      (n + commonPeriod * ‖gradLin U κ‖) ^ 2 := by
    have h1 : ‖gradLin U f‖ ^ 2 = dirichletEnergyOn (points U) f.1 :=
      norm_gradFeat_sq ((isDNSpace_zeroSpace _).smooth f f.2) ((isDNSpace_zeroSpace _).energy f f.2)
    rw [← h1]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [hf, map_sub, map_smul]
    refine (norm_sub_le _ _).trans (add_le_add hθ ?_)
    rw [norm_smul, Real.norm_of_nonneg hc0]
    exact mul_le_mul_of_nonneg_right hc1 (norm_nonneg _)
  have hfi (φ : Test V) : ∫ z, f.1 z * asTest U φ z = (∫ z, θ.1 z * φ z) - c * mass φ := by
    have i1 : Integrable fun z => θ.1 z * φ z :=
      (θ.2.1.continuous.mul φ.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
    have i2 : Integrable fun z => c * φ z :=
      (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).const_mul _
    unfold mass
    rw [← integral_const_mul, ← integral_sub i1 i2]
    refine integral_congr_ae (.of_forall fun z => ?_)
    show (θ.1 z - c * κ.1 z) * asTest U φ z = _
    rw [N4_7.asTest_apply hle]
    by_cases hz : z ∈ points V
    · rw [hκ z hz]; ring
    · simp [image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h)]
  have hreg (ψ : Test U) : regular U f.1 ψ = ∫ z, f.1 z * ψ z :=
    N25_2.regular_apply (f.2.1.continuous.locallyIntegrable.locallyIntegrableOn _) ψ
  have hpart (x : PlaneField) :
      localField V (reduceField commonPeriod x) = reduceField commonPeriod (restrictField V x) :=
    N43_3Fin.Mir.part_red commonPeriod_pos x V
  have e1 : {x | localField V (reduceField commonPeriod (x + y)) ∈ S} =
      restrictField U ⁻¹' ((· + regular U f.1) ⁻¹' (readShift U V c ⁻¹' S)) := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, hpart]
    have : restrictField V (x + y) = restrictField V (shift (restrictField U x + regular U f.1) c) :=
      N25_2Pin.fld_ext fun φ => by
        rw [N4_7.restrictField_apply le_top, N4_7.restrictField_apply hle, N25_2Pin.shift_apply]
        show x (asTest ⊤ φ) + y (asTest ⊤ φ) =
          restrictField U x (asTest U φ) + regular U f.1 (asTest U φ) + _
        rw [N4_7.restrictField_apply le_top, asTest_asTest hle, hreg, hfi, hr, mass_asTest hle]
        ring
    rw [this]
    rfl
  have e2 : {x | localField V (reduceField commonPeriod (shift (x - y) (2 * c))) ∈ S} =
      restrictField U ⁻¹' ((· - regular U f.1) ⁻¹' (readShift U V c ⁻¹' S)) := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, hpart]
    have : restrictField V (shift (x - y) (2 * c)) =
        restrictField V (shift (restrictField U x - regular U f.1) c) :=
      N25_2Pin.fld_ext fun φ => by
        rw [N4_7.restrictField_apply le_top, N4_7.restrictField_apply hle, N25_2Pin.shift_apply,
          N25_2Pin.shift_apply, mass_asTest le_top, mass_asTest hle]
        show x (asTest ⊤ φ) - y (asTest ⊤ φ) + _ =
          restrictField U x (asTest U φ) - regular U f.1 (asTest U φ) + _
        rw [N4_7.restrictField_apply le_top, asTest_asTest hle, hreg, hfi, hr]
        ring
    rw [this]
    rfl
  have m1 : Measurable fun g : Fld U => g + regular U f.1 := N25_2.measurable_add_fld _
  have m2 : Measurable fun g : Fld U => g - regular U f.1 := N25_2.measurable_sub_fld _
  rw [e1, e2, ← Measure.map_apply hres (m1 hA), ← Measure.map_apply hres (m2 hA), hμ]
  refine le_trans ?_ (symmetric_shift hU hne hQ f hA)
  gcongr

theorem unit_law (hU : ZBAdmissible U) (hle : V ≤ U) (c : ℝ) :
    IsProbabilityMeasure ((gffLaw U (fun _ => c)).map
      (fun h => reduceField commonPeriod (restrictField V h))) := by
  have := N25_2.isProbabilityMeasure_gffLaw hU
    (continuousOn_const.locallyIntegrableOn U.isOpen.measurableSet (f := fun _ : ℂ => c))
  exact (Measure.isProbabilityMeasure_map_iff ((N21_2Fin.measurable_reduce _).comp
    (N25_2.measurable_restrictField hle)).aemeasurable).2 inferInstance

theorem U6_1e_of : CriticalFK.S10.U6_1e := by
  intro U V V' hU hcV' hV'U hVV'
  have hcl : closure (points V) ⊆ points U := hVV'.trans (subset_closure.trans hV'U)
  have hle : V ≤ U := fun z hz => hcl (subset_closure hz)
  have hcV : IsCompact (closure (points V)) :=
    hcV'.of_isClosed_subset isClosed_closure (hVV'.trans subset_closure)
  have hloc := P200.Aux.measurable_part V
  have hP2 : IsProbabilityMeasure (auxiliaryLaw.map (localField V)) :=
    (Measure.isProbabilityMeasure_map_iff hloc.aemeasurable).2 inferInstance
  have hred : Measurable fun h : Fld U => reduceField commonPeriod (restrictField V h) :=
    (N21_2Fin.measurable_reduce _).comp (N25_2.measurable_restrictField hle)
  rcases (points V).eq_empty_or_nonempty with hVe | hVn
  · refine ⟨1, ENNReal.one_lt_top, fun c => ?_⟩
    have := unit_law (V := V) hU hle c
    refine density_of_le fun S _ => ?_
    have hsub (a b : LocalAuxiliaryField V) : a = b := by
      induction a using Quot.ind with | mk a =>
      induction b using Quot.ind with | mk b =>
      congr 1
      refine N25_2Pin.fld_ext fun φ => ?_
      have : φ = 0 := DFunLike.ext _ _ fun z => image_eq_zero_of_notMem_tsupport fun h => by
        have := φ.tsupport_subset h
        exact (hVe ▸ this : z ∈ (∅ : Set ℂ))
      rw [this, map_zero, map_zero]
    rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp
    · rw [show S = univ from eq_univ_of_forall fun b => hsub a b ▸ ha, measure_univ, measure_univ,
        mul_one]
  have hne : (points U).Nonempty := hVn.mono fun z hz => hle hz
  obtain ⟨X, Y, hX, hY, hZ, hXY, hYh, hlaw⟩ := exists_split hU
  obtain ⟨κf, hκ, hκ1⟩ := N25_2.exists_cutoff hcV hcl (g := fun _ => 1)
    (InnerProductSpace.harmonicOnNhd_const 1)
  set κ : zsSub (U : Set ℂ) := ⟨κf, hκ⟩
  set μX := auxiliaryLaw.map X
  set μY := auxiliaryLaw.map Y
  have : IsProbabilityMeasure μX := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure μY := (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 inferInstance
  have hprod : auxiliaryLaw.map (fun J => (X J, Y J)) = μX.prod μY :=
    (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).1 hXY
  -- a tame class of positive outer measure
  obtain ⟨n, hn⟩ : ∃ n, auxiliaryLaw (Y ⁻¹' Tame U V n) ≠ 0 := by
    by_contra h0
    push Not at h0
    have h1 : auxiliaryLaw (⋃ n, Y ⁻¹' Tame U V n) = 0 := measure_iUnion_null h0
    have h2 : auxiliaryLaw (⋃ n, Y ⁻¹' Tame U V n)ᶜ = 0 := by
      filter_upwards [hYh] with J hJ
      obtain ⟨n, hn⟩ := harmonic_tame hcV hcl hJ
      exact mem_iUnion.2 ⟨n, hn⟩
    have h3 := measure_union_le (μ := auxiliaryLaw) (⋃ n, Y ⁻¹' Tame U V n)
      (⋃ n, Y ⁻¹' Tame U V n)ᶜ
    rw [union_compl_self, measure_univ, h1, h2, add_zero] at h3
    exact absurd h3 (by norm_num)
  set p := auxiliaryLaw (Y ⁻¹' Tame U V n)
  set t := ENNReal.ofReal
    (2 * Real.exp (-((n + commonPeriod * ‖gradLin U κ‖) ^ 2 / 2)))
  have ht : t ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have htt : t ≠ ∞ := ENNReal.ofReal_ne_top
  have hp1 : p ≠ ∞ := measure_ne_top _ _
  refine ⟨(t * p)⁻¹ * 2, ENNReal.mul_lt_top (ENNReal.inv_lt_top.2
    (pos_iff_ne_zero.2 (mul_ne_zero ht hn))) (by norm_num), fun c₀ => ?_⟩
  have := unit_law (V := V) hU hle c₀
  refine density_of_le fun S hS => ?_
  -- reduce the constant modulo the period
  have hr := commonPeriod_pos
  set c := c₀ - ⌊c₀ / commonPeriod⌋ * commonPeriod
  have hc0 : 0 ≤ c := by
    have := Int.floor_le (c₀ / commonPeriod)
    rw [le_div_iff₀ hr] at this
    exact sub_nonneg.2 this
  have hc1 : c ≤ commonPeriod := by
    have := (Int.lt_floor_add_one (c₀ / commonPeriod)).le
    rw [div_le_iff₀ hr] at this
    show c₀ - _ ≤ _
    linarith
  have hν : ((gffLaw U (fun _ => c₀)).map
      (fun h => reduceField commonPeriod (restrictField V h))) S =
      gffLaw U (fun _ => 0) (readShift U V c ⁻¹' S) := by
    rw [Measure.map_apply hred hS, gffLaw_const hU c₀ (hred hS)]
    congr 1
    ext g
    have h1 := readShift_period hle c ⌊c₀ / commonPeriod⌋ g
    rw [show c + ⌊c₀ / commonPeriod⌋ * commonPeriod = c₀ by ring] at h1
    simp only [mem_preimage, ← h1]
    rfl
  rw [hν, Measure.map_apply hloc hS]
  set q := gffLaw U (fun _ => 0) (readShift U V c ⁻¹' S)
  have hrest : μX.map (restrictField U) = gffLaw U fun _ => 0 := by
    have h1 := hZ.isZeroBoundaryGFF_restrictDist le_top
    have h2 : (fun J => restrictDist U (X J)) = restrictField U ∘ X :=
      funext fun J => (N25_2.restrictField_eq le_top _).symm
    rw [h2] at h1
    rw [Measure.map_map (N25_2.measurable_restrictField le_top) hX]
    exact N25_2.map_eq_gffLaw_zero hU h1
  -- the two readings
  let F₁ : PlaneField × PlaneField → AuxiliaryField := fun z => reduceField commonPeriod (z.1 + z.2)
  let F₂ : PlaneField × PlaneField → AuxiliaryField := fun z =>
    reduceField commonPeriod (shift (z.1 - z.2) (2 * c))
  have hF₁ : Measurable F₁ := (N21_2.measurable_reduce _).comp
    (measurable_add_plane measurable_fst measurable_snd)
  have hF₂ : Measurable F₂ := (N21_2.measurable_reduce _).comp
    ((measurable_shift_plane _).comp (measurable_sub_plane measurable_fst measurable_snd))
  have hB := hloc hS
  have hpush {F : PlaneField × PlaneField → AuxiliaryField} (hF : Measurable F)
      (hl : auxiliaryLaw.map (fun J => F (X J, Y J)) = auxiliaryLaw) :
      auxiliaryLaw (localField V ⁻¹' S) = μX.prod μY (F ⁻¹' (localField V ⁻¹' S)) := by
    rw [← hprod, Measure.map_apply (hX.prodMk hY) (hF hB)]
    refine (congrArg (fun μ => μ (localField V ⁻¹' S)) hl).symm.trans ?_
    exact Measure.map_apply (hF.comp (hX.prodMk hY)) hB
  have g1 := hpush hF₁ hlaw
  have g2 := hpush hF₂ (N21_2.isWPField_unique hr (reflected_law hX hY hXY
    (fun φ => hZ.gaussian.hasGaussianLaw_eval φ) hZ.centered hr (hlaw.symm ▸ auxiliaryLaw_spec) c)
    auxiliaryLaw_spec)
  have m1 := measurable_measure_prodMk_right (μ := μX) (hF₁ hB)
  have m2 := measurable_measure_prodMk_right (μ := μX) (hF₂ hB)
  have h2 : 2 * auxiliaryLaw (localField V ⁻¹' S) = ∫⁻ y,
      (μX ((fun x => (x, y)) ⁻¹' (F₁ ⁻¹' (localField V ⁻¹' S))) +
        μX ((fun x => (x, y)) ⁻¹' (F₂ ⁻¹' (localField V ⁻¹' S)))) ∂μY := by
    rw [two_mul, lintegral_add_left m1, ← Measure.prod_apply_symm (hF₁ hB),
      ← Measure.prod_apply_symm (hF₂ hB), ← g1, ← g2]
  have h3 : t * q * p ≤ 2 * auxiliaryLaw (localField V ⁻¹' S) := by
    rw [h2]
    refine le_trans ?_ (mul_meas_ge_le_lintegral (m1.add m2) (t * q))
    refine mul_le_mul_right ?_ (t * q)
    rw [Measure.map_apply hY (measurableSet_le measurable_const (m1.add m2))]
    exact measure_mono fun J hJ => fibre_bound hU hne hle hκ1 hJ hc0 hc1 hrest hS
  calc q = (t * p)⁻¹ * (t * q * p) := by
        rw [show t * q * p = t * p * q by ring, ← mul_assoc,
          ENNReal.inv_mul_cancel (mul_ne_zero ht hn) (ENNReal.mul_ne_top htt hp1), one_mul]
    _ ≤ (t * p)⁻¹ * (2 * auxiliaryLaw (localField V ⁻¹' S)) := by gcongr
    _ = _ := by rw [mul_assoc]

end CriticalFK.P205

#print axioms CriticalFK.P205.U6_1e_of
