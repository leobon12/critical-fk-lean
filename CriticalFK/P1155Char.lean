import CriticalFK.P201Moment
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! P1155: characters of all linear combinations determine set integrals over the
generated sigma-algebra. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal
namespace CriticalFK.P1155

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

theorem cis_meas : Measurable cis := IGBlueprint.Lib.N27_1Fin.cis_cont.measurable

theorem cis_add (a b : ℝ) : cis (a + b) = cis a * cis b := by
  unfold cis; rw [← Complex.exp_add]; push_cast; ring_nf

theorem cis_neg (a : ℝ) : cis (-a) = (starRingEnd ℂ) (cis a) := by
  unfold cis; rw [← Complex.exp_conj]; simp

theorem cis_norm (a : ℝ) : ‖cis a‖ = 1 := IGBlueprint.Lib.N27_1Fin.norm_cis_one a

theorem cis_int [IsFiniteMeasure P] {Y : Ω → ℝ} (hY : Measurable Y) : Integrable (fun ω => cis (Y ω)) P :=
  Integrable.of_bound (cis_meas.comp hY).aestronglyMeasurable 1 (ae_of_all _ fun _ => (cis_norm _).le)

theorem mul_cis_int {Z : Ω → ℂ} (hZ : Integrable Z P) {Y : Ω → ℝ} (hY : Measurable Y) :
    Integrable (fun ω => Z ω * cis (Y ω)) P := by
  refine (hZ.bdd_mul (c := 1) (cis_meas.comp hY).aestronglyMeasurable
    (ae_of_all _ fun _ => (cis_norm _).le)).congr (ae_of_all _ fun ω => mul_comm _ _)

/-- Two finite measures with the same characters of all combinations agree on the generated sets. -/
theorem meas_ext {ι : Type} {Y : ι → Ω → ℝ} (hY : ∀ i, Measurable (Y i))
    (hs : ∀ (s : Finset ι) (t : ι → ℝ), ∃ j, ∀ ω, Y j ω = ∑ i ∈ s, t i * Y i ω)
    {μ ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ j, ∫ ω, cis (Y j ω) ∂μ = ∫ ω, cis (Y j ω) ∂ν) {B : Set Ω}
    (hB : MeasurableSet[⨆ i, MeasurableSpace.comap (Y i) inferInstance] B) : μ B = ν B := by
  classical
  let J : Ω → ι → ℝ := fun ω i => Y i ω
  have hJ : Measurable J := measurable_pi_iff.2 hY
  have hfin : ∀ (μ : Measure Ω) (s : Finset ι),
      (μ.map J).map s.restrict = μ.map (fun ω (i : s) => Y i ω) := fun μ s =>
    Measure.map_map (Finset.measurable_restrict s) hJ
  have e : μ.map J = ν.map J := by
    refine IsProjectiveLimit.unique (P := fun s : Finset ι => μ.map (fun ω (i : s) => Y i ω))
      (fun s => hfin μ s) fun s => (hfin ν s).trans ?_
    have hm : Measurable fun ω (i : s) => Y i ω := measurable_pi_iff.2 fun i => hY i
    symm
    refine Measure.ext_of_charFunDual (funext fun L => ?_)
    let t : ι → ℝ := fun i => if h : i ∈ s then L (Pi.single ⟨i, h⟩ 1) else 0
    obtain ⟨j, hj⟩ := hs s t
    have hL : ∀ ω, L (fun i : s => Y i ω) = Y j ω := fun ω => by
      rw [hj, ← Finset.sum_attach]
      conv_lhs => rw [← Finset.univ_sum_single (fun i : s => Y i ω)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : (Pi.single i (Y i ω) : s → ℝ) = Y i ω • Pi.single i 1 := by
        rw [← Pi.single_smul]; simp
      rw [h1, map_smul, smul_eq_mul, mul_comm]
      simp [t]
    have h2 : ∀ μ : Measure Ω, charFunDual (μ.map fun ω (i : s) => Y i ω) L = ∫ ω, cis (Y j ω) ∂μ := by
      intro μ
      rw [charFunDual_apply, integral_map hm.aemeasurable
        (Continuous.aestronglyMeasurable (by fun_prop))]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      show Complex.exp (L (fun i : s => Y i ω) * Complex.I) = cis (Y j ω)
      rw [hL]; rfl
    rw [h2, h2, h j]
  have hc : (⨆ i, MeasurableSpace.comap (Y i) inferInstance) = MeasurableSpace.comap J inferInstance := by
    show _ = MeasurableSpace.comap J (⨆ i, MeasurableSpace.comap (fun b => b i) inferInstance)
    rw [MeasurableSpace.comap_iSup]
    refine iSup_congr fun i => ?_
    rw [MeasurableSpace.comap_comp]; rfl
  rw [hc] at hB
  obtain ⟨S, hS, rfl⟩ := hB
  rw [← Measure.map_apply hJ hS, e, Measure.map_apply hJ hS]

theorem kill_real {ι : Type} {Y : ι → Ω → ℝ} (hY : ∀ i, Measurable (Y i))
    (hs : ∀ (s : Finset ι) (t : ι → ℝ), ∃ j, ∀ ω, Y j ω = ∑ i ∈ s, t i * Y i ω)
    {Z : Ω → ℝ} (hZ : Integrable Z P) (h : ∀ j, ∫ ω, (Z ω : ℂ) * cis (Y j ω) ∂P = 0) {B : Set Ω}
    (hB : MeasurableSet[⨆ i, MeasurableSpace.comap (Y i) inferInstance] B) : ∫ ω in B, Z ω ∂P = 0 := by
  have hBm : MeasurableSet B := (iSup_le fun i => (hY i).comap_le) B hB
  -- the positive and the negative part as measures
  have part : ∀ Z : Ω → ℝ, Integrable Z P →
      IsFiniteMeasure (P.withDensity fun ω => ENNReal.ofReal (Z ω)) ∧
      (∀ j, ∫ ω, cis (Y j ω) ∂(P.withDensity fun ω => ENNReal.ofReal (Z ω)) =
        ∫ ω, ((max (Z ω) 0 : ℝ) : ℂ) * cis (Y j ω) ∂P) ∧
      (P.withDensity fun ω => ENNReal.ofReal (Z ω)) B = ENNReal.ofReal (∫ ω in B, max (Z ω) 0 ∂P) := by
    intro Z hZ
    refine ⟨isFiniteMeasure_withDensity_ofReal hZ.2, fun j => ?_, ?_⟩
    · rw [integral_withDensity_eq_integral_toReal_smul₀ hZ.aestronglyMeasurable.aemeasurable.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      show (ENNReal.ofReal (Z ω)).toReal • cis (Y j ω) = _
      rw [ENNReal.toReal_ofReal', Complex.real_smul]
    · rw [withDensity_apply _ hBm, ofReal_integral_eq_lintegral_ofReal hZ.pos_part.integrableOn
        (ae_of_all _ fun _ => le_max_right _ _)]
      refine lintegral_congr fun ω => ?_
      rw [ENNReal.ofReal_max]; simp
  obtain ⟨f1, c1, b1⟩ := part Z hZ
  obtain ⟨f2, c2, b2⟩ := part (fun ω => -Z ω) hZ.neg
  have hsplit : ∀ ω, Z ω = max (Z ω) 0 - max (-Z ω) 0 := fun ω => by
    rcases le_total 0 (Z ω) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have p1 : Integrable (fun ω => max (Z ω) 0) P := hZ.pos_part
  have p2 : Integrable (fun ω => max (-Z ω) 0) P := hZ.neg_part
  have q1 : ∀ j, Integrable (fun ω => ((max (Z ω) 0 : ℝ) : ℂ) * cis (Y j ω)) P :=
    fun j => mul_cis_int p1.ofReal (hY j)
  have q2 : ∀ j, Integrable (fun ω => ((max (-Z ω) 0 : ℝ) : ℂ) * cis (Y j ω)) P :=
    fun j => mul_cis_int p2.ofReal (hY j)
  have e := meas_ext hY hs (μ := P.withDensity fun ω => ENNReal.ofReal (Z ω))
    (ν := P.withDensity fun ω => ENNReal.ofReal (-Z ω)) (fun j => by
      rw [c1, c2, ← sub_eq_zero, ← integral_sub (q1 j) (q2 j), ← h j]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      show ((max (Z ω) 0 : ℝ) : ℂ) * cis (Y j ω) - ((max (-Z ω) 0 : ℝ) : ℂ) * cis (Y j ω) = Z ω * cis (Y j ω)
      rw [← sub_mul, ← Complex.ofReal_sub, ← hsplit]) hB
  have n1 : 0 ≤ ∫ ω in B, max (Z ω) 0 ∂P := integral_nonneg fun _ => le_max_right _ _
  have n2 : 0 ≤ ∫ ω in B, max (-Z ω) 0 ∂P := integral_nonneg fun _ => le_max_right _ _
  rw [b1, b2, ENNReal.ofReal_eq_ofReal_iff n1 n2] at e
  have e3 : ∫ ω in B, Z ω ∂P = (∫ ω in B, max (Z ω) 0 ∂P) - ∫ ω in B, max (-Z ω) 0 ∂P := by
    rw [← integral_sub p1.integrableOn p2.integrableOn]
    exact integral_congr_ae (ae_of_all _ hsplit)
  rw [e3, e, sub_self]

/-- **Characters determine set integrals.** -/
theorem kill {ι : Type} {Y : ι → Ω → ℝ} (hY : ∀ i, Measurable (Y i))
    (hs : ∀ (s : Finset ι) (t : ι → ℝ), ∃ j, ∀ ω, Y j ω = ∑ i ∈ s, t i * Y i ω)
    {Z : Ω → ℂ} (hZ : Integrable Z P) (h : ∀ j, ∫ ω, Z ω * cis (Y j ω) ∂P = 0) {B : Set Ω}
    (hB : MeasurableSet[⨆ i, MeasurableSpace.comap (Y i) inferInstance] B) : ∫ ω in B, Z ω ∂P = 0 := by
  have hbar : ∀ j, ∫ ω, (starRingEnd ℂ) (Z ω) * cis (Y j ω) ∂P = 0 := fun j => by
    obtain ⟨k, hk⟩ := hs {j} fun _ => -1
    have hk' : ∀ ω, Y k ω = -Y j ω := fun ω => by rw [hk]; simp
    have h1 := congrArg (starRingEnd ℂ) (h k)
    rw [← integral_conj, map_zero] at h1
    rw [← h1]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    show _ = (starRingEnd ℂ) (Z ω * cis (Y k ω))
    rw [hk', cis_neg, map_mul, Complex.conj_conj]
  have hZ' : Integrable (fun ω => (starRingEnd ℂ) (Z ω)) P :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hZ
  have hre : ∀ j, ∫ ω, (((Z ω).re : ℝ) : ℂ) * cis (Y j ω) ∂P = 0 := fun j => by
    have h1 : ∫ ω, (((Z ω).re : ℝ) : ℂ) * cis (Y j ω) ∂P =
        2⁻¹ * ((∫ ω, Z ω * cis (Y j ω) ∂P) + ∫ ω, (starRingEnd ℂ) (Z ω) * cis (Y j ω) ∂P) := by
      rw [← integral_add (mul_cis_int hZ (hY j)) (mul_cis_int hZ' (hY j)), ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      show (((Z ω).re : ℝ) : ℂ) * _ = 2⁻¹ * (Z ω * _ + (starRingEnd ℂ) (Z ω) * _)
      rw [Complex.re_eq_add_conj]; ring
    rw [h1, h, hbar]; simp
  have him : ∀ j, ∫ ω, (((Z ω).im : ℝ) : ℂ) * cis (Y j ω) ∂P = 0 := fun j => by
    have h1 : ∫ ω, (((Z ω).im : ℝ) : ℂ) * cis (Y j ω) ∂P =
        (2 * Complex.I)⁻¹ * ((∫ ω, Z ω * cis (Y j ω) ∂P) - ∫ ω, (starRingEnd ℂ) (Z ω) * cis (Y j ω) ∂P) := by
      rw [← integral_sub (mul_cis_int hZ (hY j)) (mul_cis_int hZ' (hY j)), ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      show (((Z ω).im : ℝ) : ℂ) * _ = (2 * Complex.I)⁻¹ * (Z ω * _ - (starRingEnd ℂ) (Z ω) * _)
      rw [Complex.im_eq_sub_conj, div_eq_mul_inv]; ring
    rw [h1, h, hbar]; simp
  have r1 := kill_real hY hs hZ.re hre hB
  have r2 := kill_real hY hs hZ.im him hB
  have := integral_re_add_im (𝕜 := ℂ) (hZ.integrableOn (s := B))
  rw [← this]
  change ((∫ ω in B, (Z ω).re ∂P : ℝ) : ℂ) + ((∫ ω in B, (Z ω).im ∂P : ℝ) : ℂ) * Complex.I = 0
  change ∫ ω in B, (Z ω).re ∂P = 0 at r1
  change ∫ ω in B, (Z ω).im ∂P = 0 at r2
  rw [r1, r2]; simp

/-- **Bounded recorded factors may be inserted.** -/
theorem pull [IsFiniteMeasure P] {𝒮 : MeasurableSpace Ω} (h𝒮 : 𝒮 ≤ mΩ) {Z : Ω → ℂ} (hZ : Integrable Z P)
    (h : ∀ B, MeasurableSet[𝒮] B → ∫ ω in B, Z ω ∂P = 0) {Y : Ω → ℂ} (hY : StronglyMeasurable[𝒮] Y)
    (hb : ∀ ω, ‖Y ω‖ ≤ 1) : ∫ ω, Y ω * Z ω ∂P = 0 := by
  have h0 : P[Z | 𝒮] =ᵐ[P] fun _ => (0 : ℂ) := by
    symm
    refine ae_eq_condExp_of_forall_setIntegral_eq h𝒮 hZ (fun _ _ _ => integrableOn_zero)
      (fun s hs _ => ?_) aestronglyMeasurable_const
    rw [h s hs]; simp
  have hi : Integrable (fun ω => Y ω * Z ω) P :=
    hZ.bdd_mul (c := 1) (hY.mono h𝒮).aestronglyMeasurable (ae_of_all _ hb)
  have h1 := condExp_bilin_of_stronglyMeasurable_left (μ := P) (ContinuousLinearMap.mul ℝ ℂ) hY hi hZ
  rw [← integral_condExp h𝒮]
  refine (integral_congr_ae (h1.trans ?_)).trans (integral_zero _ _)
  filter_upwards [h0] with ω hω
  show Y ω * _ = 0
  rw [hω, mul_zero]

end CriticalFK.P1155
