import CriticalFK.P1308Plan
import CriticalFK.P1155
import CriticalFK.P1150Reduce

/-! P1324: `CriticalFK.P1308.Gap2`. On an avoidance event the field has the zero boundary law in
every Laplacian direction supported in the stable window, for all tests of the ambient window.
First for the tests `lap U u + b`, then for all tests by density in the Green seminorm. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint LQGMetric
open IGBlueprint.Lib.N37_4Fin (lapT lapT_apply lapT_eq zsT green_lap)
open IGBlueprint.Lib.N26_1Fin
open scoped Classical ENNReal RealInnerProductSpace
namespace CriticalFK.P1324
open S10 P801 P1171 P1308 P1155

variable {U : Window}

/-! ### The Green form -/

theorem green_lap_left (hU : ZBAdmissible U) (θ ψ : Test U) :
    greenCov (points U) (lap U θ) ψ = ∫ z, ψ z * θ z := by
  have h1 := greenCov_lap hU le_rfl (θ := θ) (zsT θ).2 ψ
  have h2 : (⇑(lap U θ) : ℂ → ℝ) = negLap θ := by
    show (⇑(lapT U θ) : ℂ → ℝ) = _
    rw [lapT_eq]; exact coe_cmTestOn (zsT θ)
  rw [h2, h1]
  exact integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)

theorem green_lap_self (hU : ZBAdmissible U) (θ : Test U) :
    greenCov (points U) (lap U θ) (lap U θ) = gradEnergy θ := by
  show greenCov (points U) (lapT U θ) (lapT U θ) = _
  rw [lapT_eq, energy_eq_cov hU (zsT θ)]
  exact (LQGMetric.MarkovZB.gradEnergy_eq_dirichletEnergyOn U (zsT θ).2).symm

theorem energy_shift (hU : ZBAdmissible U) (θ u : Test U) (a : ℝ) :
    gradEnergy (u + a • θ : Test U) =
      gradEnergy u + 2 * a * (∫ z, lap U u z * θ z) + a ^ 2 * gradEnergy θ := by
  have h := greenCov_quad hU le_rfl a (lap U θ) (lap U u)
  have e : a • lap U θ + lap U u = lap U (u + a • θ) := by
    rw [map_add, map_smul, add_comm]
  rw [e, green_lap_self hU, green_lap_self hU, green_lap_self hU, green_lap_left hU] at h
  rw [h]; ring

theorem pair_le (hU : ZBAdmissible U) (θ ψ : Test U) :
    |∫ z, ψ z * θ z| ≤ Real.sqrt (gradEnergy θ) * Real.sqrt (greenCov (points U) ψ ψ) := by
  rw [← green_lap_left hU, ← green_lap_self hU, greenCov_eq hU le_rfl, greenCov_eq hU le_rfl,
    greenCov_eq hU le_rfl, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  exact abs_real_inner_le_norm _ _

theorem mass_lap (u : Test U) : ∫ z, lap U u z = 0 := by
  have h := lap_harm (D := U) (v := fun _ => 1)
    (InnerProductSpace.harmonicOnNhd_const (s := points U) (1 : ℝ)) u
  simpa using h

/-! ### The centred field -/

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {c : ℝ} {h : Ω → Fld U}

omit [IsProbabilityMeasure P] in
theorem cen_mem (hU : ZBAdmissible U) (hh : Measurable h)
    (hl : P.map h = gffLaw U fun _ => c) (φ : Test U) :
    MemLp (fun ω => cen c φ (h ω)) 2 P ∧
      ∫ ω, cen c φ (h ω) ^ 2 ∂P = greenCov (points U) φ φ := by
  have hG := Lib.N25_2.isZeroBoundaryGFF_gffLaw hU (m := fun _ => c) (locallyIntegrableOn_const _)
  have hp := Lib.N25_2.isProbabilityMeasure_gffLaw hU (m := fun _ => c) (locallyIntegrableOn_const _)
  have e : ∀ T : Fld U, (T - regular U fun _ => c) φ = cen c φ T := fun T => by
    show T φ - regular U (fun _ => c) φ = _
    rw [Lib.N25_2.regular_apply (locallyIntegrableOn_const _) φ, integral_const_mul]; rfl
  have m : Measurable (cen c φ) := (LQGMetric.measurable_distOn_apply φ).sub_const _
  have h1 : MemLp (cen c φ) 2 (gffLaw U fun _ => c) := by
    have := (hG.process.gaussian.hasGaussianLaw_eval φ).memLp_two
    exact (memLp_congr_ae (ae_of_all _ e)).1 this
  have h2 := InteractingSLE.Sobolev.integral_sq_eq_zeroGFFTestCov hG φ
  simp only [e] at h2
  rw [← hl] at h1 h2
  refine ⟨(memLp_map_measure_iff m.aestronglyMeasurable hh.aemeasurable).1 h1, ?_⟩
  exact (integral_map hh.aemeasurable (m.pow_const 2).aestronglyMeasurable).symm.trans h2

theorem cen_sub (φ ψ : Test U) (T : Fld U) : cen c (φ - ψ) T = cen c φ T - cen c ψ T := by
  have h1 : ∫ z, (φ - ψ : Test U) z = (∫ z, φ z) - ∫ z, ψ z :=
    integral_sub (test_integrable φ) (test_integrable ψ)
  unfold cen
  rw [h1, map_sub]; ring

/-- Characters of the centred field are continuous in the Green seminorm. -/
theorem char_close (hU : ZBAdmissible U) (hh : Measurable h)
    (hl : P.map h = gffLaw U fun _ => c) (φ ψ : Test U) (B : Set Ω) :
    ‖(∫ ω in B, cis (cen c φ (h ω)) ∂P) - ∫ ω in B, cis (cen c ψ (h ω)) ∂P‖ ≤
      Real.sqrt (greenCov (points U) (φ - ψ : Test U) (φ - ψ : Test U)) := by
  have m : ∀ φ : Test U, Measurable fun ω => cen c φ (h ω) := fun φ =>
    ((LQGMetric.measurable_distOn_apply φ).comp hh).sub_const _
  obtain ⟨h1, h2⟩ := cen_mem hU hh hl (φ - ψ)
  rw [← integral_sub (cis_int (m φ)).integrableOn (cis_int (m ψ)).integrableOn]
  change _ ≤ Real.sqrt (greenCov (points U) ⇑(φ - ψ) ⇑(φ - ψ))
  rw [← h2]
  have i1 : Integrable (fun ω => cen c (φ - ψ) (h ω)) P := h1.integrable one_le_two
  refine (norm_integral_le_integral_norm _).trans (le_trans ?_ (Lib.N25_2.integral_abs_le_sqrt h1))
  refine le_trans ?_ (setIntegral_le_integral (s := B) i1.abs (ae_of_all _ fun _ => abs_nonneg _))
  refine integral_mono ((cis_int (m φ)).sub (cis_int (m ψ))).norm.integrableOn
    i1.abs.integrableOn fun ω => ?_
  show ‖cis _ - cis _‖ ≤ |cen c (φ - ψ) (h ω)|
  rw [cen_sub]; exact Free.cis_lip _ _

/-! ### The tests `lap U u + b` -/

section Window
variable {D : Window} {E : Ω → Window} (hU : ZBAdmissible U) (hh : Measurable h)
  (hDU : closure (points D) ⊆ points U) (hB : MeasurableSet (below D E)) {g : Ω → Fld D}
  (hH : ∀ᵐ ω ∂P, HarmonicMean D (g ω))
  (hc : ∀ A, MeasurableSet[exteriorRecord U D h ⊔ MeasurableSpace.generateFrom {below D E}] A →
    ∀ φ : Test D, (∫ ω in A, cis (restrictField D (h ω) φ) ∂P) =
      ∫ ω in A, charGaussian (g ω φ) (greenCov (points D) φ φ) ∂P)
include hU hh hDU hB hH hc

omit [IsProbabilityMeasure P] hh hB in
/-- On recorded events below, an interior Laplacian is a centred Gaussian variable. -/
theorem inner_char {u : Test U} (hu : tsupport u ⊆ points D) {A : Set Ω}
    (hA : MeasurableSet[exteriorRecord U D h] A) :
    ∫ ω in A ∩ below D E, cis (h ω (lap U u)) ∂P =
      charGaussian 0 (gradEnergy u) * P.real (A ∩ below D E) := by
  have hle : D ≤ U := subset_closure.trans hDU
  let v : Test D := ⟨u, u.contDiff, u.hasCompactSupport, hu⟩
  have hco : ∀ z, lapT U u z = lapT D v z := fun z => by rw [lapT_apply, lapT_apply]; rfl
  have h1 := hc (A ∩ below D E) (@MeasurableSet.inter _ (_ ⊔ _) _ _
    ((le_sup_left : exteriorRecord U D h ≤ _) _ hA)
    ((le_sup_right : MeasurableSpace.generateFrom {below D E} ≤ _) _
      (MeasurableSpace.measurableSet_generateFrom rfl))) (lapT D v)
  have h2 : ∀ ω, restrictField D (h ω) (lapT D v) = h ω (lapT U u) := fun ω =>
    IGBlueprint.Lib.N27_4.restrictField_apply_of_coe hle (h ω) (lapT D v) (lapT U u) hco
  have h3 : greenCov (points D) (lapT D v) (lapT D v) = gradEnergy u := by
    have e : (⇑(lapT D v) : ℂ → ℝ) = ⇑(lapT U u) := funext fun z => (hco z).symm
    rw [e]; exact (green_lap hU hle u hu).trans (green_lap_self hU u)
  simp only [h2, h3] at h1
  refine h1.trans ?_
  have h4 : ∫ ω in A ∩ below D E, charGaussian (g ω (lapT D v)) (gradEnergy u) ∂P =
      ∫ ω in A ∩ below D E, charGaussian 0 (gradEnergy u) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hH] with ω h5
    obtain ⟨w, hw, hgw⟩ := h5
    rw [hgw, lap_harm hw]
  rw [h4, setIntegral_const, Complex.real_smul, mul_comm]

/-- The exterior character comes out. -/
theorem split_char {u b : Test U} (hu : tsupport u ⊆ points D)
    (hb : Disjoint (tsupport b) (points D)) :
    ∫ ω in below D E, cis (h ω (lap U u + b)) ∂P =
      charGaussian 0 (gradEnergy u) * ∫ ω in below D E, cis (h ω b) ∂P := by
  set e := charGaussian 0 (gradEnergy u) with he
  have m : ∀ φ : Test U, Measurable fun ω => h ω φ := fun φ =>
    (LQGMetric.measurable_distOn_apply φ).comp hh
  have h𝒮 : exteriorRecord U D h ≤ mΩ := P1150.exterior_le U D hh
  have iZ : Integrable ((below D E).indicator fun ω => cis (h ω (lap U u)) - e) P :=
    ((cis_int (m _)).sub (integrable_const e)).indicator hB
  have h1 := pull h𝒮 iZ (fun A hA => by
    rw [setIntegral_indicator hB, integral_sub (cis_int (m _)).integrableOn
      (integrable_const e).integrableOn, inner_char hU hDU hH hc hu hA, setIntegral_const,
      Complex.real_smul, mul_comm, sub_self]) (Y := fun ω => cis (h ω b))
    (cis_meas.comp (P1150.exterior_read U D h b hb)).stronglyMeasurable fun ω => (cis_norm _).le
  rw [← integral_const_mul, ← sub_eq_zero, ← integral_sub (cis_int (m _)).integrableOn
    ((cis_int (m b)).const_mul e).integrableOn, ← integral_indicator hB, ← h1]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  by_cases hω : ω ∈ below D E
  · show (below D E).indicator _ ω = cis (h ω b) * (below D E).indicator _ ω
    rw [indicator_of_mem hω, indicator_of_mem hω, map_add, cis_add]; ring
  · show (below D E).indicator _ ω = cis (h ω b) * (below D E).indicator _ ω
    rw [indicator_of_notMem hω, indicator_of_notMem hω, mul_zero]

/-- The direction identity for the tests `lap U u + b`. -/
theorem split_direction {u b θ : Test U} (hu : tsupport u ⊆ points D)
    (hb : Disjoint (tsupport b) (points D)) (hθ : tsupport θ ⊆ points D) (a : ℝ) :
    ∫ ω in below D E, cis (h ω (lap U u + b + a • lap U θ)) ∂P =
      factor θ (lap U u + b) a * ∫ ω in below D E, cis (h ω (lap U u + b)) ∂P := by
  have hs : tsupport (u + a • θ : Test U) ⊆ points D :=
    (tsupport_add (u : ℂ → ℝ) (a • θ : Test U)).trans
      (union_subset hu ((tsupport_smul_subset_right (fun _ : ℂ => a) (θ : ℂ → ℝ)).trans hθ))
  have e1 : lap U u + b + a • lap U θ = lap U (u + a • θ) + b := by
    rw [map_add, map_smul]; abel
  have i : ∀ φ : Test U, Integrable fun z => φ z * θ z := fun φ =>
    integrable_mul θ φ.continuous
  have h0 : ∫ z, b z * θ z = 0 := by
    refine (integral_congr_ae (ae_of_all _ fun z => ?_)).trans (integral_zero _ _)
    show b z * θ z = 0
    by_cases hz : z ∈ tsupport θ
    · rw [image_eq_zero_of_notMem_tsupport fun h => disjoint_left.1 hb h (hθ hz), zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
  have e2 : ∫ z, (lap U u + b) z * θ z = ∫ z, lap U u z * θ z := by
    have : ∀ z, (lap U u + b) z * θ z = lap U u z * θ z + b z * θ z := fun z => add_mul _ _ _
    simp only [this]
    rw [integral_add (i _) (i b), h0, add_zero]
  rw [e1, split_char hU hh hDU hB hH hc hs hb, split_char hU hh hDU hB hH hc hu hb,
    energy_shift hU, P1208.charGaussian_shift, ← mul_assoc]
  unfold factor
  rw [e2]

end Window

/-! ### All tests -/

theorem cis_cen (φ : Test U) (T : Fld U) :
    cis (cen c φ T) = cis (-(c * ∫ z, φ z)) * cis (T φ) := by
  rw [← cis_add]; unfold cen; ring_nf

theorem mass_shift (φ θ : Test U) (a : ℝ) : ∫ z, (φ + a • lap U θ : Test U) z = ∫ z, φ z := by
  show ∫ z, (φ z + a * lap U θ z) = _
  rw [integral_add (test_integrable φ) ((test_integrable _).const_mul a), integral_const_mul,
    mass_lap, mul_zero, add_zero]

omit [IsProbabilityMeasure P] in
/-- Centring does not change a direction identity. -/
theorem direction_cen (B : Set Ω) (θ φ : Test U) (a : ℝ) :
    (∫ ω in B, cis (cen c (φ + a • lap U θ) (h ω)) ∂P =
      factor θ φ a * ∫ ω in B, cis (cen c φ (h ω)) ∂P) ↔
    ∫ ω in B, cis (h ω (φ + a • lap U θ)) ∂P = factor θ φ a * ∫ ω in B, cis (h ω φ) ∂P := by
  simp only [cis_cen]
  rw [integral_const_mul, integral_const_mul, mass_shift, mul_left_comm]
  have : cis (-(c * ∫ z, φ z)) ≠ 0 := fun h0 => by
    have := cis_norm (-(c * ∫ z, φ z)); rw [h0, norm_zero] at this; exact zero_ne_one this
  exact mul_right_inj' this

/-- **The fixed-window step.** -/
theorem Gap2_of : CriticalFK.P1308.Gap2 := by
  intro U hU hd Ω mΩ _ P _ c h E hh hl hE _ hf n hn θ hθ a χ
  set D := stab n with hD
  have hK : IsCompact (closure (points D)) := (stab_stable n).2.isCompact_closure
  have hB : MeasurableSet (below D E) := hE (P211.meas_sub_window hK)
  obtain ⟨g, -, hH, hc⟩ := hf n hn
  have hd' : ∀ k : ℕ, ∃ u b : Test U, tsupport u ⊆ points D ∧ Disjoint (tsupport b) (points D) ∧
      greenCov (points U) (χ - (lap U u + b) : Test U) (χ - (lap U u + b) : Test U) ≤
        1 / ((k : ℝ) + 1) := fun k => hd n hn χ _ (by positivity)
  choose u b hu hb hg using hd'
  let ψ : ℕ → Test U := fun k => lap U (u k) + b k
  have hs : Tendsto (fun k => Real.sqrt (greenCov (points U) (χ - ψ k : Test U) (χ - ψ k : Test U)))
      atTop (𝓝 0) := by
    have h1 := (Real.continuous_sqrt.tendsto 0).comp (squeeze_zero
      (fun k => greenCov_nonneg hU le_rfl (χ - ψ k)) hg tendsto_one_div_add_atTop_nhds_zero_nat)
    rwa [Real.sqrt_zero] at h1
  have lim : ∀ (ξ : Test U), Tendsto (fun k => ∫ ω in below D E, cis (cen c (ψ k + ξ) (h ω)) ∂P)
      atTop (𝓝 (∫ ω in below D E, cis (cen c (χ + ξ) (h ω)) ∂P)) := fun ξ => by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hs
    have h1 := char_close hU hh hl (χ + ξ) (ψ k + ξ) (below D E)
    rw [add_sub_add_right_eq_sub] at h1
    rwa [norm_sub_rev]
  have lf : Tendsto (fun k => factor θ (ψ k) a) atTop (𝓝 (factor θ χ a)) := by
    have h1 : Tendsto (fun k => ∫ z, ψ k z * θ z) atTop (𝓝 (∫ z, χ z * θ z)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h2 := hs.const_mul (Real.sqrt (gradEnergy θ))
      rw [mul_zero] at h2
      refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) h2
      rw [norm_sub_rev, Real.norm_eq_abs]
      refine le_trans (le_of_eq ?_) (pair_le hU θ (χ - ψ k))
      congr 1
      rw [← integral_sub (integrable_mul θ χ.continuous) (integrable_mul θ (ψ k).continuous)]
      exact integral_congr_ae (ae_of_all _ fun z => (sub_mul _ _ _).symm)
    unfold factor
    exact (Complex.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp
      (tendsto_const_nhds.sub (h1.const_mul a)))
  have l0 := lim 0
  simp only [add_zero] at l0
  refine (direction_cen (c := c) (below D E) θ χ a).1 (tendsto_nhds_unique (lim (a • lap U θ))
    ((lf.mul l0).congr fun k => ?_))
  exact ((direction_cen (c := c) (below D E) θ (ψ k) a).2
    (split_direction hU hh hn hB hH hc (hu k) (hb k) hθ a)).symm

#print axioms Gap2_of
end CriticalFK.P1324
