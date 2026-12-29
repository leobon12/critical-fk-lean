import CriticalFK.P1134Half
import CriticalFK.P1134Cut
import CriticalFK.P206Conditioning

/-! P1134: conditional characters and means, given the new record, of a centred
reading whose test is a sum of a test inside `W` and a test in the rest. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1134
open P201 (gv gv_congr gv_smul gv_union meas_gv)
open P801
open IGBlueprint.Lib.N32_3FinSp (Wgt ev continuous_ev norm_ev ev_add char_ev cis_neg_mul wt_mem wt_not)
open IGBlueprint.Lib.N25_3Fin (wt)
open IGBlueprint.Lib.N25_1Fin (continuous_cis norm_cis cis_add measurable_cis)

variable {Ω : Type} {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {U : Window} {G : Set Ω} {h g : Ω → Fld U} {O W : Ω → Window}

/-- The centred reading of a test on the success event. -/
def Xc (G : Set Ω) (h g : Ω → Fld U) (φ : Test U) (ω : Ω) : ℝ :=
  if ω ∈ G then h ω φ - g ω φ else 0

/-- Conditional expectations are local on events of the record. -/
theorem condExp_local {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ℋ : MeasurableSpace Ω} [IsFiniteMeasure P] (_ : ℋ ≤ mΩ) {F : Set Ω}
    (hF : MeasurableSet[ℋ] F) {f k : Ω → E} (hf : Integrable f P) (hk : Integrable k P)
    (he : ∀ ω ∈ F, f ω = k ω) : ∀ᵐ ω ∂P, ω ∈ F → (P[f | ℋ]) ω = (P[k | ℋ]) ω := by
  have h1 : F.indicator f = F.indicator k := by
    funext ω
    by_cases hω : ω ∈ F
    · rw [indicator_of_mem hω, indicator_of_mem hω, he ω hω]
    · rw [indicator_of_notMem hω, indicator_of_notMem hω]
  have h2 := condExp_indicator (m := ℋ) hf hF
  have h3 := condExp_indicator (m := ℋ) hk hF
  rw [h1] at h2
  filter_upwards [h2, h3] with ω a b hω
  rw [a, indicator_of_mem hω, indicator_of_mem hω] at b
  exact b

/-- The weighted form of a real variance factor. -/
theorem ev_real {v : ℝ} (hv : 0 ≤ v) : ev v = ((Real.exp (-v / 2) : ℝ) : ℂ) := by
  unfold ev; rw [max_eq_left hv]

theorem exp_int [IsProbabilityMeasure P] {V : Ω → ℝ} (hV : Measurable V) (hV0 : ∀ ω, 0 ≤ V ω)
    (t : ℝ) : Integrable (fun ω => ((Real.exp (-(t ^ 2 * V ω) / 2) : ℝ) : ℂ)) P := by
  have hc : Continuous fun x : ℝ => ((Real.exp (-(t ^ 2 * x) / 2) : ℝ) : ℂ) := by fun_prop
  refine Integrable.of_bound (hc.measurable.comp hV).aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  have := mul_nonneg (sq_nonneg t) (hV0 ω)
  linarith

theorem cis_int [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : Measurable Z) (t : ℝ) :
    Integrable (fun ω => cis (t * Z ω)) P :=
  Integrable.of_bound (measurable_cis.comp (hZ.const_mul t)).aestronglyMeasurable 1
    (ae_of_all _ fun ω => (norm_cis _).le)

namespace Setup
variable (S : Setup 𝒢 P U G h g O W)
include S

theorem Xc_meas (φ : Test U) : Measurable (Xc G h g φ) :=
  Measurable.ite (S.full.le _ S.full.success)
    ((pairM S.full.hm φ).sub (pairM (S.full.gm.mono S.full.le le_rfl) φ)) measurable_const

variable [IsProbabilityMeasure P]

/-- **Second moments of centred readings of a countable random test.** -/
theorem Xc_second {ι : Type} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {κ : Ω → ι} (hκ : Measurable[𝒢] κ) (ψ : ι → Test U) {K : ℝ}
    (hK : ∀ ω i, gv (points (O ω ⊓ U)) (ψ i) ≤ K) :
    MemLp (fun ω => Xc G h g (ψ (κ ω)) ω) 2 P ∧
      ∫ ω, Xc G h g (ψ (κ ω)) ω ^ 2 ∂P ≤
        ∫ ω, (if ω ∈ G then gv (points (O ω ⊓ U)) (ψ (κ ω)) else 0) ∂P := by
  have hle := S.full.le
  have hG := S.full.success
  let V : Ω → ℝ := fun ω => if ω ∈ G then gv (points (O ω ⊓ U)) (ψ (κ ω)) else 0
  have hnn : ∀ ω i, 0 ≤ gv (points (O ω ⊓ U)) (ψ i) := fun ω i => vnn S.bdd inf_le_right _
  have hV0 : ∀ ω, 0 ≤ V ω := fun ω => by
    show 0 ≤ ite _ _ _; split_ifs; exacts [hnn _ _, le_rfl]
  have hκ' : Measurable κ := hκ.mono hle le_rfl
  have hZm : Measurable fun ω => Xc G h g (ψ (κ ω)) ω :=
    comp_idx (f := fun i ω => Xc G h g (ψ i) ω) (fun i => S.Xc_meas (ψ i)) hκ'
  have hVm : Measurable V :=
    Measurable.ite (hle _ hG) (comp_idx (f := fun i ω => gv (points (O ω ⊓ U)) (ψ i))
      (fun i => (S.varO (ψ i)).mono hle le_rfl) hκ') measurable_const
  have hVi : Integrable V P := Integrable.of_bound hVm.aestronglyMeasurable |K| (ae_of_all _ fun ω => by
    rw [Real.norm_of_nonneg (hV0 ω)]
    show ite _ _ _ ≤ _
    split_ifs
    exacts [(hK ω _).trans (le_abs_self K), abs_nonneg K])
  refine second_le hZm hVi hV0 fun t => ?_
  have hi1 := cis_int (P := P) hZm t
  have hi2 := exp_int (P := P) hVm hV0 t
  refine P206.integral_eq_of_countable_fibres (i := κ)
    (fun i => (hle _ (hκ (measurableSet_singleton i))).nullMeasurableSet) hi1 hi2 fun i => ?_
  let F : Set Ω := κ ⁻¹' {i}
  have hF : MeasurableSet[𝒢] F := hκ (measurableSet_singleton i)
  have hFG : MeasurableSet[𝒢] (F ∩ G) := hF.inter hG
  have hw : Wgt P 𝒢 fun ω => wt (F ∩ G) ω * cis (-(t * g ω (ψ i))) :=
    (Wgt.event (known_of hFG)).mul (Wgt.char
      ((pairM S.full.gm (ψ i)).const_mul t).neg.stronglyMeasurable.aestronglyMeasurable)
  have h1 := S.char_int hw (fun ω hω => by
    rw [wt_not (fun h => hω h.2), zero_mul]) (t • ψ i)
  have e1 : ∫ ω in F ∩ G, cis (t * Xc G h g (ψ (κ ω)) ω) ∂P =
      ∫ ω, wt (F ∩ G) ω * cis (-(t * g ω (ψ i))) * cis (h ω (t • ψ i)) ∂P := by
    rw [← integral_indicator (hle _ hFG)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    by_cases hω : ω ∈ F ∩ G
    · have h2 : κ ω = i := hω.1
      simp only [indicator_of_mem hω, wt_mem hω, one_mul, h2, Xc, ite_eq_left hω.2]
      rw [← cis_add, map_smul, smul_eq_mul]; congr 1; ring
    · simp only [indicator_of_notMem hω, wt_not hω, zero_mul]
  have e2 : ∫ ω in F ∩ G, ((Real.exp (-(t ^ 2 * V ω) / 2) : ℝ) : ℂ) ∂P =
      ∫ ω, wt (F ∩ G) ω * cis (-(t * g ω (ψ i))) *
        (cis (g ω (t • ψ i)) * ev (gv (points (O ω ⊓ U)) (t • ψ i))) ∂P := by
    rw [← integral_indicator (hle _ hFG)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    by_cases hω : ω ∈ F ∩ G
    · have h2 : κ ω = i := hω.1
      have h3 : V ω = gv (points (O ω ⊓ U)) (ψ i) := by
        show ite _ _ _ = _
        rw [ite_eq_left hω.2, h2]
      simp only [indicator_of_mem hω, wt_mem hω, one_mul, h3]
      rw [← mul_assoc, map_smul, smul_eq_mul, cis_neg_mul, one_mul, gv_smul,
        ev_real (mul_nonneg (sq_nonneg t) (hnn _ _))]
    · simp only [indicator_of_notMem hω, wt_not hω, zero_mul]
  show ∫ ω in F, _ ∂P = ∫ ω in F, ((Real.exp (-(t ^ 2 * V ω) / 2) : ℝ) : ℂ) ∂P
  rw [← integral_inter_add_sdiff (hle _ hG) hi1.integrableOn,
    ← integral_inter_add_sdiff (hle _ hG) hi2.integrableOn, e1, h1, ← e2]
  congr 1
  refine setIntegral_congr_fun ((hle _ hF).diff (hle _ hG)) fun ω hω => ?_
  have h3 : V ω = 0 := ite_eq_right hω.2
  simp only [Xc, ite_eq_right hω.2, h3]
  simp [cis]

/-- Centred readings are square integrable. -/
theorem Xc_L2 (φ : Test U) : MemLp (Xc G h g φ) 2 P := by
  obtain ⟨C, hC, hP⟩ := P201.gv_le_l2 S.bdd
  refine (S.Xc_second (κ := fun _ => ()) measurable_const (fun _ => φ)
    (K := C * ∫ z, φ z ^ 2) fun ω _ => (hP _ inf_le_right φ).trans ?_).1
  refine mul_le_mul_of_nonneg_left (setIntegral_le_integral ?_
    (ae_of_all _ fun z => sq_nonneg _)) hC.le
  exact P201.sq_int φ.continuous φ.hasCompactSupport

theorem Xc_int (φ : Test U) : Integrable (Xc G h g φ) P := (S.Xc_L2 φ).integrable one_le_two

/-- On an event of the record a test inside `W` has the centred conditional characters. -/
theorem char_in (a : Test U) (t : ℝ) {D : Set Ω} (hD : MeasurableSet[newRec 𝒢 G h O W] D)
    (hDa : D ⊆ inW G W a) : ∫ ω in D, cis (t * Xc G h g a ω) ∂P =
      ∫ ω in D, ev (t ^ 2 * gv (points (W ω ⊓ U)) a) ∂P := by
  have hD' := S.newRec_le _ hD
  have hs : ∀ ω ∈ D, ω ∈ inW G W (t • a) := fun ω hω =>
    ⟨(hDa hω).1, (tsupport_smul_subset_right (fun _ => t) (a : ℂ → ℝ)).trans (hDa hω).2⟩
  have h1 := S.half (t • a) hD
  have h2 : ∫ ω in D, wt (inW G W (t • a)) ω *
      (cis ((h ω - g ω) (t • a)) - ev (gv (points (W ω ⊓ U)) (t • a))) ∂P =
      ∫ ω in D, (cis (t * Xc G h g a ω) - ev (t ^ 2 * gv (points (W ω ⊓ U)) a)) ∂P := by
    refine setIntegral_congr_fun hD' fun ω hω => ?_
    simp only [wt_mem (hs ω hω), one_mul, gv_smul, Xc, ite_eq_left (hDa hω).1]
    rw [map_smul, smul_eq_mul]; rfl
  rw [h2, integral_sub] at h1
  · exact sub_eq_zero.1 h1
  · exact (Integrable.of_bound (measurable_cis.comp ((S.Xc_meas a).const_mul t)).aestronglyMeasurable 1
      (ae_of_all _ fun ω => (norm_cis _).le)).integrableOn
  · exact (Integrable.of_bound (continuous_ev.measurable.comp
      (((S.varW a).mono S.full.le le_rfl).const_mul _)).aestronglyMeasurable 1
      (ae_of_all _ fun ω => norm_ev _)).integrableOn

/-- Such a reading has the conditional mean zero, by symmetry of its law. -/
theorem mean_in (a : Test U) {D : Set Ω} (hD : MeasurableSet[newRec 𝒢 G h O W] D)
    (hDa : D ⊆ inW G W a) : ∫ ω in D, Xc G h g a ω ∂P = 0 := by
  let ν : Measure ℝ := (P.restrict D).map (Xc G h g a)
  have hm := S.Xc_meas a
  have hc : ∀ t : ℝ, charFun ν t = ∫ ω in D, cis (t * Xc G h g a ω) ∂P := fun t => by
    rw [charFun_apply_real, integral_map hm.aemeasurable (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp [cis]
  have hsym : ν = ν.map (fun x => -x) := by
    refine Measure.ext_of_charFun (funext fun t => ?_)
    have h1 : charFun (ν.map fun x => -x) t = charFun ν (-t) := by
      rw [charFun_apply_real, charFun_apply_real, integral_map measurable_neg.aemeasurable (by fun_prop)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp
    rw [h1, hc, hc, S.char_in a t hD hDa, S.char_in a (-t) hD hDa, neg_sq]
  have h1 : ∫ x, x ∂ν = -∫ x, x ∂ν := by
    conv_lhs => rw [hsym]
    rw [integral_map measurable_neg.aemeasurable (by fun_prop), integral_neg]
  have h2 : ∫ x, x ∂ν = ∫ ω in D, Xc G h g a ω ∂P :=
    integral_map hm.aemeasurable (by fun_prop)
  rw [← h2]; linarith

/-- **One fixed pair of tests**: the conditional mean and the conditional character. -/
theorem pair_cond (a b : Test U) : ∀ᵐ ω ∂P, ω ∈ inW G W a ∩ inR G O W b →
    (P[Xc G h g (a + b) | newRec 𝒢 G h O W]) ω = Xc G h g b ω ∧
    (P[fun ω => cis (Xc G h g (a + b) ω) | newRec 𝒢 G h O W]) ω =
      cis (Xc G h g b ω) * ev (gv (points (W ω ⊓ U)) a) := by
  have hle := S.newRec_le
  have hGH : 𝒢 ≤ newRec 𝒢 G h O W := le_newRec
  let E := inW G W a ∩ inR G O W b
  have hEa : MeasurableSet[newRec 𝒢 G h O W] (inW G W a) := hGH _ (S.inW_meas a)
  have hE : MeasurableSet[newRec 𝒢 G h O W] E := hEa.inter (hGH _ (S.inR_meas b))
  -- the reading of `b` on the event
  let M : Ω → ℝ := E.indicator fun ω => rd G h O W ω b - g ω b
  have hMm : Measurable[newRec 𝒢 G h O W] M :=
    ((rd_newRec b).sub ((pairM S.full.gm b).mono hGH le_rfl)).indicator hE
  have hMX : ∀ ω ∈ E, M ω = Xc G h g b ω := fun ω hω => by
    simp only [M, indicator_of_mem hω, Xc, ite_eq_left hω.1.1]
    rw [show rd G h O W ω b = h ω b from ite_eq_left hω.2]
  have hMi : Integrable M P := by
    have h1 : M = E.indicator (Xc G h g b) := by
      funext ω
      by_cases hω : ω ∈ E
      · rw [hMX ω hω, indicator_of_mem hω]
      · simp only [M, indicator_of_notMem hω]
    rw [h1]; exact (S.Xc_int b).indicator (hle _ hE)
  have hsum : ∀ ω, Xc G h g (a + b) ω = Xc G h g a ω + Xc G h g b ω := fun ω => by
    unfold Xc; split_ifs
    · rw [map_add, map_add]; ring
    · ring
  have hci : ∀ φ, Integrable (fun ω => cis (Xc G h g φ ω)) P := fun φ =>
    Integrable.of_bound (measurable_cis.comp (S.Xc_meas φ)).aestronglyMeasurable 1
      (ae_of_all _ fun ω => (norm_cis _).le)
  -- the two conditional expectations of the reading of `a`
  have m1 : (0 : Ω → ℝ) =ᵐ[P] P[(inW G W a).indicator (Xc G h g a) | newRec 𝒢 G h O W] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hle ((S.Xc_int a).indicator (hle _ hEa))
      (fun _ _ _ => (integrable_zero _ _ _).integrableOn) (fun D hD _ => ?_)
      stronglyMeasurable_zero.aestronglyMeasurable
    rw [setIntegral_indicator (hle _ hEa), S.mean_in a (hD.inter hEa) inter_subset_right]
    simp
  let k : Ω → ℂ := fun ω => ev (gv (points (W ω ⊓ U)) a)
  have hkm : Measurable[newRec 𝒢 G h O W] k :=
    continuous_ev.measurable.comp ((S.varW a).mono hGH le_rfl)
  have hki : Integrable k P := Integrable.of_bound (hkm.mono hle le_rfl).aestronglyMeasurable 1
    (ae_of_all _ fun ω => norm_ev _)
  have m2 : (inW G W a).indicator k =ᵐ[P]
      P[(inW G W a).indicator (fun ω => cis (Xc G h g a ω)) | newRec 𝒢 G h O W] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hle ((hci a).indicator (hle _ hEa))
      (fun _ _ _ => (hki.indicator (hle _ hEa)).integrableOn) (fun D hD _ => ?_)
      (hkm.indicator hEa).stronglyMeasurable.aestronglyMeasurable
    rw [setIntegral_indicator (hle _ hEa), setIntegral_indicator (hle _ hEa)]
    have h1 := S.char_in a 1 (hD.inter hEa) inter_subset_right
    simp only [one_mul, one_pow] at h1
    exact h1.symm
  -- the products
  have hA := condExp_add ((S.Xc_int a).indicator (hle _ hEa)) hMi (newRec 𝒢 G h O W)
  have hMc := condExp_of_stronglyMeasurable hle hMm.stronglyMeasurable hMi
  have l1 := condExp_local hle hE (S.Xc_int (a + b))
    (((S.Xc_int a).indicator (hle _ hEa)).add hMi) (fun ω hω => by
      rw [hsum, Pi.add_apply, indicator_of_mem hω.1, hMX ω hω])
  have hcM : AEStronglyMeasurable[newRec 𝒢 G h O W] (fun ω => cis (M ω)) P :=
    (measurable_cis.comp hMm).stronglyMeasurable.aestronglyMeasurable
  have hprod : Integrable (fun ω => cis (M ω) *
      (inW G W a).indicator (fun ω => cis (Xc G h g a ω)) ω) P :=
    ((hci a).indicator (hle _ hEa)).bdd_mul (hcM.mono hle) (ae_of_all _ fun ω => (norm_cis _).le)
  have l2 := condExp_local hle hE (hci (a + b)) hprod (fun ω hω => by
    rw [hsum, indicator_of_mem hω.1, hMX ω hω, cis_add, mul_comm])
  have l3 := condExp_bilin_of_aestronglyMeasurable_left (μ := P) (m := newRec 𝒢 G h O W)
    (ContinuousLinearMap.mul ℝ ℂ) hcM hprod ((hci a).indicator (hle _ hEa))
  filter_upwards [m1, m2, hA, l1, l2, l3] with ω a1 a2 a3 a4 a5 a6 hω
  refine ⟨?_, ?_⟩
  · rw [a4 hω, a3, Pi.add_apply, ← a1, hMc, hMX ω hω]; simp
  · have a6' : (P[fun ω => cis (M ω) * (inW G W a).indicator (fun ω => cis (Xc G h g a ω)) ω |
        newRec 𝒢 G h O W]) ω = cis (M ω) *
          (P[(inW G W a).indicator (fun ω => cis (Xc G h g a ω)) | newRec 𝒢 G h O W]) ω := a6
    rw [a5 hω, a6', ← a2, indicator_of_mem hω.1, hMX ω hω]

end Setup
end CriticalFK.P1134
