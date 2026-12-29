import CriticalFK.P1234Half

/-! P1234: the exact record `J`. It is only known that its events inside `G` belong to the
large record of P1234Half and that it reads the tests off `W`. Conditional mean and
character of a test inside `W` plus a test off `W`. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1234
open P201 (gv gv_congr gv_smul meas_gv)
open P801
open P1134 (Setup Split inW Xc pairM vnn)
open IGBlueprint.Lib.N32_3FinSp (ev continuous_ev norm_ev)
open IGBlueprint.Lib.N25_1Fin (continuous_cis norm_cis cis_add measurable_cis)

variable {Ω : Type} {J 𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {U : Window} {G : Set Ω} {h g : Ω → Fld U} {O W : Ω → Window} {H : Ω → ℝ}

/-- A record `J` between the cell with its exterior readings and the large record. -/
structure Exact (J 𝒢 : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω) (U : Window)
    (G : Set Ω) (h g : Ω → Fld U) (O W : Ω → Window) (H : Ω → ℝ) : Prop where
  set : Setup 𝒢 P U G h g O W
  int : ∀ φ : Test U, Integrable (fun ω => h ω φ) P
  le : J ≤ mΩ
  mG : MeasurableSet[J] G
  mW : Measurable[J] W
  mH : Measurable[J] H
  sub : ∀ D, MeasurableSet[J] D → D ⊆ G → MeasurableSet[offRec 𝒢 G h W] D
  mr : ∀ b : Test U, Measurable[J] fun ω => rd G h W ω b
  mean : ∀ᵐ ω ∂P, ω ∈ G → ∀ a : Test U, tsupport a ⊆ points (W ω) → g ω a = H ω * ∫ z, a z
  rep : ∃ (m : Ω → ℂ → ℝ) (B : ℝ), (∀ ω, Measurable (m ω)) ∧ (∀ ω z, |m ω z| ≤ B) ∧
    (∀ ω (φ : Test U), g ω φ = ∫ z, m ω z * φ z) ∧
    ∀ᵐ ω ∂P, ω ∈ G → ∀ z ∈ points U, z ∉ O ω → m ω z = 0

/-- The reading of a test on the event `G`. -/
def Y (G : Set Ω) (h : Ω → Fld U) (φ : Test U) (ω : Ω) : ℝ := if ω ∈ G then h ω φ else 0

omit mΩ in
theorem Y_add (a b : Test U) (ω : Ω) : Y G h (a + b) ω = Y G h a ω + Y G h b ω := by
  unfold Y; split_ifs
  · rw [map_add]
  · ring

theorem local_ae {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ℋ : MeasurableSpace Ω} [IsFiniteMeasure P] (_ : ℋ ≤ mΩ) {F : Set Ω}
    (hF : MeasurableSet[ℋ] F) {f k : Ω → E} (hf : Integrable f P) (hk : Integrable k P)
    (he : ∀ᵐ ω ∂P, ω ∈ F → f ω = k ω) : ∀ᵐ ω ∂P, ω ∈ F → (P[f | ℋ]) ω = (P[k | ℋ]) ω := by
  have h1 : F.indicator f =ᵐ[P] F.indicator k := by
    filter_upwards [he] with ω hω
    by_cases h : ω ∈ F
    · rw [indicator_of_mem h, indicator_of_mem h, hω h]
    · rw [indicator_of_notMem h, indicator_of_notMem h]
  have h2 := condExp_indicator (m := ℋ) hf hF
  have h3 := condExp_indicator (m := ℋ) hk hF
  have h4 := condExp_congr_ae (m := ℋ) h1
  filter_upwards [h2, h3, h4] with ω a b c hω
  rw [indicator_of_mem hω] at a b
  rw [← a, c, b]

namespace Exact
variable (S : Exact J 𝒢 P U G h g O W H)
include S

theorem inW_meas (a : Test U) : MeasurableSet[J] (inW G W a) :=
  S.mG.inter (S.mW (Lib.N2_3.measurableSet_subset_window a.hasCompactSupport.isCompact))

theorem offW_meas (b : Test U) : MeasurableSet[J] (offW G W b) :=
  S.mG.inter (S.mW (P1134.meas_disjoint (isClosed_tsupport b)))

theorem varW (φ : Test U) : Measurable[J] fun ω => gv (points (W ω ⊓ U)) φ :=
  (meas_gv S.set.bdd φ).comp S.mW

theorem Y_meas (φ : Test U) : Measurable (Y G h φ) :=
  Measurable.ite (S.le _ S.mG) (pairM S.set.full.hm φ) measurable_const

theorem Y_int (φ : Test U) : Integrable (Y G h φ) P := (S.int φ).indicator (S.le _ S.mG)

theorem Y_cis [IsProbabilityMeasure P] (φ : Test U) : Integrable (fun ω => cis (Y G h φ ω)) P :=
  Integrable.of_bound (measurable_cis.comp (S.Y_meas φ)).aestronglyMeasurable 1
    (ae_of_all _ fun ω => (norm_cis _).le)

variable [IsProbabilityMeasure P]

/-- **One fixed pair of tests**: the conditional mean and the conditional character. -/
theorem pair_cond (a b : Test U) : ∀ᵐ ω ∂P, ω ∈ inW G W a ∩ offW G W b →
    (P[Y G h (a + b) | J]) ω = H ω * (∫ z, a z) + h ω b ∧
    (P[fun ω => cis (Y G h (a + b) ω) | J]) ω =
      cis (H ω * (∫ z, a z) + h ω b) * ev (gv (points (W ω ⊓ U)) a) := by
  have hle := S.le
  let E := inW G W a ∩ offW G W b
  have hEa : MeasurableSet[J] (inW G W a) := S.inW_meas a
  have hE : MeasurableSet[J] E := hEa.inter (S.offW_meas b)
  let M : Ω → ℝ := E.indicator fun ω => H ω * (∫ z, a z) + rd G h W ω b
  have hMm : Measurable[J] M := ((S.mH.mul_const _).add (S.mr b)).indicator hE
  have hME : ∀ ω ∈ E, M ω = H ω * (∫ z, a z) + h ω b := fun ω hω => by
    simp only [M, indicator_of_mem hω]
    rw [show rd G h W ω b = h ω b from ite_eq_left hω.2]
  have hsum : ∀ᵐ ω ∂P, ω ∈ E → Y G h (a + b) ω = Xc G h g a ω + M ω := by
    filter_upwards [S.mean] with ω h1 hω
    rw [hME ω hω, Y_add]
    simp only [Y, Xc, ite_eq_left hω.1.1]
    rw [h1 hω.1.1 a hω.1.2]; ring
  have hMi : Integrable M P := by
    refine (((S.Y_int (a + b)).sub (S.set.Xc_int a)).indicator (hle _ hE)).congr ?_
    filter_upwards [hsum] with ω h1
    by_cases hω : ω ∈ E
    · rw [indicator_of_mem hω, Pi.sub_apply, h1 hω]; ring
    · simp only [M, indicator_of_notMem hω]
  have hci : Integrable (fun ω => cis (Xc G h g a ω)) P :=
    Integrable.of_bound (measurable_cis.comp (S.set.Xc_meas a)).aestronglyMeasurable 1
      (ae_of_all _ fun ω => (norm_cis _).le)
  have m1 : (0 : Ω → ℝ) =ᵐ[P] P[(inW G W a).indicator (Xc G h g a) | J] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hle ((S.set.Xc_int a).indicator (hle _ hEa))
      (fun _ _ _ => (integrable_zero _ _ _).integrableOn) (fun D hD _ => ?_)
      stronglyMeasurable_zero.aestronglyMeasurable
    rw [setIntegral_indicator (hle _ hEa), mean_in S.set a
      (S.sub _ (hD.inter hEa) fun ω hω => hω.2.1) inter_subset_right]
    simp
  let k : Ω → ℂ := fun ω => ev (gv (points (W ω ⊓ U)) a)
  have hkm : Measurable[J] k := continuous_ev.measurable.comp (S.varW a)
  have hki : Integrable k P := Integrable.of_bound (hkm.mono hle le_rfl).aestronglyMeasurable 1
    (ae_of_all _ fun ω => norm_ev _)
  have m2 : (inW G W a).indicator k =ᵐ[P]
      P[(inW G W a).indicator (fun ω => cis (Xc G h g a ω)) | J] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hle (hci.indicator (hle _ hEa))
      (fun _ _ _ => (hki.indicator (hle _ hEa)).integrableOn) (fun D hD _ => ?_)
      (hkm.indicator hEa).stronglyMeasurable.aestronglyMeasurable
    rw [setIntegral_indicator (hle _ hEa), setIntegral_indicator (hle _ hEa)]
    have h1 := char_in S.set a 1 (S.sub _ (hD.inter hEa) fun ω hω => hω.2.1) inter_subset_right
    simp only [one_mul, one_pow] at h1
    exact h1.symm
  have hA := condExp_add ((S.set.Xc_int a).indicator (hle _ hEa)) hMi J
  have hMc := condExp_of_stronglyMeasurable hle hMm.stronglyMeasurable hMi
  have l1 := local_ae hle hE (S.Y_int (a + b))
    (((S.set.Xc_int a).indicator (hle _ hEa)).add hMi) (hsum.mono fun ω h1 hω => by
      rw [h1 hω, Pi.add_apply, indicator_of_mem hω.1])
  have hcM : AEStronglyMeasurable[J] (fun ω => cis (M ω)) P :=
    (measurable_cis.comp hMm).stronglyMeasurable.aestronglyMeasurable
  have hprod : Integrable (fun ω => cis (M ω) *
      (inW G W a).indicator (fun ω => cis (Xc G h g a ω)) ω) P :=
    (hci.indicator (hle _ hEa)).bdd_mul (hcM.mono hle) (ae_of_all _ fun ω => (norm_cis _).le)
  have l2 := local_ae hle hE (S.Y_cis (a + b)) hprod (hsum.mono fun ω h1 hω => by
    rw [h1 hω, indicator_of_mem hω.1, cis_add, mul_comm])
  have l3 := condExp_bilin_of_aestronglyMeasurable_left (μ := P) (m := J)
    (ContinuousLinearMap.mul ℝ ℂ) hcM hprod (hci.indicator (hle _ hEa))
  filter_upwards [m1, m2, hA, l1, l2, l3] with ω a1 a2 a3 a4 a5 a6 hω
  refine ⟨?_, ?_⟩
  · rw [a4 hω, a3, Pi.add_apply, ← a1, hMc, hME ω hω]; simp
  · have a6' : (P[fun ω => cis (M ω) * (inW G W a).indicator (fun ω => cis (Xc G h g a ω)) ω |
        J]) ω = cis (M ω) *
          (P[(inW G W a).indicator (fun ω => cis (Xc G h g a ω)) | J]) ω := a6
    rw [a5 hω, a6', ← a2, indicator_of_mem hω.1, hME ω hω]

end Exact
end CriticalFK.P1234
