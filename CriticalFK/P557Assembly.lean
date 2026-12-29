import CriticalFK.P557Family
import CriticalFK.P342Main

/-! P557: assembly of the cover by good rings from the four statements of `P557Kernels` and FieldInputMeasurable. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P557
open CriticalFK.S15 CriticalFK.I01 CriticalFK.P571

/-- Independent pools turn bounds by the lists into a product of functions of the local fields alone. -/
theorem pools_bound {V Φ L E ι : Type} [Fintype ι] [MeasurableSpace V] [MeasurableSpace Φ] [MeasurableSpace L]
    [MeasurableSpace E] {μ : Measure V} [IsFiniteMeasure μ] {ν : Measure E} [IsProbabilityMeasure ν]
    {κ : Kernel V (ι → E)} [IsMarkovKernel κ] {φ : V → Φ} (hφ : AEMeasurable φ μ)
    (hp : (μ ⊗ₘ κ).map (fun v => (φ v.1, v.2)) = (μ.map φ).prod (Measure.pi fun _ => ν))
    {k : ι → V → ℝ≥0∞} (hk : ∀ c, Measurable (k c)) {S : ι → L × E → ℝ≥0∞} (hS : ∀ c, Measurable (S c))
    {ψ : ι → Φ → L} (hψ : ∀ c, Measurable (ψ c)) (hle : ∀ c, ∀ᵐ v ∂μ ⊗ₘ κ, k c v.1 ≤ S c (ψ c (φ v.1), v.2 c))
    {A : Set Φ} (hA : MeasurableSet A) :
    ∫⁻ v, A.indicator 1 (φ v) * ∏ c, k c v ∂μ ≤ ∫⁻ v, A.indicator 1 (φ v) * ∏ c, ∫⁻ p, S c (ψ c (φ v), p) ∂ν ∂μ := by
  have hfst : (μ ⊗ₘ κ).map Prod.fst = μ := Measure.fst_compProd μ κ
  have h1A : Measurable (A.indicator (1 : Φ → ℝ≥0∞)) := measurable_one.indicator hA
  have hφ' : AEMeasurable (fun v : V × (ι → E) => φ v.1) (μ ⊗ₘ κ) :=
    AEMeasurable.comp_aemeasurable (g := φ) (by rw [hfst]; exact hφ) measurable_fst.aemeasurable
  have hG : AEMeasurable (fun v => A.indicator 1 (φ v) * ∏ c, k c v) μ :=
    (h1A.comp_aemeasurable hφ).mul (Finset.measurable_fun_prod _ fun c _ => hk c).aemeasurable
  let H : Φ × (ι → E) → ℝ≥0∞ := fun q => A.indicator 1 q.1 * ∏ c, S c (ψ c q.1, q.2 c)
  have hSc : ∀ c, Measurable fun q : Φ × (ι → E) => S c (ψ c q.1, q.2 c) := fun c =>
    (hS c).comp (((hψ c).comp measurable_fst).prodMk ((measurable_pi_apply c).comp measurable_snd))
  have hH : Measurable H := (h1A.comp measurable_fst).mul (Finset.measurable_fun_prod _ fun c _ => hSc c)
  have hR : Measurable fun f : Φ => A.indicator 1 f * ∏ c, ∫⁻ p, S c (ψ c f, p) ∂ν :=
    h1A.mul (Finset.measurable_fun_prod _ fun c _ =>
      ((hS c).comp (((hψ c).comp measurable_fst).prodMk measurable_snd)).lintegral_prod_right')
  calc _ = ∫⁻ v, A.indicator 1 (φ v.1) * ∏ c, k c v.1 ∂μ ⊗ₘ κ := by
        conv_lhs => rw [← hfst]
        exact lintegral_map' (by rw [hfst]; exact hG) measurable_fst.aemeasurable
    _ ≤ ∫⁻ v, H (φ v.1, v.2) ∂μ ⊗ₘ κ := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_all_iff.2 hle] with v hv
        exact mul_le_mul_right (Finset.prod_le_prod fun c _ => hv c) _
    _ = ∫⁻ q, H q ∂(μ.map φ).prod (Measure.pi fun _ => ν) := by
        rw [← hp, lintegral_map' hH.aemeasurable (hφ'.prodMk measurable_snd.aemeasurable)]
    _ = ∫⁻ f, A.indicator 1 f * ∏ c, ∫⁻ p, S c (ψ c f, p) ∂ν ∂μ.map φ := by
        rw [lintegral_prod _ hH.aemeasurable]
        refine lintegral_congr fun f => ?_
        have h3 : ∀ c, Measurable fun p => S c (ψ c f, p) := fun c => (hS c).comp measurable_prodMk_left
        change ∫⁻ p, A.indicator 1 f * ∏ c, S c (ψ c f, p c) ∂(Measure.pi fun _ : ι => ν) = _
        have h4 : Measurable fun p : ι → E => ∏ c, S c (ψ c f, p c) :=
          Finset.measurable_fun_prod _ fun c _ => (h3 c).comp (measurable_pi_apply c)
        rw [lintegral_const_mul _ h4, lintegral_pi_prod ν (fun c p => S c (ψ c f, p)) h3]
    _ = _ := lintegral_map' hR.aemeasurable hφ

/-- The bound which depends on the local fields only. -/
def fieldBad (C : S14.AtomCatalogue (LocalPair ringWindow × Seeds) (ℕ → ProbabilityMeasure LocalProfiles))
    (D : Set LocalProfiles) (e : ℕ) (f : LocalPair ringWindow) : ℝ≥0∞ := ∫⁻ p, listBad C D e (f, p) ∂seedsLaw

theorem gauge_mass (U : Window) (R : ℝ) : prototypePairLaw U R univ ≤ 1 := by
  have := P342.exterior_prob R
  have hm : Measurable (S15.gaugePair U) := P342.measurable_gaugePair U
  rw [prototypePairLaw, Measure.map_apply hm MeasurableSet.univ]
  exact prob_le_one

section
variable {Ω : Type} [MeasurableSpace Ω]

/-- The means of the bounds are small at the prototype, for all members whose level is small while ∞ is on the red side. -/
theorem small_fieldBad (hF : FieldInputMeasurable) (hL : SurfaceLocalClass) {x : ℕ → RawSurfaceData Ω}
    {T : ℕ → CostUnits} (hx : IsSurfaceFamily x T) [∀ e, IsFiniteMeasure (fieldLaw (x e))]
    {C : S14.AtomCatalogue (LocalPair ringWindow × Seeds) (ℕ → ProbabilityMeasure LocalProfiles)}
    {κ : Kernel FieldInput (Unit → Seeds)} (hκ : IsPools (x 0) κ)
    (hC : IsAtomLaw (((inputLaw (x 0)).restrict {v | onRed v}) ⊗ₘ κ) protoData (fun v => protoVector x T v.1) C)
    (hac : (((inputLaw (x 0)) ⊗ₘ κ).map protoData).restrict {l | 0 < C.count l} ≪
      (((inputLaw (x 0)).restrict {v | onRed v}) ⊗ₘ κ).map protoData)
    {D : Set LocalProfiles} (hD : MeasurableSet D) {q : ℝ≥0∞} (hq : 0 < q)
    (hq' : q ≠ ∞) : ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ e, ∫⁻ v in {v | onRed v}, protoKernel (x e) (T e) v D ∂inputLaw (x 0) ≤ δ →
      ∫⁻ f, fieldBad C D e f ∂prototypePairLaw ringWindow 4 ≤ q := by
  obtain ⟨hP, -, hin, hfm, -⟩ := hF .free Ω (x 0) (hx 0).1 .marks (by decide)
  have hPi : IsProbabilityMeasure (inputLaw (x 0)) := (Measure.isProbabilityMeasure_map_iff hin).2 hP
  obtain ⟨hMk, hpool⟩ := hκ
  let μ := inputLaw (x 0)
  let ν := μ.restrict {v | onRed v}
  let φ : FieldInput → PlaneField × S10.AuxiliaryField := chartFields
  let ρ := μ.map fun v => protoPair (φ v)
  have hpφ : AEMeasurable (fun v => protoPair (φ v)) μ := protoPair_measurable.comp_aemeasurable hfm
  have hfst : (μ ⊗ₘ κ).map Prod.fst = μ := Measure.fst_compProd μ κ
  have hfst' : (ν ⊗ₘ κ).map Prod.fst = ν := Measure.fst_compProd ν κ
  have hφ' : AEMeasurable (fun v : FieldInput × (Unit → Seeds) => φ v.1) (μ ⊗ₘ κ) :=
    AEMeasurable.comp_aemeasurable (g := φ) (by rw [hfst]; exact hfm) measurable_fst.aemeasurable
  have hev : Measurable fun p : Unit → Seeds => p () := measurable_pi_apply ()
  have hl : AEMeasurable protoData (μ ⊗ₘ κ) :=
    (protoPair_measurable.comp_aemeasurable hφ').prodMk (hev.comp measurable_snd).aemeasurable
  have hl' : AEMeasurable protoData (ν ⊗ₘ κ) :=
    hl.mono_ac (Measure.AbsolutelyContinuous.compProd_left Measure.restrict_le_self.absolutelyContinuous κ)
  -- the pool of the prototype is independent of its fields
  have hlaw : (μ ⊗ₘ κ).map protoData = ρ.prod seedsLaw := by
    have h1 : protoData = (Prod.map protoPair fun p : Unit → Seeds => p ()) ∘ fun v => (φ v.1, v.2) := rfl
    have h2 : (Measure.pi fun _ : Unit => seedsLaw).map (fun p => p ()) = seedsLaw :=
      (measurePreserving_eval (fun _ : Unit => seedsLaw) ()).map_eq
    rw [h1, ← AEMeasurable.map_map_of_aemeasurable (protoPair_measurable.prodMap hev).aemeasurable
      (hφ'.prodMk measurable_snd.aemeasurable), hpool, ← Measure.map_prod_map _ _ protoPair_measurable hev, h2]
    congr 1
    exact AEMeasurable.map_map_of_aemeasurable protoPair_measurable.aemeasurable hfm
  have hy : Measurable fun v : FieldInput × (Unit → Seeds) => protoVector x T v.1 :=
    measurable_pi_iff.2 fun e =>
      Measurable.subtype_mk ((protoKernel (x e) (T e)).measurable.comp measurable_fst)
  have hlb : ∀ e, Measurable (listBad C D e) := fun e => measurable_listBad hC.1 hD e
  have hfin : IsFiniteMeasure (prototypePairLaw ringWindow 4) := ⟨(gauge_mass _ _).trans_lt ENNReal.one_lt_top⟩
  have hS : MeasurableSet {l | 0 < C.count l} := measurableSet_lt measurable_const hC.1.1
  have hγ : ((prototypePairLaw ringWindow 4).prod seedsLaw).restrict {l | 0 < C.count l} ≪ (ν ⊗ₘ κ).map protoData := by
    refine (Measure.AbsolutelyContinuous.restrict ?_ _).trans hac
    rw [hlaw]
    exact ((hL Ω (x 0) (hx 0).1).1).prod Measure.AbsolutelyContinuous.rfl
  have hγ1 : ((prototypePairLaw ringWindow 4).prod seedsLaw).restrict {l | 0 < C.count l} univ ≤ 1 := by
    refine (Measure.restrict_apply_univ _).le.trans ((measure_mono (subset_univ _)).trans ?_)
    rw [← univ_prod_univ, Measure.prod_prod]
    exact mul_le_one' (gauge_mass _ _) prob_le_one
  obtain ⟨η, hη, hsmall⟩ := small_mean hγ1 hγ hq hq'
  have hη' : 0 < min η 1 := lt_min hη one_pos
  have hη2 : 0 < min η 1 / 2 := ENNReal.half_pos hη'.ne'
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ((ν ⊗ₘ κ).map protoData) (C.truncationBad N ((N : ℝ≥0∞) + 1)⁻¹) < min η 1 / 2 := by
    have hbig := fun n => P326.big_measurable hC.1 n
    have h0 : ((ν ⊗ₘ κ).map protoData) (⋂ n, P326.big C n) = 0 := by
      rw [Measure.map_apply_of_aemeasurable hl' (MeasurableSet.iInter hbig)]
      refine measure_mono_null (fun v hv hval => P326.not_mem_big hval hv) (ae_iff.mp hC.2.1)
    have hfl : IsFiniteMeasure ((ν ⊗ₘ κ).map protoData) := inferInstance
    have ht := tendsto_measure_iInter_atTop (μ := (ν ⊗ₘ κ).map protoData) (fun n => (hbig n).nullMeasurableSet)
      (P326.big_antitone C) ⟨0, measure_ne_top _ _⟩
    rw [h0] at ht
    obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hη2)).exists
    exact ⟨n, (measure_mono (P326.bad_subset C n)).trans_lt hn⟩
  set d : ℝ≥0∞ := ((N : ℝ≥0∞) + 1)⁻¹
  have hd0 : 0 < d := ENNReal.inv_pos.2 (by finiteness)
  have hdt : d < ∞ := ENNReal.inv_lt_top.2 (by positivity)
  refine ⟨d * (min η 1 / 2), ENNReal.mul_pos hd0.ne' hη2.ne', fun e he => ?_⟩
  -- the bound vanishes where the list is empty
  have h5 : ∫⁻ f, fieldBad C D e f ∂prototypePairLaw ringWindow 4 =
      ∫⁻ l, listBad C D e l ∂((prototypePairLaw ringWindow 4).prod seedsLaw).restrict {l | 0 < C.count l} := by
    rw [setLIntegral_eq_of_support_subset fun l hl => ?_, lintegral_prod _ (hlb e).aemeasurable]
    · rfl
    · by_contra hc
      have h0 : C.count l = 0 := Nat.eq_zero_of_not_pos hc
      exact hl (by simp [listBad, h0])
  rw [h5]
  refine hsmall _ (hlb e) (fun l => min_le_left _ _) ?_
  have h4 := mean_listBad hC hl' hy.aemeasurable hD e N hd0 hdt
  have h6 : ∫⁻ v, (protoVector x T v.1 e : Measure LocalProfiles) D ∂ν ⊗ₘ κ =
      ∫⁻ v, protoKernel (x e) (T e) v D ∂ν := by
    conv_rhs => rw [← hfst']
    rw [lintegral_map (Kernel.measurable_coe _ hD) measurable_fst]
    rfl
  rw [lintegral_map' (hlb e).aemeasurable hl']
  refine h4.trans ?_
  rw [h6]
  calc _ ≤ min η 1 / 2 + d⁻¹ * (d * (min η 1 / 2)) := by gcongr
    _ = min η 1 := by rw [← mul_assoc, ENNReal.inv_mul_cancel hd0.ne' hdt.ne, one_mul, ENNReal.add_halves]
    _ ≤ η := min_le_left _ _

end
end CriticalFK.P557
