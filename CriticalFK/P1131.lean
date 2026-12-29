import CriticalFK.P1074Plan
import CriticalFK.P204SlitGaussian
import IGBlueprint.Lib.N46_2FinSiA
import IGBlueprint.Lib.N30_4FinMix

/-! P1131: the mean of the full intersection kernel, read on one fixed test,
is the aligned height of the contained right cell. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1131
open S10 P801 P1074

/-- A recorded integer shift may be added to the variable and its mean:
split the event over the countably many values of the integer. -/
theorem scalarLaw_shift {Ω : Type} {ℬ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hℬ : ℬ ≤ mΩ) {C : Set Ω}
    {Y g q : Ω → ℝ} {N : Ω → ℤ} (hY : Measurable Y) (hg : Measurable g) (hq : Measurable q)
    (hN : Measurable[ℬ] N) (hq0 : ∀ᵐ ω ∂P, ω ∈ C → 0 ≤ q ω)
    (h : ScalarLawOn ℬ P C Y g q) (c : ℝ) :
    ScalarLawOn ℬ P C (fun ω => Y ω + N ω * c) (fun ω => g ω + N ω * c) q := by
  intro E hE hEC t
  have hNm : Measurable fun ω => (N ω : ℝ) :=
    (measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp (hN.mono hℬ le_rfl)
  let S : ℤ → Set Ω := fun n => E ∩ N ⁻¹' {n}
  have hS : ∀ n, MeasurableSet[ℬ] (S n) := fun n => hE.inter (hN (measurableSet_singleton n))
  have hSm : ∀ n, MeasurableSet (S n) := fun n => hℬ _ (hS n)
  have hd : Pairwise (Function.onFun Disjoint S) := by
    intro i j hij
    refine Set.disjoint_left.2 fun ω hi hj => hij ?_
    exact (show N ω = i from hi.2).symm.trans hj.2
  have hU : ⋃ n, S n = E := by
    ext ω
    simp only [S, mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff]
    exact ⟨fun ⟨_, h⟩ => h.1, fun h => ⟨N ω, h, rfl⟩⟩
  have hcm : Measurable cis := by
    unfold cis
    fun_prop
  have hi1 : IntegrableOn (fun ω => cis (t * (Y ω + N ω * c))) (⋃ n, S n) P := by
    refine Integrable.of_bound
      (hcm.comp ((hY.add (hNm.mul_const c)).const_mul t)).aestronglyMeasurable 1
      (ae_of_all _ fun ω => ?_)
    unfold cis
    rw [Complex.norm_exp_ofReal_mul_I]
  have hi2 : IntegrableOn
      (fun ω => charGaussian (t * (g ω + N ω * c)) (t ^ 2 * q ω)) (⋃ n, S n) P := by
    refine Integrable.of_bound (Lib.N30_4Fin.measurable_charGaussian
      ((hg.add (hNm.mul_const c)).const_mul t) (hq.const_mul _)).aestronglyMeasurable 1 ?_
    rw [hU, ae_restrict_iff' (hℬ _ hE)]
    filter_upwards [hq0] with ω h0 hω
    exact P202.norm_charGaussian_le _ (mul_nonneg (sq_nonneg t) (h0 (hEC hω)))
  have h1 := hasSum_integral_iUnion hSm hd hi1
  have h2 := hasSum_integral_iUnion hSm hd hi2
  rw [hU] at h1 h2
  refine h1.unique ?_
  convert h2 using 1
  funext n
  have e1 : (∫ ω in S n, cis (t * (Y ω + N ω * c)) ∂P) =
      (∫ ω in S n, cis (t * Y ω) ∂P) * cis (t * (n * c)) := by
    rw [← integral_mul_const]
    refine setIntegral_congr_fun (hSm n) fun ω hω => ?_
    have hn : N ω = n := hω.2
    simp only [hn, mul_add, P204.cis_add_const]
  have e2 : (∫ ω in S n, charGaussian (t * (g ω + N ω * c)) (t ^ 2 * q ω) ∂P) =
      (∫ ω in S n, charGaussian (t * g ω) (t ^ 2 * q ω) ∂P) * cis (t * (n * c)) := by
    rw [← integral_mul_const]
    refine setIntegral_congr_fun (hSm n) fun ω hω => ?_
    have hn : N ω = n := hω.2
    simp only [hn, mul_add, P204.charGaussian_add_const]
  rw [e1, e2, h (S n) (hS n) (inter_subset_left.trans hEC) t]

theorem greenCov_smul {U A : Window} (hU : LQGMetric.ZBAdmissible U) (hA : A ≤ U) (t : ℝ)
    (φ : Test U) : greenCov (points A) (t • φ : Test U) (t • φ : Test U) =
      t ^ 2 * greenCov (points A) φ φ := by
  rw [Lib.N26_1Fin.greenCov_smul_left hU hA, Lib.N26_1Fin.greenCov_comm hU hA φ (t • φ),
    Lib.N26_1Fin.greenCov_smul_left hU hA]
  ring

/-- One fixed test of a full record, on a subevent where the variance has
the version `q`. -/
theorem scalarLaw_of_record {Ω : Type} {ℬ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {U : Window} (hU : LQGMetric.ZBAdmissible U) {G C : Set Ω}
    {h g : Ω → Fld U} {O : Ω → Window} (hr : FullRecordOn ℬ P U G h g O) (hCG : C ⊆ G)
    (φ : Test U) {q : Ω → ℝ}
    (hq : ∀ᵐ ω ∂P, ω ∈ C → greenCov (points (O ω)) φ φ = q ω) :
    ScalarLawOn ℬ P C (fun ω => h ω φ) (fun ω => g ω φ) q := by
  intro E hE hEC t
  have e1 : ∀ T : Fld U, T (t • φ) = t * T φ := fun T => by rw [map_smul]; rfl
  have h1 := hr.cond E hE (hEC.trans hCG) (t • φ)
  simp only [e1] at h1
  rw [h1]
  refine setIntegral_congr_ae (hr.le _ hE) ?_
  filter_upwards [hq, hr.sub] with ω hq hs hω
  rw [greenCov_smul hU (hs (hCG (hEC hω))), hq (hEC hω)]

/-- The two field values on a test supported in the overlap. -/
theorem lift_apply {U V O : Window} {h : Fld U} {k : Fld V} (a : AlignedRealLift U V O h k)
    (φ : Test U) (hφ : tsupport φ ⊆ points O) :
    k (asTest V φ) = h φ + (a.shift : ℝ) * (commonPeriod * ∫ z, φ z) := by
  have hc : ⇑(asTest O φ) = ⇑φ := Lib.N2_3.coe_asTest φ hφ
  have h1 := congrArg (fun T : Fld O => T (asTest O φ)) a.eq
  simp only [P38.fieldHeightEquiv_apply, Lib.N2_3R.restrictField_apply a.left_le,
    Lib.N2_3R.restrictField_apply a.right_le, hc, Lib.N2_3.asTest_self] at h1
  rw [h1]
  ring

theorem measurable_state {Ω : Type} (T : Ω → Hierarchy) (s : Address) :
    Measurable[stateRecord T s] (fun ω => ((T ω).state s, (T ω).2.2 s)) :=
  comap_measurable _

theorem measurable_window {Ω : Type} (T : Ω → Hierarchy) (s : Address) :
    Measurable[stateRecord T s] (fun ω => nodeWindow (T ω) s) :=
  (measurable_fst.comp measurable_fst).comp (measurable_state T s)

theorem measurable_height {Ω : Type} (T : Ω → Hierarchy) (s : Address) :
    Measurable[stateRecord T s] (fun ω => nodeHeight (T ω) s) :=
  (measurable_snd.comp measurable_fst).comp (measurable_state T s)

theorem measurableSet_active {Ω : Type} (T : Ω → Hierarchy) (s : Address) :
    MeasurableSet[stateRecord T s] {ω | (T ω).active s} :=
  (measurable_snd.comp (measurable_state T s)) (measurableSet_singleton true)

theorem testedMean_of (hk : CellScalars) (hr : RetainedRigidity) (hn : ShiftReadout) :
    TestedMean := by
  intro Ω 𝒢 𝒦 flags mΩ P U V O hU hV c d h k T R G hp s t g v hv φ
  have := hp.probability
  by_cases hφV : tsupport φ ⊆ points V
  swap
  · refine ae_of_all _ fun ω hω a _ hs => (hφV ?_).elim
    exact hs.trans (hω.2.2.2.2.trans a.right_le)
  obtain ⟨N, hN, hNa⟩ := hn Ω 𝒢 𝒦 flags P U V O hU hV c d h k T R G hp s t g v hv
  obtain ⟨q, hq, hqv, hql⟩ := hk Ω P V hV d k R hp.right t (asTest V φ)
  have hc : ⇑(asTest V φ) = ⇑φ := Lib.N2_3.coe_asTest φ hφV
  rw [hc] at hqv hql
  have hℬ := hv.1.le
  have hT : stateRecord T s ≤ jointCellRecord flags U V h k T R s t :=
    (stateRecord_le_cellRecord U h T s).trans (le_sup_right.trans le_sup_left)
  have hR : stateRecord R t ≤ jointCellRecord flags U V h k T R s t :=
    (stateRecord_le_cellRecord V k R t).trans le_sup_right
  let A : Set Ω := {ω | (R ω).active t ∧ tsupport φ ⊆ points (nodeWindow (R ω) t)}
  let C : Set Ω := cellEvent O G T R s t ∩
    ({ω | nodeWindow (R ω) t ≤ nodeWindow (T ω) s} ∩ A)
  have hA : MeasurableSet[stateRecord R t] A :=
    (measurableSet_active R t).inter ((measurable_window R t)
      (Lib.N2_3.measurableSet_subset_window φ.hasCompactSupport.isCompact))
  have hle : MeasurableSet[jointCellRecord flags U V h k T R s t] {ω | nodeWindow (R ω) t ≤ nodeWindow (T ω) s} :=
    (((measurable_window R t).mono hR le_rfl).prodMk
      ((measurable_window T s).mono hT le_rfl)) Lib.N46_2Fin.meas_lew
  have hC : MeasurableSet[jointCellRecord flags U V h k T R s t] C := hv.1.success.inter (hle.inter (hR _ hA))
  have hCA : C ⊆ A := fun ω hω => hω.2.2
  have hq0 : ∀ᵐ ω ∂P, ω ∈ A → 0 ≤ q ω := by
    filter_upwards [hqv] with ω hω ha
    exact (hω ha.1).2
  have hgm : Measurable[jointCellRecord flags U V h k T R s t] fun ω => g ω φ :=
    (LQGMetric.measurable_distOn_apply φ).comp hv.1.gm
  have hhm : Measurable fun ω => h ω φ :=
    (LQGMetric.measurable_distOn_apply φ).comp hv.1.hm
  have hkm : Measurable fun ω => k ω (asTest V φ) :=
    (LQGMetric.measurable_distOn_apply _).comp hp.right.1
  have hNr : Measurable[jointCellRecord flags U V h k T R s t] fun ω => (N ω : ℝ) :=
    (measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp hN
  have hl : ScalarLawOn (jointCellRecord flags U V h k T R s t) P C (fun ω => h ω φ) (fun ω => g ω φ) q := by
    refine scalarLaw_of_record (LQGMetric.zbAdmissible_of_isBounded hU.2) hv.1 inter_subset_left φ ?_
    filter_upwards [hqv] with ω hω hωC
    rw [inf_eq_right.mpr hωC.2.1, (hω hωC.2.2.1).1]
  have hl' := scalarLaw_shift hℬ hhm (hgm.mono hℬ le_rfl) (hq.mono (hR.trans hℬ) le_rfl) hN
    (hq0.mono fun ω h0 hω => h0 (hCA hω)) hl (commonPeriod * ∫ z, φ z)
  have hm := hr Ω (stateRecord R t) (jointCellRecord flags U V h k T R s t) P hR hℬ A C _ _ _ _ q hA hC hCA hkm
    (hhm.add ((hNr.mono hℬ le_rfl).mul_const _)) ((measurable_height R t).mul_const _)
    (hgm.add (hNr.mul_const _)) hq hq0 hql hl' ?_
  · filter_upwards [hm, hNa] with ω hm hNa hω a hle hs
    have h1 : nodeHeight (R ω) t * ∫ z, φ z =
        g ω φ + (N ω : ℝ) * (commonPeriod * ∫ z, φ z) := hm ⟨hω, hle, hω.2.2.1, hs⟩
    rw [hNa hω hle a] at h1
    rw [AlignedRealLift.alignedHeight]
    linear_combination -h1
  · filter_upwards [hNa, hp.aligned] with ω hNa hal hω
    obtain ⟨a⟩ := hal hω.1.1
    change k ω (asTest V φ) = h ω φ + (N ω : ℝ) * (commonPeriod * ∫ z, φ z)
    rw [hNa hω.1 hω.2.1 a]
    exact lift_apply a φ (hω.2.2.2.trans hω.1.2.2.2.2)

/-- The assigned gap. The scalar interfaces are its own premises. -/
theorem Gap4_of : CriticalFK.P1074.Gap4 :=
  fun _ hk hr hn => testedMean_of hk hr hn

end CriticalFK.P1131
