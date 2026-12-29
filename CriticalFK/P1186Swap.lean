import CriticalFK.P1186Record

/-! P1186, part 3: an admissible pair can be exchanged. Only the Markov clause
needs an argument: the integer shift is read from an exterior test. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint TopologicalSpace
open LQGMetric (measurable_distOn_iff measurable_distOn_apply)
open scoped ENNReal Classical
namespace CriticalFK.P1186
open S10 P801

theorem commonPeriod_pos : 0 < commonPeriod := by
  have := P201.gap_pos
  unfold commonPeriod
  positivity

/-- A normalized smooth test near a point. -/
theorem exists_unit_test {y : ℂ} {r : ℝ} (hr : 0 < r) {U : Window}
    (hU : closedBall y r ⊆ points U) :
    ∃ θ : Test U, tsupport θ ⊆ closedBall y r ∧ ∫ z, θ z = 1 := by
  have hb := InteractingSLE.GFF.bumpMass_pos
  have hn : r ^ 2 * InteractingSLE.GFF.bumpMass ≠ 0 := by positivity
  let β : Test U := ⟨InteractingSLE.GFF.bumpFun y r, InteractingSLE.GFF.contDiff_bumpFun y r,
    InteractingSLE.GFF.hasCompactSupport_bumpFun hr,
    (InteractingSLE.GFF.tsupport_bumpFun_subset hr).trans hU⟩
  refine ⟨(r ^ 2 * InteractingSLE.GFF.bumpMass)⁻¹ • β, ?_, ?_⟩
  · exact (closure_mono (Function.support_const_smul_subset _ _)).trans
      (InteractingSLE.GFF.tsupport_bumpFun_subset hr)
  · change ∫ z, (r ^ 2 * InteractingSLE.GFF.bumpMass)⁻¹ * InteractingSLE.GFF.bumpFun y r z = 1
    rw [integral_const_mul, InteractingSLE.GFF.integral_bumpFun hr, inv_mul_cancel₀ hn]

def AlignedRealLift.swap {U V O : Window} {h : Fld U} {k : Fld V}
    (a : AlignedRealLift U V O h k) : AlignedRealLift V U O k h where
  left_le := a.right_le
  right_le := a.left_le
  shift := -a.shift
  eq := by
    refine Lib.N25_2.fld_ext fun φ => ?_
    rw [P38.fieldHeightEquiv_apply, a.eq, P38.fieldHeightEquiv_apply]
    push_cast; ring

theorem lift_test {U V O : Window} {h : Fld U} {k : Fld V} (a : AlignedRealLift U V O h k)
    {D : Window} (hD : D ≤ O) (φ : Test D) :
    restrictField D k φ = restrictField D h φ + (a.shift : ℝ) * commonPeriod * ∫ z, φ z := by
  rw [P1019.aligned_restrict a hD, P38.fieldHeightEquiv_apply]

variable {Ω : Type} {𝒢 𝒦 flags : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

omit mΩ in
theorem measurable_exterior {V D : Window} {h : Ω → Fld V} {φ : Test V}
    (hd : Disjoint (tsupport φ) (points D)) :
    Measurable[exteriorRecord V D h] fun ω => h ω φ := by
  refine measurable_iff_comap_le.2 (le_trans ?_ (le_iSup _ φ))
  rw [ite_eq_left hd]

/-- The shift, as a function of the exterior record. -/
theorem exists_recorded_shift {U V O : Window} (hU : Bornology.IsBounded (points U))
    {h : Ω → Fld U} {k : Ω → Fld V} {G : Set Ω}
    (ha : ∀ᵐ ω ∂P, ω ∈ G → Nonempty (AlignedRealLift U V O (h ω) (k ω)))
    {D : Window} (hD : closure (points D) ⊆ points O) :
    ∃ S : Ω → ℝ, Measurable[flags ⊔ exteriorRecord U D h ⊔ exteriorRecord V D k] S ∧
      ∀ᵐ ω ∂P, ω ∈ G → (∃ n : ℤ, S ω = n * commonPeriod) ∧
        ∀ φ : Test D, restrictField D (k ω) φ = restrictField D (h ω) φ + S ω * ∫ z, φ z := by
  have hDO : D ≤ O := subset_closure.trans hD
  by_cases hO : O ≤ U ∧ O ≤ V
  swap
  · refine ⟨fun _ => 0, measurable_const, ha.mono fun ω hω hG => ?_⟩
    obtain ⟨a⟩ := hω hG
    exact absurd ⟨a.left_le, a.right_le⟩ hO
  have hop : IsOpen (points O \ closure (points D)) := O.isOpen.sdiff isClosed_closure
  rcases (points O \ closure (points D)).eq_empty_or_nonempty with he | ⟨y, hy⟩
  · have hOc : IsClopen (points O) := by
      have : points O = closure (points D) := (sdiff_eq_empty.1 he).antisymm hD
      exact ⟨this ▸ isClosed_closure, O.isOpen⟩
    have hOe : points O = ∅ := (isClopen_iff.1 hOc).resolve_right fun hu =>
      NoncompactSpace.noncompact_univ (X := ℂ) (isCompact_of_isClosed_isBounded isClosed_univ
        (hU.subset (hu ▸ hO.1)))
    refine ⟨fun _ => 0, measurable_const, ae_of_all _ fun ω _ => ⟨⟨0, by simp⟩, fun φ => ?_⟩⟩
    have hφ : φ = 0 := by
      ext z
      exact φ.zero_on_compl fun hz => (hOe ▸ hDO hz : z ∈ (∅ : Set ℂ))
    simp [hφ]
  · obtain ⟨r, hr, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hop.mem_nhds hy)
    obtain ⟨θ, hθ, hθ1⟩ := exists_unit_test hr (hb.trans sdiff_subset : _ ⊆ points O)
    have hsU : (asTest U θ : ℂ → ℝ) = θ := Lib.N2_3.coe_asTest θ (θ.tsupport_subset.trans hO.1)
    have hsV : (asTest V θ : ℂ → ℝ) = θ := Lib.N2_3.coe_asTest θ (θ.tsupport_subset.trans hO.2)
    have hdj : Disjoint (tsupport (θ : ℂ → ℝ)) (points D) := disjoint_left.2 fun z hz hzD =>
      (hb (hθ hz)).2 (subset_closure hzD)
    refine ⟨fun ω => k ω (asTest V θ) - h ω (asTest U θ), ?_, ha.mono fun ω hω hG => ?_⟩
    · exact ((measurable_exterior (by rw [hsV]; exact hdj)).mono le_sup_right le_rfl).sub
        ((measurable_exterior (by rw [hsU]; exact hdj)).mono
          (le_sup_right.trans le_sup_left) le_rfl)
    · obtain ⟨a⟩ := hω hG
      have e : k ω (asTest V θ) - h ω (asTest U θ) = (a.shift : ℝ) * commonPeriod := by
        have := lift_test a le_rfl θ
        rw [Lib.N2_3R.restrictField_apply hO.2, Lib.N2_3R.restrictField_apply hO.1, hθ1] at this
        linarith
      exact ⟨⟨a.shift, e⟩, fun φ => by
        change _ = _ + (k ω (asTest V θ) - h ω (asTest U θ)) * _
        rw [e]; exact lift_test a hDO φ⟩

theorem charGaussian_shift (a b v : ℝ) :
    charGaussian (b + a) v = cis a * charGaussian b v := by
  simp only [cis, charGaussian]
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

/-- A recorded countably valued shift passes through the characters. -/
theorem character_shift [IsProbabilityMeasure P] {𝓕 : MeasurableSpace Ω} (hle : 𝓕 ≤ mΩ)
    {G : Set Ω} {f f' m S : Ω → ℝ} {v I p : ℝ}
    (hf' : Measurable[mΩ] f') (hm : Measurable[𝓕] m)
    (hS : Measurable[𝓕] S) (hv : 0 ≤ v)
    (hG : ∀ᵐ ω ∂P, ω ∈ G → (∃ n : ℤ, S ω = n * p) ∧ f' ω = f ω + S ω * I)
    (hc : ∀ E, MeasurableSet[𝓕] E → E ⊆ G →
      ∫ ω in E, cis (f ω) ∂P = ∫ ω in E, charGaussian (m ω) v ∂P)
    {E : Set Ω} (hE : MeasurableSet[𝓕] E) (hEG : E ⊆ G) :
    ∫ ω in E, cis (f' ω) ∂P = ∫ ω in E, charGaussian (m ω + S ω * I) v ∂P := by
  -- the level sets, made disjoint through the real values of the shift
  let R : Set ℝ := range fun n : ℤ => (n : ℝ) * p
  have hR : R.Countable := countable_range _
  have : Countable R := hR.to_subtype
  let F : R → Set Ω := fun x => E ∩ S ⁻¹' {(x : ℝ)}
  have hFm : ∀ x, MeasurableSet[𝓕] (F x) := fun x =>
    @MeasurableSet.inter Ω 𝓕 _ _ hE (hS (measurableSet_singleton _))
  have hFd : Pairwise (Function.onFun Disjoint F) := fun x y hxy =>
    disjoint_left.2 fun ω h1 h2 => hxy (Subtype.ext (h1.2.symm.trans h2.2))
  have hEF : E =ᵐ[P] ⋃ x, F x := by
    filter_upwards [hG] with ω hω
    refine propext ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨n, hn⟩ := (hω (hEG h)).1
      exact mem_iUnion.2 ⟨⟨S ω, n, hn.symm⟩, h, rfl⟩
    · obtain ⟨x, hx⟩ := mem_iUnion.1 h
      exact hx.1
  have hcis : ∀ u : ℝ, ‖cis u‖ ≤ 1 := fun u => (Complex.norm_exp_ofReal_mul_I u).le
  have hcc : Continuous fun q : ℝ × ℝ => charGaussian q.1 q.2 := by unfold charGaussian; fun_prop
  have hi : ∀ {u : Ω → ℂ}, Measurable[mΩ] u → (∀ ω, ‖u ω‖ ≤ 1) → Integrable u P := fun hu hb =>
    (integrable_const (1 : ℝ)).mono' hu.aestronglyMeasurable (ae_of_all _ hb)
  have i1 : Integrable (fun ω => cis (f' ω)) P :=
    hi (Lib.N27_1Fin.cis_cont.measurable.comp hf') fun ω => hcis _
  have i2 : Integrable (fun ω => charGaussian (m ω + S ω * I) v) P :=
    hi (hcc.measurable.comp ((((hm.mono hle le_rfl).add
      ((hS.mono hle le_rfl).mul_const I))).prodMk measurable_const))
      fun ω => P202.norm_charGaussian_le _ hv
  rw [setIntegral_congr_set hEF, setIntegral_congr_set hEF,
    integral_iUnion (fun x => hle _ (hFm x)) hFd i1.integrableOn,
    integral_iUnion (fun x => hle _ (hFm x)) hFd i2.integrableOn]
  refine tsum_congr fun x => ?_
  have h1 : ∫ ω in F x, cis (f' ω) ∂P = ∫ ω in F x, cis ((x : ℝ) * I) * cis (f ω) ∂P := by
    refine setIntegral_congr_ae (hle _ (hFm x)) (hG.mono fun ω hω hx => ?_)
    rw [(hω (hEG hx.1)).2, show S ω = x from hx.2]
    simp only [cis]
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h2 : ∫ ω in F x, charGaussian (m ω + S ω * I) v ∂P =
      ∫ ω in F x, cis ((x : ℝ) * I) * charGaussian (m ω) v ∂P := by
    refine setIntegral_congr_fun (hle _ (hFm x)) fun ω hx => ?_
    simp only [show S ω = x from hx.2, charGaussian_shift]
  rw [h1, h2, integral_const_mul, integral_const_mul,
    hc _ (hFm x) (inter_subset_left.trans hEG)]

omit mΩ in
theorem measurable_shifted {𝓕 : MeasurableSpace Ω} {D : Window} {S : Ω → ℝ} {g : Ω → Fld D}
    (hS : Measurable S) (hg : Measurable g) :
    Measurable fun ω => P38.fieldHeightEquiv D (S ω) (g ω) := by
  refine measurable_distOn_iff.2 fun φ => ?_
  simp only [P38.fieldHeightEquiv_apply]
  exact ((measurable_distOn_apply φ).comp hg).add (hS.mul_const _)

theorem interiorMarkov_swap [IsProbabilityMeasure P] {U V O : Window}
    (hU : Bornology.IsBounded (points U)) {h : Ω → Fld U} {k : Ω → Fld V} {G : Set Ω}
    (hk : Measurable k) (hOU : O ≤ U) (hOV : O ≤ V)
    (ha : ∀ᵐ ω ∂P, ω ∈ G → Nonempty (AlignedRealLift U V O (h ω) (k ω)))
    (hM : InteriorMarkov flags P U V O h k G) : InteriorMarkov flags P V U O k h G := by
  intro D hDs hD
  obtain ⟨g, hg, hh⟩ := hM D hDs hD
  obtain ⟨S, hS, hSG⟩ := exists_recorded_shift (flags := flags) (P := P) hU ha hD
  rw [sup_right_comm]
  have hDO : D ≤ O := subset_closure.trans hD
  have hDb : Bornology.IsBounded (points D) := hU.subset (hDO.trans hOU)
  have hkD : Measurable fun ω => restrictField D (k ω) :=
    (Lib.N25_2.measurable_restrictField (hDO.trans hOV)).comp hk
  refine ⟨fun ω => P38.fieldHeightEquiv D (S ω) (g ω),
    ⟨hg.le, hkD, measurable_shifted hS hg.gm, measurable_const, hg.success, hg.sub, ?_⟩, ?_⟩
  · intro E hE hEG φ
    simp only [P38.fieldHeightEquiv_apply]
    refine character_shift (p := commonPeriod) (f := fun ω => restrictField D (h ω) φ) hg.le
      ((measurable_distOn_apply φ).comp hkD)
      ((measurable_distOn_apply φ).comp hg.gm) hS ?_
      (hSG.mono fun ω hω hG => ⟨(hω hG).1, (hω hG).2 φ⟩)
      (fun E hE hEG => hg.cond E hE hEG φ) hE hEG
    exact Lib.N30_3FinGl.cov_nonneg (LQGMetric.zbAdmissible_of_isBounded hDb) φ
  · filter_upwards [hh] with ω hω hG
    obtain ⟨v, hv, hv'⟩ := hω hG
    refine ⟨fun z => v z + S ω, fun z hz => (hv z hz).add (InnerProductSpace.harmonicAt_const _),
      fun φ => ?_⟩
    have i1 : Integrable fun z => v z * φ z := Lib.N27_1Fin.integrable_harm
      (fun z hz => (hv z hz).1.continuousAt.continuousWithinAt) φ φ.tsupport_subset
    have i2 : Integrable fun z => S ω * φ z :=
      (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).const_mul _
    simp only [P38.fieldHeightEquiv_apply, add_mul]
    rw [integral_add i1 i2, integral_const_mul, hv' φ]

theorem admissible_swap {U V O : Window} (hU : Bornology.IsBounded (points U))
    (hOU : O ≤ U) (hOV : O ≤ V) {c d : ℝ}
    {h : Ω → Fld U} {k : Ω → Fld V} {T R : Ω → Hierarchy} {G : Set Ω}
    (hp : AdmissiblePair 𝒢 𝒦 flags P U V O c d h k T R G) :
    AdmissiblePair 𝒦 𝒢 flags P V U O d c k h R T G where
  probability := hp.probability
  left := hp.right
  right := hp.left
  left_record := hp.right_record
  right_record := hp.left_record
  left_le := hp.right_le
  right_le := hp.left_le
  flags_le := hp.flags_le
  success := hp.success
  aligned := hp.aligned.mono fun ω hω hG => (hω hG).map AlignedRealLift.swap
  independent := by
    have e : MeasurableSpace.comap (fun ω => (k ω, h ω)) inferInstance =
        MeasurableSpace.comap (fun ω => (h ω, k ω)) inferInstance := by
      refine le_antisymm (measurable_iff_comap_le.1 ?_) (measurable_iff_comap_le.1 ?_)
      · exact measurable_swap.comp (comap_measurable fun ω => (h ω, k ω))
      · exact measurable_swap.comp (comap_measurable fun ω => (k ω, h ω))
    rw [e]; exact hp.independent.symm
  markov := by
    have := hp.probability
    exact interiorMarkov_swap hU hp.right.1 hOU hOV hp.aligned hp.markov

end CriticalFK.P1186
