import CriticalFK.P38BoundaryAlignment
import CriticalFK.P206NoiseBoundary

/-! P1188: countably many angular sleeve tests in one measurable disk chart
of a random cell. The readings are jointly measurable in the cell and the
field; a constant-boundary field has the constant reading, and a centred
Gaussian field with a smaller covariance has the reading zero. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Metric IGBlueprint
open SupercriticalConformalCovariance
open scoped Classical ENNReal
namespace CriticalFK.P1188
open S10 P205 P38 MoT.S05M2 IGBlueprint.Lib IGBlueprint.Lib.N79_1Cmn

/-- Countably many angular tests, dense (uniformly, with the support kept in
the same rational interval) among all of them. -/
theorem exists_tests : ∃ Ψ : Set (ℝ → ℝ), Ψ.Countable ∧ (∀ ψ ∈ Ψ, AngularTest ψ) ∧
    ∀ p q : ℚ, ∀ ψ : ℝ → ℝ, AngularTest ψ → tsupport ψ ⊆ Icc (p : ℝ) q → ∀ ε > 0,
      ∃ χ ∈ Ψ, tsupport χ ⊆ Icc (p : ℝ) q ∧ ∀ t, |ψ t - χ t| ≤ ε := by
  let J := Icc (-Real.pi) Real.pi
  let S : ℚ × ℚ → Set {ψ : ℝ → ℝ // Continuous ψ} := fun i =>
    {ψ | AngularTest ψ.1 ∧ tsupport ψ.1 ⊆ Icc (i.1 : ℝ) i.2}
  let r : {ψ : ℝ → ℝ // Continuous ψ} → C(J, ℝ) := fun ψ =>
    ⟨fun t => ψ.1 t, ψ.2.comp continuous_subtype_val⟩
  have hS (i : ℚ × ℚ) : ∃ T : Set {ψ : ℝ → ℝ // Continuous ψ}, T ⊆ S i ∧ T.Countable ∧
      r '' S i ⊆ closure (r '' T) := by
    obtain ⟨C, hC, hCc, hCd⟩ :=
      (TopologicalSpace.IsSeparable.of_separableSpace (r '' S i)).exists_countable_dense_subset
    have := hCc.to_subtype
    choose g hg hg' using fun c : C => hC c.2
    have he : r '' range g = C := by
      rw [← range_comp]
      ext c
      exact ⟨fun ⟨x, hx⟩ => by rw [← hx, Function.comp_apply, hg']; exact x.2,
        fun hc => ⟨⟨c, hc⟩, hg' ⟨c, hc⟩⟩⟩
    exact ⟨range g, range_subset_iff.2 hg, countable_range g, he.symm ▸ hCd⟩
  choose T hT hTc hTd using hS
  refine ⟨⋃ i, Subtype.val '' T i, countable_iUnion fun i => (hTc i).image _, ?_, ?_⟩
  · intro ψ hψ
    obtain ⟨i, χ, hχ, rfl⟩ := mem_iUnion.1 hψ
    exact (hT i hχ).1
  · intro p q ψ hψ hs ε hε
    obtain ⟨_, ⟨χ, hχ, rfl⟩, hd⟩ := Metric.mem_closure_iff.1
      (hTd (p, q) ⟨⟨ψ, hψ.1.continuous⟩, ⟨hψ, hs⟩, rfl⟩) ε hε
    refine ⟨χ.1, mem_iUnion.2 ⟨(p, q), χ, hχ, rfl⟩, (hT _ hχ).2, fun t => ?_⟩
    by_cases ht : t ∈ J
    · have := (ContinuousMap.dist_apply_le_dist (⟨t, ht⟩ : J)).trans hd.le
      simpa [r, Real.dist_eq] using this
    · have h0 : ∀ χ : ℝ → ℝ, AngularTest χ → χ t = 0 := fun χ hχ =>
        image_eq_zero_of_notMem_tsupport fun h => ht (Ioo_subset_Icc_self (hχ.2.2 h))
      rw [h0 _ hψ, h0 _ (hT _ hχ).1, sub_zero, abs_zero]
      exact hε.le

def tests : Set (ℝ → ℝ) := exists_tests.choose
theorem tests_countable : tests.Countable := exists_tests.choose_spec.1
theorem tests_angular : ∀ ψ ∈ tests, AngularTest ψ := exists_tests.choose_spec.2.1
theorem tests_dense : ∀ p q : ℚ, ∀ ψ : ℝ → ℝ, AngularTest ψ → tsupport ψ ⊆ Icc (p : ℝ) q →
    ∀ ε > 0, ∃ χ ∈ tests, tsupport χ ⊆ Icc (p : ℝ) q ∧ ∀ t, |ψ t - χ t| ≤ ε :=
  exists_tests.choose_spec.2.2

theorem rmap_conformal {U : Window} {z : ℂ} (h : Disky U z) :
    IsConformalBijection (rmap U z) (points dWin) (points (cpt U z)) := by
  rw [P205.points_dWin]
  exact (rmap_norm h).1

theorem rinv_rmap {U : Window} {z : ℂ} (h : Disky U z) {w : ℂ} (hw : w ∈ points dWin) :
    rinv U z (rmap U z w) = w := (rinv_props h).2.1 w (by rwa [P205.points_dWin] at hw)

/-- The field in the normalized disk chart of the component of `z`. -/
def chartField {U : Window} (E : Window) (z : ℂ) (X : Fld U) : Fld dWin :=
  pullAdd dWin (rmap E z) (fun _ => 0) X

theorem measurable_chartField (V : Window) (z : ℂ) :
    Measurable (fun p : ChartDomain V z × Fld V => chartField p.1.val z p.2) := by
  let F (U : ChartDomain V z) := rmap U.val z
  let G (U : ChartDomain V z) := rinv U.val z
  have hc (U : ChartDomain V z) := rmap_conformal U.property.2
  apply N4_6FieldRandom.measurable_pullAdd_family
    (F := F) (G := G) (fun U => (hc U).1) (fun U => (hc U).2.injOn)
    (fun U w hw => U.property.1 (cpt_sub _ _ ((hc U).2.mapsTo hw)))
    (fun _ => continuousOn_const)
  · exact fun U w hw => rinv_rmap U.property.2 hw
  · intro w
    have he : {U : ChartDomain V z | w ∈ F U '' points dWin} =
        {U : ChartDomain V z | w ∈ points (cpt U.val z)} := by
      ext U
      change w ∈ rmap U.val z '' points dWin ↔ _
      rw [(hc U).2.image_eq]
      rfl
    rw [he]
    exact ((meas_cpt.comp (measurable_subtype_coe.prodMk measurable_const)).prodMk
      measurable_const) meas_mem
  · intro w
    exact meas_rinv'.comp ((measurable_subtype_coe.prodMk measurable_const).prodMk measurable_const)
  · exact measurable_const

theorem chartField_restrict {V U : Window} (hUV : U ≤ V) {z : ℂ} (hz : Disky U z) (k : Fld V) :
    chartField U z (restrictField U k) = chartField U z k := by
  have hf := rmap_conformal hz
  have hm : MapsTo (rmap U z) (points dWin) (points U) :=
    fun w hw => cpt_sub U z (hf.2.mapsTo hw)
  unfold chartField
  rw [← N21_2.pullAdd_id_restrict hUV,
    N4_6FieldCompose.pullAdd_comp differentiableOn_id (injOn_id _)
      (show MapsTo id (points U) (points V) from hUV) continuousOn_const
      hf.1 hf.2.injOn hm continuousOn_const]
  simp only [Function.id_comp, zero_add]

/-- All sleeve readings in the canonical charts have the limit `c`. -/
def Reads {U : Window} (E : Window) (c : ℝ) (X : Fld U) : Prop :=
  ∀ m : ℕ, Disky E (rationalPoint m) → ∀ ψ ∈ tests,
    Tendsto (fun n => chartField E (rationalPoint m) X (sleeveTest n ψ)) atTop
      (𝓝 (c * ∫ t, ψ t))

theorem reads_restrict {U E : Window} (hE : E ≤ U) {c : ℝ} {X : Fld U} :
    Reads E c (restrictField E X) ↔ Reads E c X := by
  refine forall_congr' fun m => forall_congr' fun hm => ?_
  rw [chartField_restrict hE hm]

theorem measurableSet_reads (V : Window) :
    MeasurableSet {p : Window × ℝ × Fld V | p.1 ≤ V ∧ Reads p.1 p.2.1 p.2.2} := by
  have hle : MeasurableSet {p : Window × ℝ × Fld V | p.1 ≤ V} :=
    measurable_fst (N25_1.measurableSet_le_window V)
  have hn (m : ℕ) (ψ : ℝ → ℝ) : MeasurableSet {p : Window × ℝ × Fld V | p.1 ≤ V ∧
      (Disky p.1 (rationalPoint m) →
        Tendsto (fun n => chartField p.1 (rationalPoint m) p.2.2 (sleeveTest n ψ)) atTop
          (𝓝 (p.2.1 * ∫ t, ψ t)))} := by
    let z := rationalPoint m
    let E : Set (Window × ℝ × Fld V) := {p | p.1 ≤ V ∧ Disky p.1 z}
    have hE : MeasurableSet E := hle.inter ((measurable_fst.prodMk measurable_const) meas_disky)
    let F (p : E) : ChartDomain V z × Fld V := (⟨p.val.1, p.property⟩, p.val.2.2)
    have hF : Measurable F :=
      (measurable_subtype_coe.fst.subtype_mk).prodMk measurable_subtype_coe.snd.snd
    have hB : MeasurableSet {p : E |
        Tendsto (fun n => chartField p.val.1 z p.val.2.2 (sleeveTest n ψ) -
          p.val.2.1 * ∫ t, ψ t) atTop (𝓝 0)} :=
      measurableSet_tendsto (𝓝 0) fun n =>
        ((LQGMetric.measurable_distOn_apply _).comp ((measurable_chartField V z).comp hF)).sub
          (measurable_subtype_coe.snd.fst.mul_const _)
    convert hle.diff (hE.subtype_image hB.compl) using 1
    ext p
    constructor
    · rintro ⟨hp, ha⟩
      refine ⟨hp, ?_⟩
      rintro ⟨q, hq, he⟩
      subst p
      apply hq
      simp only [mem_ofPred_eq]
      simpa using (ha q.property.2).sub_const (q.val.2.1 * ∫ t, ψ t)
    · rintro ⟨hp, ha⟩
      refine ⟨hp, fun hd => ?_⟩
      by_contra hb
      refine ha ⟨⟨p, hp, hd⟩, fun h => hb ?_, rfl⟩
      simp only [mem_ofPred_eq] at h
      simpa using h.add_const (p.2.1 * ∫ t, ψ t)
  have he : {p : Window × ℝ × Fld V | p.1 ≤ V ∧ Reads p.1 p.2.1 p.2.2} =
      {p | p.1 ≤ V} ∩ ⋂ m : ℕ, ⋂ ψ ∈ tests, {p : Window × ℝ × Fld V | p.1 ≤ V ∧
      (Disky p.1 (rationalPoint m) →
        Tendsto (fun n => chartField p.1 (rationalPoint m) p.2.2 (sleeveTest n ψ)) atTop
          (𝓝 (p.2.1 * ∫ t, ψ t)))} := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter, Reads, mem_inter_iff]
    exact ⟨fun hp => ⟨hp.1, fun m ψ hψ => ⟨hp.1, fun hd => hp.2 m hd ψ hψ⟩⟩,
      fun hp => ⟨hp.1, fun m hd ψ hψ => (hp.2 m ψ hψ).2 hd⟩⟩
  rw [he]
  exact hle.inter (MeasurableSet.iInter fun m =>
    MeasurableSet.biInter tests_countable fun ψ _ => hn m ψ)

/-- Readings in a chart are values on pushed tests. -/
theorem chartField_rule {U E : Window} (hE : E ≤ U) {z : ℂ} (hz : Disky E z) :
    ∃ P : Test dWin → Test U,
      (∀ φ, tsupport (P φ : ℂ → ℝ) ⊆ rmap E z '' points dWin) ∧
      (∀ (h : Fld U) (φ : Test dWin), chartField E z h φ = h (P φ)) ∧
      (∀ (a : ℂ → ℝ) (φ : Test dWin), ∫ y, a y * P φ y = ∫ w, a (rmap E z w) * φ w) ∧
      ∀ (φ : Test dWin), ∀ w ∈ points dWin, P φ (rmap E z w) * ‖deriv (rmap E z) w‖ ^ 2 = φ w := by
  have hf := rmap_conformal hz
  obtain ⟨P, h1, h2, h3, h4⟩ := N4_6FieldCompose.pullAdd_rule (U := U) hf.1 hf.2.injOn
    (fun w hw => hE (cpt_sub _ _ (hf.2.mapsTo hw))) (b := fun _ => (0 : ℝ)) continuousOn_const
  exact ⟨P, h1, fun h φ => by simpa [chartField] using h2 h φ, h3, h4⟩

theorem Reads.sub {U E : Window} (hE : E ≤ U) {a b : ℝ} {S T : Fld U} (hS : Reads E a S)
    (hT : Reads E b T) : Reads E (a - b) (S - T) := by
  intro m hm ψ hψ
  obtain ⟨P, -, hP, -, -⟩ := chartField_rule hE hm
  have h := (hS m hm ψ hψ).sub (hT m hm ψ hψ)
  rw [← sub_mul] at h
  refine h.congr fun n => ?_
  rw [hP, hP, hP]
  rfl

theorem sleeveTest_integral (n : ℕ) {ψ : ℝ → ℝ} (hψ : AngularTest ψ) :
    ∫ w, sleeveTest n ψ w = ∫ t, ψ t := by
  have h := sleeve_polar n hψ fun _ => 1
  have h2 := integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) prof ψ
  rw [prof_integral, one_mul] at h2
  simp only [mul_one] at h
  simp only [sleeveTest_apply n ψ hψ, h]
  exact h2

theorem Reads.shift {U E : Window} (hE : E ≤ U) {c d : ℝ} {S : Fld U} (hS : Reads E c S) :
    Reads E (c + d) (fieldHeightEquiv U d S) := by
  intro m hm ψ hψ
  obtain ⟨P, -, hP, hi, -⟩ := chartField_rule hE hm
  have h := (hS m hm ψ hψ).add_const (d * ∫ t, ψ t)
  rw [← add_mul] at h
  refine h.congr fun n => ?_
  have h1 := hi (fun _ => 1) (sleeveTest n ψ)
  simp only [one_mul] at h1
  rw [hP, hP, fieldHeightEquiv_apply, h1, sleeveTest_integral n (tests_angular ψ hψ)]

/-- The inverse Riemann map is a chart in the sense of the sleeve estimates. -/
theorem rinv_chart {E : Window} (hE : S43.BoundedDisk E) {z : ℂ} (hz : z ∈ points E) :
    Chart E (rinv E z) := by
  have hd := boundedDisk_disky hE hz
  have hc := (rinv_props hd).1
  rw [boundedDisk_component hE hz] at hc
  refine ⟨LQGMetric.zbAdmissible_of_isBounded hE.2, hc.1, hc.2.injOn, hc.2.mapsTo, 1 / 2,
    by norm_num, by norm_num, fun w hw => ?_⟩
  rw [hc.2.image_eq]
  exact mem_ball_zero_iff.2 hw.2

theorem chartField_sleeve {U E : Window} (hEU : E ≤ U) (hE : S43.BoundedDisk E) {z : ℂ}
    (hz : z ∈ points E) {ψ : ℝ → ℝ} (hψ : AngularTest ψ) (n : ℕ) (X : Fld U) :
    chartField E z X (sleeveTest n ψ) = X (asTest U (pull E (rinv E z) (sleeveDensity n ψ))) ∧
      ⇑(asTest U (pull E (rinv E z) (sleeveDensity n ψ))) =
        pull E (rinv E z) (sleeveDensity n ψ) ∧
      tsupport (pull E (rinv E z) (sleeveDensity n ψ)) ⊆ points E := by
  have hd := boundedDisk_disky hE hz
  have hc := rinv_chart hE hz
  have hcE := boundedDisk_component hE hz
  have hi := (rinv_props hd).1.2.image_eq
  rw [hcE] at hi
  have hS : sleeve n ⊆ rinv E z '' points E := by
    rw [hi]
    exact sleeve_sub n
  obtain ⟨h1, h2, h3⟩ := pull_test hc.diff hc.inj (density_smooth n hψ)
    (sleeve_compact n) (fun w hw => density_off hw) hS
  have h3' := h3.trans (back_sub hS)
  have hT : ⇑(asTest U (pull E (rinv E z) (sleeveDensity n ψ))) =
      pull E (rinv E z) (sleeveDensity n ψ) :=
    funext fun y => N4_7Inv.asTest_apply_of (V := U) _ h1 h2 (h3'.trans hEU) y
  refine ⟨?_, hT, h3'⟩
  obtain ⟨P, hPs, hP, -, hj⟩ := chartField_rule hEU hd
  rw [hP]
  congr 1
  ext y
  rw [hT]
  have hf := rmap_conformal hd
  rw [hcE] at hf
  by_cases hy : y ∈ points E
  · obtain ⟨w, hw, rfl⟩ := hf.2.surjOn hy
    have hn := norm_ne_zero_iff.2
      (QuantumZipper.CA.deriv_ne_zero_of_injOn dWin.isOpen hf.1 hf.2.injOn hw)
    have hder := SmallGammaGeodesics.CC.hasDerivAt_leftInv dWin.isOpen hf.1 hf.2.injOn
      (fun w hw => rinv_rmap hd hw) ⟨w, hw, rfl⟩
    rw [rinv_rmap hd hw] at hder
    unfold pull
    rw [indicator_of_mem hy, rinv_rmap hd hw, hder.deriv, norm_inv,
      ← sleeveTest_apply n ψ hψ w, ← hj _ w hw]
    field_simp
  · have h0 : P (sleeveTest n ψ) y = 0 := image_eq_zero_of_notMem_tsupport fun h => hy (by
      have := hPs _ h
      rwa [hf.2.image_eq] at this)
    rw [h0]
    exact (indicator_of_notMem hy _).symm

/-- A field with constant boundary value has this reading. -/
theorem ae_reads {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) :
    ∀ᵐ k ∂gffLaw U (fun _ => c), Reads U c k := by
  refine ae_all_iff.2 fun m => ?_
  by_cases hz : Disky U (rationalPoint m)
  swap
  · exact Eventually.of_forall fun _ h => (hz h).elim
  refine (ae_ball_iff tests_countable |>.2 fun ψ hψ => ?_).mono fun k hk _ => hk
  have ha := tests_angular ψ hψ
  have h := P206.gaussian_sleeve_trace (rinv_chart hU hz.1)
    ((locallyIntegrable_const c).locallyIntegrableOn _) ha
  filter_upwards [h] with k hk
  have h2 := hk.add_const (c * ∫ t, ψ t)
  rw [zero_add] at h2
  refine h2.congr fun n => ?_
  obtain ⟨e1, e2, -⟩ := chartField_sleeve le_rfl hU hz.1 ha n k
  have e3 := (chartField_sleeve le_rfl hU hz.1 ha n (regular U (fun _ => (1 : ℝ)))).1
  obtain ⟨P, -, hP, hi, -⟩ := chartField_rule (le_refl U) hz
  rw [hP, N25_2.regular_apply (P202.locInt_const _ _), N25_2.regular_apply (P202.locInt_const _ _),
    hi (fun _ => 1), e2] at e3
  simp only [one_mul, sleeveTest_integral n ha] at e3
  rw [integral_const_mul, ← e3, e1]
  ring

theorem measurableLocal_reads :
    MeasurableLocalProperty (fun U c k => Reads U c k) := by
  intro V
  convert measurableSet_reads V using 1
  ext p
  exact and_congr_right fun hp => reads_restrict hp

/-- All active cells at once: the height of the cell is read by its field. -/
theorem s43_ae_node_reads (h : S43.U6_1a) {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) :
    ∀ᵐ k ∂gffLaw U (fun _ => c), ∀ s, ActiveNode U c k s →
      Reads (nodeState U c k s).1 (nodeState U c k s).2
        (restrictField (nodeState U c k s).1 k) :=
  ae_all_node_properties h.1 measurableLocal_reads (fun _ hV c => ae_reads hV c) hU c

end CriticalFK.P1188
