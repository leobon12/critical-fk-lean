import CriticalFK.P1895Cut
import CriticalFK.P1895Limit
import CriticalFK.P1310Read

/-! P1895: from the disks to the sphere. For a test of mass in 4ℤ the character of the field is the limit of the character of the signed count, along a sequence of scales. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1895
open S10 P1166 P203 P1064

theorem norm_cis_sub_one (x : ℝ) : ‖cis x - 1‖ ≤ |x| := by
  have h := P201.norm_cis_sub_le x 0
  rwa [P201.cis_zero, sub_zero] at h

theorem boundary_turns (p e : Bool) (k : ℤ) : diskBoundary p e * (4 * k) ∈ turns := by
  rw [diskBoundary, integerHeight, heightGap]
  exact AddSubgroup.mem_zmultiples_iff.2 ⟨((if p then 1 else 0) + if e then 2 else 0) * k, by rw [zsmul_eq_mul]; push_cast; ring⟩

/-- The local reading: for every lift of the local field the character is δ-near to the signed count, if a wall surrounds the inner ball. -/
def Near (n : ℕ) (r : ℝ) (χ : PlaneTest) (ε δ : ℝ) (j : LocalAuxiliaryField (fieldBall n)) (S : WallSystem) : Prop :=
  P1197.Surrounds n r S → ∀ g : Fld (fieldBall n), reduceField commonPeriod g = j → ‖cis (g (asTest (fieldBall n) χ) - cut χ ε S) - 1‖ ≤ δ

variable {p : Bool} {Q : Measure WallSample} {n : ℕ}

/-- A bound for a property of the local field and of the walls in a ball passes to the sphere, with the error of one disk. -/
theorem transfer_tv (hF : S43.U6_1a) (hg : SphereGeometry p Q) {Φ : LocalAuxiliaryField (fieldBall n) → WallSystem → Prop}
    (hΦ : ∀ j S T, ValidSystem p S → ValidSystem p T → P1243.Agree n S T → Φ j S → Φ j T) {R : ℕ} (hR : n ≤ R) :
    Q {x | ¬ Φ (localField (fieldBall n) x.1) x.2} ≤
      mixedDiskSamples p R {x | ¬ Φ (reduceField commonPeriod (restrictField (fieldBall n) x.1)) x.2} +
        ENNReal.ofReal (tv (mixedDiskLocalLaw p R n) (Q.map (sphereLocalReadout n))) := by
  let := hg.probability
  let := P206.wall_standardBorel
  let : StandardBorelSpace (LocalAuxiliaryField (fieldBall n)) := local_auxiliary_standardBorel _ (fieldBall_nonempty n)
  let C : LocalAuxiliaryField (fieldBall n) × Measure S10.Wall → LocalAuxiliaryField (fieldBall n) × WallCode := fun y => (y.1, countCode y.2)
  have hC : Measurable C := measurable_fst.prodMk (measurable_countCode.comp measurable_snd)
  let E : Set (LocalAuxiliaryField (fieldBall n) × WallCode) := {y | ∃ S, ValidSystem p S ∧
    countCode (localWallCounting (S43.disk ((n : ℝ) + 1)) S) = y.2 ∧ ¬ Φ y.1 S}
  have := mixedDiskLocalLaw_finite hF p R n
  let := mixedDiskSamples_probability hF p R
  let : StandardBorelSpace (Fld (fieldBall R)) := LQGMetric.standardBorelSpace_distOn _
  let : Nonempty (Fld (fieldBall R) × WallSystem) := ⟨(0, fun _ => none)⟩
  have hd := hC.comp (measurable_diskLocalReadout hR)
  have h1 : (mixedDiskLocalLaw p R n).map C E ≤ mixedDiskSamples p R {x | ¬ Φ (reduceField commonPeriod (restrictField (fieldBall n) x.1)) x.2} := by
    rw [mixedDiskLocalLaw, Measure.map_map hC (measurable_diskLocalReadout hR), P204.map_apply_of_standardBorel_source _ hd]
    refine measure_mono_ae ?_
    filter_upwards [mixedDiskSamples_valid hF p R] with x hv
    rintro ⟨S, hS, he, hn⟩ hx
    exact hn (hΦ _ x.2 S hv hS (fun W hW => ⟨occurs_of_code hv hS he.symm W hW, occurs_of_code hS hv he W hW⟩) hx)
  let μ := mixedDiskLocalLaw p R n
  let ν := Q.map (sphereLocalReadout n)
  have hνm := measurable_sphereLocalReadout n
  have : IsFiniteMeasure ν := inferInstanceAs (IsFiniteMeasure (Q.map _))
  let B := toMeasurable (μ.map C) E
  have hB : MeasurableSet (C ⁻¹' B) := hC (measurableSet_toMeasurable _ _)
  have h2 : ν (C ⁻¹' B) ≤ μ (C ⁻¹' B) + ENNReal.ofReal (tv μ ν) := by
    have h3 := (abs_le.1 (Lib.N25_2.le_tv (μ := μ) (ν := ν) hB)).1
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν _), ← ENNReal.ofReal_toReal (measure_ne_top μ _), ← ENNReal.ofReal_add ENNReal.toReal_nonneg Lib.N25_2.tv_nonneg]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have h4 : μ (C ⁻¹' B) = (μ.map C) E := by rw [← Measure.map_apply hC (measurableSet_toMeasurable _ _), measure_toMeasurable]
  calc _ ≤ Q (sphereLocalReadout n ⁻¹' (C ⁻¹' B)) := by
        refine measure_mono_ae ?_
        filter_upwards [hg.valid] with x hv hx
        exact subset_toMeasurable _ _ ⟨x.2, hv, rfl, hx⟩
    _ = ν (C ⁻¹' B) := (Measure.map_apply hνm hB).symm
    _ ≤ _ := h2.trans (add_le_add_left (h4.trans_le h1) _)

variable {χ : PlaneTest} {r : ℝ} {k : ℤ}

theorem near_agree (hr : 0 ≤ r) (hχ : tsupport χ ⊆ Metric.closedBall 0 r) (hm : mass χ = 4 * k) {ε δ : ℝ} (hε : 0 < ε) (j : LocalAuxiliaryField (fieldBall n))
    (S T : WallSystem) (hS : ValidSystem p S) (hT : ValidSystem p T) (h : P1243.Agree n S T) (hN : Near n r χ ε δ j S) : Near n r χ ε δ j T := by
  rintro ⟨V, s, hV, ht, h'⟩ g hg
  have hs : P1197.Surrounds n r S := ⟨V, s, (h V ht).2 hV, ht, h'⟩
  have h1 := cut_agree hS hT h hr hs hχ hm hε
  have h2 := hN hs g hg
  have e : ∀ S : WallSystem, cis (g (asTest (fieldBall n) χ) - cut χ ε S) = cis (g (asTest (fieldBall n) χ)) * (cis (cut χ ε S))⁻¹ := fun S => by
    rw [sub_eq_add_neg, P201.cis_add]; congr 1
    simp only [cis]; rw [← Complex.exp_neg]; congr 1; push_cast; ring
  rwa [e, ← h1, ← e]

theorem asTest_ball {R : ℕ} (hR : n ≤ R) (hχ : tsupport χ ⊆ points (fieldBall n)) :
    asTest (fieldBall R) (asTest (fieldBall n) χ) = asTest (fieldBall R) χ ∧ mass (asTest (fieldBall n) χ) = mass χ := by
  have hle := fieldBall_mono hR
  have h1 : ∀ m, n ≤ m → ((asTest (fieldBall m) χ : Test (fieldBall m)) : ℂ → ℝ) = χ := fun m hm => Lib.N2_3.coe_asTest χ (hχ.trans (fieldBall_mono hm))
  refine ⟨DFunLike.coe_injective ?_, by simp only [mass, h1 n le_rfl]⟩
  rw [h1 R hR]
  funext z
  rw [Lib.N4_7.asTest_apply hle, h1 n le_rfl]

/-- One disk: the bad event is small when the scale is small. -/
theorem disk_near (hF : S43.U6_1a) (hD : DiskSignFactorization) (hχ : tsupport χ ⊆ points (fieldBall n)) (hm : mass χ = 4 * k) {R : ℕ} (hR : n ≤ R)
    {δ : ℝ} (hδ : 0 < δ) {η : ℝ≥0∞} (hη : 0 < η) :
    ∀ᶠ i : ℕ in atTop, mixedDiskSamples p R {x | ¬ Near n r χ (1 / ((i : ℝ) + 1)) δ (reduceField commonPeriod (restrictField (fieldBall n) x.1)) x.2} ≤ η := by
  have hU := fieldBall_boundedDisk R
  have hle := fieldBall_mono hR
  obtain ⟨hA, hM⟩ := asTest_ball hR hχ
  have main : ∀ e : Bool, ∀ᶠ i : ℕ in atTop, ((gffLaw (fieldBall R) (fun _ => diskBoundary p e)).map (signedDiskSample (fieldBall R) (diskBoundary p e)))
      {x | ¬ Near n r χ (1 / ((i : ℝ) + 1)) δ (reduceField commonPeriod (restrictField (fieldBall n) x.1)) x.2} ≤ η := by
    intro e
    let c := diskBoundary p e
    let μ := gffLaw (fieldBall R) (fun _ => c)
    have h1 := disk_l2 hU c χ hF hD (ae_signedDiskSystem_valid_phase hF hU p e) (hχ.trans hle)
    have hδ2 : 0 < ENNReal.ofReal (δ ^ 2) := ENNReal.ofReal_pos.2 (by positivity)
    have h2 := h1.eventually_le_const (ENNReal.mul_pos hη.ne' hδ2.ne')
    filter_upwards [h2] with i hi
    rw [(signedDiskSample_embedding hF hU.2 _).map_apply]
    let X : Fld (fieldBall R) → ℝ := fun h => h (asTest (fieldBall R) χ) - c * mass χ - cut χ (1 / ((i : ℝ) + 1)) (signedDiskSystem (fieldBall R) c h)
    have hX : Measurable X := ((P201.meas_ev _).sub_const _).sub ((measurable_cut χ _).comp (measurable_signedDiskSample hF hU.2 c).snd)
    have h3 := mul_meas_ge_le_lintegral (μ := μ) (hX.pow_const 2).ennreal_ofReal (ENNReal.ofReal (δ ^ 2))
    have h4 : μ {h | ENNReal.ofReal (δ ^ 2) ≤ ENNReal.ofReal (X h ^ 2)} ≤ η := by
      have h5 := h3.trans hi
      rw [mul_comm] at h5
      exact (ENNReal.mul_le_mul_iff_left hδ2.ne' ENNReal.ofReal_ne_top).1 h5
    refine (measure_mono fun h hh => ?_).trans h4
    by_contra hsm
    refine hh fun _ g hg => ?_
    have h6 : X h ^ 2 < δ ^ 2 := by
      by_contra h7
      exact hsm (ENNReal.ofReal_le_ofReal (not_lt.1 h7))
    have h8 : |X h| ≤ δ := (abs_lt_of_sq_lt_sq h6 hδ.le).le
    obtain ⟨j, hj⟩ := Lib.N21_2.reduce_eq_iff_window.1 hg.symm
    have h9 : g (asTest (fieldBall n) χ) = h (asTest (fieldBall R) χ) + j * commonPeriod * (4 * k) := by
      rw [hj, Lib.N21_2.shift_apply_window, hM, hm]
      change restrictField (fieldBall n) h _ + _ = _
      rw [Lib.N4_7.restrictField_apply hle, hA]
    have h10 : cis (g (asTest (fieldBall n) χ) - cut χ (1 / ((i : ℝ) + 1)) (signedDiskSystem (fieldBall R) c h)) = cis (X h) := by
      refine cis_shift ?_
      have : g (asTest (fieldBall n) χ) - cut χ (1 / ((i : ℝ) + 1)) (signedDiskSystem (fieldBall R) c h) - X h = j * commonPeriod * (4 * k) + c * (4 * k) := by
        simp only [X, h9, hm]; ring
      rw [this]
      refine add_mem (AddSubgroup.mem_zmultiples_iff.2 ⟨j * (4 * k), ?_⟩) (boundary_turns p e k)
      rw [zsmul_eq_mul, commonPeriod, heightGap]; push_cast; ring
    change ‖cis (g (asTest (fieldBall n) χ) - cut χ (1 / ((i : ℝ) + 1)) (signedDiskSystem (fieldBall R) c h)) - 1‖ ≤ δ
    rw [h10]
    exact (norm_cis_sub_one _).trans h8
  filter_upwards [main false, main true] with i a b
  rw [mixedDiskSamples, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
  calc _ ≤ (1 / 2 : ℝ≥0∞) * η + (1 / 2 : ℝ≥0∞) * η := add_le_add (mul_le_mul_right a _) (mul_le_mul_right b _)
    _ = η := by rw [← add_mul, ENNReal.add_halves, one_mul]

/-- **The sphere.** For a test of mass in 4ℤ the character of the field is the limit of the character of the signed count. -/
theorem sphere_limit (hF : S43.U6_1a) (hD : DiskSignFactorization) (hs : P801.StableDiskCouplings) (hg : SphereGeometry p Q) (hl : LocalDiskLimit p Q)
    (χ : PlaneTest) (hm : mass χ = 4 * k) : ∃ ε : ℕ → ℝ, (∀ j, 0 < ε j) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᵐ x ∂Q, Tendsto (fun j => cis (x.1.rep χ - cut χ (ε j) x.2)) atTop (𝓝 1) := by
  obtain ⟨r, hr, hχ⟩ : ∃ r : ℝ, 0 < r ∧ tsupport χ ⊆ Metric.closedBall 0 r := by
    obtain ⟨M, hM⟩ := χ.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
    exact ⟨max M 1, by positivity, hM.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))⟩
  have key : ∀ j : ℕ, ∃ i : ℕ, j ≤ i ∧ Q {x | (1 / 2 : ℝ) ^ j < ‖cis (x.1.rep χ - cut χ (1 / ((i : ℝ) + 1)) x.2) - 1‖} ≤ (1 / 2 : ℝ≥0∞) ^ j := by
    intro j
    have h2 : 0 < (1 / 2 : ℝ≥0∞) ^ j := ENNReal.pow_pos (by norm_num) _
    set η : ℝ≥0∞ := (1 / 2 : ℝ≥0∞) ^ j / 3 with hη
    have hη0 : 0 < η := ENNReal.div_pos h2.ne' (by norm_num)
    have hηt : η ≠ ∞ := ENNReal.div_ne_top (ENNReal.pow_ne_top (by norm_num)) (by norm_num)
    obtain ⟨n, N, hrn, -, h⟩ := P1023.integer_annular_bound hF hs p r η.toReal hr (ENNReal.toReal_pos hη0.ne' hηt)
    rw [ENNReal.ofReal_toReal hηt] at h
    have hsur : Q {x | ¬ P1197.Surrounds (n + 1) r x.2} ≤ η := by
      refine P1197.transfer_le hF hg hl (n + 1) (P := P1197.Surrounds (n + 1) r) ?_ ((eventually_ge_atTop N).mono fun R hR => P1197.disk_bound hF p (h R hR))
      rintro S T - - he ⟨W, s, hW, ht, h'⟩
      exact ⟨W, s, (he W ht).1 hW, ht, h'⟩
    have hχn : tsupport χ ⊆ points (fieldBall (n + 1)) := by
      rw [points_fieldBall]
      refine hχ.trans (Metric.closedBall_subset_ball ?_)
      push_cast; linarith
    have htv := (ENNReal.continuous_ofReal.tendsto _).comp (hl (n + 1))
    simp only [Function.comp_def, ENNReal.ofReal_zero] at htv
    obtain ⟨R, hR1, hR⟩ := ((htv.eventually_le_const hη0).and (eventually_ge_atTop (n + 1))).exists
    obtain ⟨i, hi, hij⟩ := ((disk_near (r := r) (p := p) hF hD hχn hm hR (δ := (1 / 2 : ℝ) ^ j) (by positivity) hη0).and (eventually_ge_atTop j)).exists
    refine ⟨i, hij, ?_⟩
    have h5 := transfer_tv hF hg (Φ := Near (n + 1) r χ (1 / ((i : ℝ) + 1)) ((1 / 2 : ℝ) ^ j)) (near_agree hr.le hχ hm (by positivity)) hR
    calc _ ≤ Q ({x | ¬ P1197.Surrounds (n + 1) r x.2} ∪ {x | ¬ Near (n + 1) r χ (1 / ((i : ℝ) + 1)) ((1 / 2 : ℝ) ^ j) (localField (fieldBall (n + 1)) x.1) x.2}) := by
          refine measure_mono fun x hx => ?_
          by_contra hn
          simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hn
          have h6 := hn.2 hn.1 (restrictField (fieldBall (n + 1)) x.1.rep) rfl
          have h7 : (asTest ⊤ (asTest (fieldBall (n + 1)) χ) : PlaneTest) = χ :=
            DFunLike.coe_injective (by
              funext z
              rw [Lib.N4_7.asTest_apply le_top, Lib.N2_3.coe_asTest χ hχn])
          rw [Lib.N4_7.restrictField_apply le_top, h7] at h6
          exact (not_le.2 hx) h6
      _ ≤ η + (η + η) := (measure_union_le _ _).trans (add_le_add hsur (h5.trans (add_le_add hi hR1)))
      _ = _ := by rw [← add_assoc, hη, ENNReal.add_thirds]
  choose i hi hQ using key
  refine ⟨fun j => 1 / ((i j : ℝ) + 1), fun j => by positivity, ?_, ?_⟩
  · exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_atTop_mono hi tendsto_id)
  · have hBC := ae_eventually_notMem (μ := Q) (ne_top_of_le_ne_top (b := ∑' j : ℕ, (1 / 2 : ℝ≥0∞) ^ j) (by rw [ENNReal.tsum_geometric]; norm_num) (ENNReal.tsum_le_tsum hQ))
    filter_upwards [hBC] with x hx
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)))
    filter_upwards [hx] with j hj
    exact not_lt.1 hj

/-- The same for the walls selected by the field. -/
theorem field_limit (hF : S43.U6_1a) (hD : DiskSignFactorization) (hs : P801.StableDiskCouplings) (hg : SphereGeometry p Q) (hl : LocalDiskLimit p Q)
    (hw : ∀ᵐ x ∂Q, SameSystem x.2 (walls p x.1)) (hv : ∀ᵐ J ∂auxiliaryLaw, ValidSystem p (walls p J))
    (χ : PlaneTest) (hm : mass χ = 4 * k) : ∃ ε : ℕ → ℝ, (∀ j, 0 < ε j) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᵐ J ∂auxiliaryLaw, Tendsto (fun j => cis (J.rep χ - cut χ (ε j) (walls p J))) atTop (𝓝 1) := by
  obtain ⟨ε, h1, h2, h3⟩ := sphere_limit hF hD hs hg hl χ hm
  refine ⟨ε, h1, h2, ?_⟩
  let := hg.probability
  have := P206.auxiliary_standardBorel
  have := P206.wall_standardBorel
  have : Nonempty WallSample := ⟨(Quot.mk _ 0, fun _ => none)⟩
  rw [← hg.field] at hv ⊢
  refine Lib.N22_1.ae_map_pred_source_sigmaFinite measurable_fst ?_
  filter_upwards [h3, hw, hg.valid, ae_of_ae_map measurable_fst.aemeasurable hv] with x a b c d
  simpa only [cut_same c d b] using a

end CriticalFK.P1895
