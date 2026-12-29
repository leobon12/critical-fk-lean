import CriticalFK.P1306Step

/-! P1306: `P1171.Gap3`. Inside the selected cell the field, lifted at the outer wall, has the
constant mean of the cell. Windows well inside the cell are fresh (P1306Step); along windows which
grow to the cell the kept part converges to the constant (P1306Mean). -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1306
open S10 P801 P1080 P202 P1171 P1304 P1180 P206
open P1081 (countedKernel)

/-- The constant of the cell in the lift at the outer wall. -/
def cst (i : Idx) (V : S10.Wall) : ℝ := V.datum i.1 + (i.2.2.2.2 : ℝ) * (2 * heightGap)

/-- The kept part for the `j`-th window. -/
def kept (s : Side) (φ : PlaneTest) (j : ℕ) (q : PlaneField × S10.Wall) : ℂ :=
  cis ((q.1 - (proj (num s φ j q.2)).map q.1) φ) *
    charGaussian 0 (greenCov (points (stab (num s φ j q.2))) φ φ)

/-- The kept part for window `n`. -/
def keptAt (φ : PlaneTest) (q : ℕ × PlaneField) : ℂ :=
  cis ((q.2 - (proj q.1).map q.2) φ) * charGaussian 0 (greenCov (points (stab q.1)) φ φ)

theorem measurable_keptAt (φ : PlaneTest) : Measurable (keptAt φ) := by
  refine measurable_from_prod_countable_right (f := keptAt φ) fun n => ?_
  have h := measurable_kept (proj n) φ
  generalize hc : charGaussian 0 (greenCov (points (stab n)) φ φ) = c
  have e : (fun T : PlaneField => keptAt φ (n, T)) =
      fun T => (fun T : PlaneField => cis ((T - (proj n).map T) φ)) T * c := by
    funext T; rw [← hc]; rfl
  rw [e]
  exact h.mul measurable_const

theorem measurable_kept_num (s : Side) (φ : PlaneTest) (j : ℕ) : Measurable (kept s φ j) := by
  have h2 : Measurable fun q : PlaneField × S10.Wall => (num s φ j q.2, q.1) :=
    ((measurable_num s φ j).comp measurable_snd).prodMk measurable_fst
  have e : kept s φ j = keptAt φ ∘ fun q : PlaneField × S10.Wall => (num s φ j q.2, q.1) := rfl
  rw [e]
  exact (measurable_keptAt φ).comp h2

theorem charGaussian_split (m v : ℝ) : charGaussian m v = cis m * charGaussian 0 v := by
  unfold charGaussian cis
  rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem norm_charGaussian_le {v : ℝ} (hv : 0 ≤ v) : ‖charGaussian 0 v‖ ≤ 1 := by
  unfold charGaussian
  rw [Complex.norm_exp]
  refine Real.exp_le_one_iff.2 ?_
  have : (Complex.I * ((0 : ℝ) : ℂ) - (v : ℂ) / 2).re = -(v / 2) := by simp
  rw [this]; linarith

theorem stab_green_nonneg (n : ℕ) (φ : PlaneTest) : 0 ≤ greenCov (points (stab n)) φ φ :=
  P1150.cov_nonneg (stab_stable n).2 φ

/-- The two lifts differ by a constant, which the event of the cell determines. -/
theorem kept_shift {φ₁ φ : PlaneTest} (hφ₁ : mass φ₁ = 1) {i : Idx} {W V : S10.Wall}
    {J : AuxiliaryField} {k l : PlaneField} (hk : IsRealLift J k) (hl : IsRealLift J l)
    (h : Ev φ₁ i W V k l) {D : Window} (P : AuxiliaryProjection D) :
    (l - P.map l) φ = (k - P.map k) φ + (cst i V - W.datum i.2.1) * mass φ := by
  obtain ⟨a, ha, ha'⟩ := lift_sub P hk
  obtain ⟨b, hb, hb'⟩ := lift_sub P hl
  have h1 := h.2.2.2
  have hkv : ∀ ψ : PlaneTest, k ψ = J.rep ψ + a * commonPeriod * mass ψ := fun ψ => by
    rw [ha, Lib.N25_2Pin.shift_apply]
  have hlv : ∀ ψ : PlaneTest, l ψ = J.rep ψ + b * commonPeriod * mass ψ := fun ψ => by
    rw [hb, Lib.N25_2Pin.shift_apply]
  rw [hkv, hlv, hφ₁] at h1
  show l φ - P.map l φ = k φ - P.map k φ + _
  rw [ha', hb', hkv, hlv]
  unfold cst
  linear_combination (mass φ) * h1

/-- The value at one triple. -/
theorem kept_tends {φ₁ φ : PlaneTest} (hφ₁ : mass φ₁ = 1) {i : Idx} {B : Set (S10.Wall × Window)}
    {x : Triple} (hx : Nice i.2.1 φ x) (hs : x ∈ Sel φ₁ i B)
    (hφ : tsupport φ ⊆ points (sw i.2.1 x.2.1)) :
    Tendsto (fun j => kept i.2.1 φ j (liftAtWall x.1 x.2.2, x.2.1)) atTop
      (𝓝 (charGaussian (cst i x.2.2 * mass φ) (greenCov (points (sw i.2.1 x.2.1)) φ φ))) := by
  have hcg : Continuous fun v : ℝ => charGaussian 0 v := by unfold charGaussian; fun_prop
  have hg : Tendsto (fun j => greenCov (points (stab (num i.2.1 φ j x.2.1))) φ φ) atTop
      (𝓝 (greenCov (points (sw i.2.1 x.2.1)) φ φ)) := by
    have hf := fun j => num_fine (exists_fine hx.inner hφ j)
    have hpow : Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ j) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hlow := (tendsto_const_nhds (x := greenCov (points (sw i.2.1 x.2.1)) φ φ)).sub hpow
    rw [sub_zero] at hlow
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      (fun j => ?_) fun j => ?_
    · have := (hf j).2
      show _ - _ ≤ _
      linarith
    · have hsub : stab (num i.2.1 φ j x.2.1) ≤ sideWindow x.2.1 i.2.1 := by
        have h1 := (hf j).1
        rw [sw_eq hx.inner] at h1
        exact subset_closure.trans h1
      rw [sw_eq hx.inner] at hφ ⊢
      exact Lib.N26_1Fin.greenCov_le (P209.sideWindow_adm hx.inner _) hsub (P209.testIn _ φ hφ)
  have h1 := (hx.tends hφ).mul_const (cis ((cst i x.2.2 - x.2.1.datum i.2.1) * mass φ))
  rw [← cis_add', show x.2.1.datum i.2.1 * mass φ + (cst i x.2.2 - x.2.1.datum i.2.1) * mass φ =
    cst i x.2.2 * mass φ by ring] at h1
  rw [charGaussian_split]
  refine (h1.mul ((hcg.tendsto _).comp hg)).congr fun j => ?_
  unfold kept
  rw [kept_shift hφ₁ hx.innerLift.1 hx.outerLift.1 hs.1, cis_add']
  rfl

/-- **`P1171.Gap3`.** -/
theorem Gap3_of : CriticalFK.P1171.Gap3 := by
  intro hF p Q R K L hP i N hN hNe E hE hEe A hA hAfin φ hφ
  obtain ⟨B, hB, rfl⟩ := hA
  by_cases h0 : tsupport (φ : ℂ → ℝ) = ∅
  · have hz : φ = 0 := TestFunction.ext fun z => by
      rw [tsupport_eq_empty_iff.1 h0]; rfl
    subst hz
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    show cis (N y 0) = charGaussian (∫ z, _ * (0 : ℝ)) (greenCov _ ((0 : PlaneTest) : ℂ → ℝ)
      ((0 : PlaneTest) : ℂ → ℝ))
    rw [Lib.N34_4.greenCov_zero, map_zero]
    simp [cis, charGaussian]
  have hne : ∀ y : Marked, (y.2, E y) ∈ B → (points (E y)).Nonempty := fun y hy =>
    (nonempty_iff_ne_empty.2 h0).mono (hφ y hy)
  have := hP.markovK
  have := hP.markovL
  have := sigmaFinite_mark hP
  let := marked_standardBorel
  let := P204.wall_measurableEq
  have := marked_nonempty
  have := P206.auxiliary_standardBorel
  have := P206.wall_standardBorel
  have : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn _
  obtain ⟨φ₁, hφ₁⟩ := P205.exists_unit
  obtain ⟨hnull, r, hr, hmap, hread⟩ := exists_readout hF hP hφ₁ i hE hEe hB hne
  set H := Sel φ₁ i B with hH
  set A : Set Marked := {y | (y.2, E y) ∈ B} with hAdef
  have hAm : MeasurableSet A := (measurable_snd.prodMk hE) hB
  have hfin : IsFiniteMeasure ((pairMark K L).restrict A) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hAfin⟩
  have hfinH : IsFiniteMeasure ((pairInt K L).restrict H) := by
    rw [← hmap]; exact Measure.isFiniteMeasure_map _ _
  have hNr : ∀ᵐ y ∂(pairMark K L).restrict A, liftAtWall (r y).1 (r y).2.2 = N y := by
    filter_upwards [hread, ae_restrict_of_ae hNe] with y h1 h2
    rw [h1.1, h1.2.1, h2]
  have hVm : AEMeasurable (fun x : Triple => liftAtWall x.1 x.2.2) ((pairInt K L).restrict H) := by
    refine NullMeasurable.aemeasurable fun t ht => ?_
    rw [← hmap]
    refine null_of_factor hr (hN ht) ?_
    filter_upwards [hNr] with y hy
    show N y ∈ t ↔ liftAtWall (r y).1 (r y).2.2 ∈ t
    rw [hy]
  have hsupp : ∀ᵐ x ∂(pairInt K L).restrict H, tsupport φ ⊆ points (sw i.2.1 x.2.1) := by
    have hm : MeasurableSet {x : Triple | tsupport φ ⊆ points (sw i.2.1 x.2.1)} :=
      measurable_snd.fst (measurableSet_sub_sw i.2.1 φ.hasCompactSupport.isCompact)
    rw [← hmap, ae_map_iff hr.aemeasurable hm]
    filter_upwards [hread, ae_restrict_mem hAm] with y h1 h2
    rw [h1.2.2]
    exact hφ y h2
  have hnice := ae_restrict_of_ae (s := H) (ae_nice hF hP i.2.1 φ)
  have hself : ∀ᵐ x ∂(pairInt K L).restrict H, x ∈ H := ae_restrict_mem₀ hnull
  let tgt : Triple → ℂ := fun x =>
    charGaussian (cst i x.2.2 * mass φ) (greenCov (points (sw i.2.1 x.2.1)) φ φ)
  have hcg : Continuous fun q : ℝ × ℝ => charGaussian q.1 q.2 := by unfold charGaussian; fun_prop
  have htgt : Measurable tgt := by
    have h1 : Measurable fun x : Triple => cst i x.2.2 * mass φ :=
      ((((P202.measurable_datum i.1).comp measurable_snd.snd).add_const _).mul_const _)
    exact hcg.measurable.comp (h1.prodMk ((measurable_green_sw i.2.1 φ).comp measurable_snd.fst))
  have hf : AEStronglyMeasurable (fun x : Triple => cis (liftAtWall x.1 x.2.2 φ))
      ((pairInt K L).restrict H) := ((measurable_cis φ).comp_aemeasurable hVm).aestronglyMeasurable
  -- the two sides, read on triples
  have eL : ∫ y in A, cis (N y φ) ∂pairMark K L =
      ∫ x in H, cis (liftAtWall x.1 x.2.2 φ) ∂pairInt K L := by
    rw [← hmap, integral_map hr.aemeasurable (by rw [hmap]; exact hf)]
    refine integral_congr_ae ?_
    filter_upwards [hNr] with y hy
    rw [hy]
  have eR : ∫ y in A, charGaussian (∫ z, (y.2.datum i.1 + (i.2.2.2.2 : ℝ) * (2 * heightGap)) * φ z)
        (greenCov (points (E y)) φ φ) ∂pairMark K L = ∫ x in H, tgt x ∂pairInt K L := by
    rw [← hmap, integral_map hr.aemeasurable htgt.aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [hread] with y hy
    show _ = charGaussian (cst i (r y).2.2 * mass φ) (greenCov (points (sw i.2.1 (r y).2.1)) φ φ)
    rw [hy.2.1, hy.2.2, integral_const_mul]
    rfl
  refine eL.trans (Eq.trans ?_ eR.symm)
  let f : ℕ → Triple → ℂ := fun j x => kept i.2.1 φ j (liftAtWall x.1 x.2.2, x.2.1)
  have hfm : ∀ j, AEStronglyMeasurable (f j) ((pairInt K L).restrict H) := fun j =>
    ((measurable_kept_num i.2.1 φ j).comp_aemeasurable
      (hVm.prodMk measurable_snd.fst.aemeasurable)).aestronglyMeasurable
  have hfb : ∀ j x, ‖f j x‖ ≤ 1 := fun j x => by
    show ‖cis _ * charGaussian 0 _‖ ≤ 1
    rw [norm_mul, Lib.N27_1Fin.norm_cis_one, one_mul]
    exact norm_charGaussian_le (stab_green_nonneg _ φ)
  -- each window gives the same integral
  have hstep : ∀ j, ∫ x in H, cis (liftAtWall x.1 x.2.2 φ) ∂pairInt K L = ∫ x in H, f j x ∂pairInt K L := by
    intro j
    let C : ℕ → Set S10.Wall := fun n => {W | Fine i.2.1 φ j n W} ∩ {W | num i.2.1 φ j W = n}
    have hC : ∀ n, MeasurableSet (C n) := fun n =>
      (measurableSet_fine i.2.1 φ j n).inter (measurable_num i.2.1 φ j (measurableSet_singleton n))
    have hHn : ∀ n, NullMeasurableSet (H ∩ {x | x.2.1 ∈ C n}) (pairInt K L) := fun n =>
      hnull.inter (measurable_snd.fst (hC n) : MeasurableSet {x : Triple | x.2.1 ∈ C n}).nullMeasurableSet
    have hd : Pairwise (Function.onFun (AEDisjoint (pairInt K L)) fun n => H ∩ {x : Triple | x.2.1 ∈ C n}) :=
      fun n m hnm => Disjoint.aedisjoint (disjoint_left.2 fun x hx hx' => hnm (hx.2.2.symm.trans hx'.2.2))
    have hcov : H =ᵐ[pairInt K L] ⋃ n, H ∩ {x : Triple | x.2.1 ∈ C n} := by
      have h1 := (ae_restrict_iff'₀ hnull).1 (hsupp.and hnice)
      filter_upwards [h1] with x hx
      refine propext ⟨fun h => mem_iUnion.2 ⟨num i.2.1 φ j x.2.1, h, ?_, rfl⟩, fun h => ?_⟩
      · exact num_fine (exists_fine (hx h).2.inner (hx h).1 j)
      · obtain ⟨n, hn⟩ := mem_iUnion.1 h
        exact hn.1
    have hU : (⋃ n, H ∩ {x : Triple | x.2.1 ∈ C n}) ⊆ H := iUnion_subset fun n => inter_subset_left
    have i1 : IntegrableOn (fun x : Triple => cis (liftAtWall x.1 x.2.2 φ)) H (pairInt K L) :=
      Integrable.of_bound hf 1 (ae_of_all _ fun x => (Lib.N27_1Fin.norm_cis_one _).le)
    have i2 : IntegrableOn (f j) H (pairInt K L) := Integrable.of_bound (hfm j) 1 (ae_of_all _ (hfb j))
    rw [setIntegral_congr_set hcov, setIntegral_congr_set hcov,
      integral_iUnion_ae hHn hd (i1.mono_set hU), integral_iUnion_ae hHn hd (i2.mono_set hU)]
    refine tsum_congr fun n => ?_
    rw [redraw_step hF hP φ n (hC n) (fun W hW => hW.1.1) hnull hVm, ← integral_mul_const]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem₀ (hHn n)] with x hx
    show _ = cis _ * charGaussian 0 _
    rw [show num i.2.1 φ j x.2.1 = n from hx.2.2]
  have hlim : Tendsto (fun j => ∫ x in H, f j x ∂pairInt K L) atTop (𝓝 (∫ x in H, tgt x ∂pairInt K L)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) hfm (integrable_const _)
      (fun j => ae_of_all _ (hfb j)) ?_
    filter_upwards [hsupp, hnice, hself] with x h1 h2 h3
    exact kept_tends hφ₁ h2 h3 h1
  exact tendsto_nhds_unique (tendsto_const_nhds.congr hstep) hlim

#print axioms Gap3_of

end CriticalFK.P1306
