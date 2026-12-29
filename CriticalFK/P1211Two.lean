import CriticalFK.P1171Parent

/-! P1211, 1: two conditionally independent full records of ONE field in a bounded disk.
`A` is the free part of a record with full mean within one step of the boundary value `c`,
`E` the free part of a second record with constant mean at distance at least one step.
Then `E` lies in `A`. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
open SupercriticalConformalCovariance.ZBConformal (integral_mul_confPushTest)
open scoped Classical
namespace CriticalFK.P1211
open S10 P801 P1137

/-- The bumps of the half-plane field stay within the bound of the full mean. -/
theorem pt_le {U : Window} {φ : ℂ → ℂ} (hφ : IsConformalBijection φ (points hWin) (points U))
    {c m : ℝ} (hm : 0 ≤ m) {T : Fld U} {δ : ℝ} (hδ : 0 < δ) (y : ℂ)
    (h : |T (confPushTest hφ (InteractingSLE.LocalSets.bumpTestH δ hδ y)) -
        c * ∫ z, confPushTest hφ (InteractingSLE.LocalSets.bumpTestH δ hδ y) z| ≤
      m * ∫ z, confPushTest hφ (InteractingSLE.LocalSets.bumpTestH δ hδ y) z) :
    |P25.pt δ hδ (P25.fieldH hφ c T) y| ≤ m := by
  have hM : 0 < δ ^ 2 * InteractingSLE.GFF.bumpMass := by
    have := InteractingSLE.GFF.bumpMass_pos; positivity
  have e : ∫ z, confPushTest hφ (InteractingSLE.LocalSets.bumpTestH δ hδ y) z =
      ∫ x, InteractingSLE.LocalSets.bumpTestH δ hδ y x := by
    have := integral_mul_confPushTest hφ (InteractingSLE.LocalSets.bumpTestH δ hδ y) (fun _ => 1)
    simpa only [one_mul] using this
  have hle : ∫ x, InteractingSLE.LocalSets.bumpTestH δ hδ y x ≤
      δ ^ 2 * InteractingSLE.GFF.bumpMass := by
    rw [← InteractingSLE.GFF.integral_bumpFun (x := y) hδ]
    refine integral_mono_of_nonneg (ae_of_all _ fun w => ?_)
      ((InteractingSLE.GFF.contDiff_bumpFun y δ).continuous.integrable_of_hasCompactSupport
        (InteractingSLE.GFF.hasCompactSupport_bumpFun hδ)) (ae_of_all _ fun w => ?_)
    · show 0 ≤ InteractingSLE.LocalSets.bumpTestH δ hδ y w
      rw [P25.bumpTestH_apply]
      split_ifs
      · exact InteractingSLE.GFF.bumpFun_nonneg _ _ _
      · exact le_rfl
    · show InteractingSLE.LocalSets.bumpTestH δ hδ y w ≤ _
      rw [P25.bumpTestH_apply]
      split_ifs
      · exact le_rfl
      · exact InteractingSLE.GFF.bumpFun_nonneg _ _ _
  rw [P25.pt, P25.fieldH_apply, integral_const_mul, abs_div, abs_of_pos hM, div_le_iff₀ hM]
  exact h.trans (mul_le_mul_of_nonneg_left (e.le.trans hle) hm)

/-- A nonnegative test stays nonnegative in the chart. -/
theorem push_nonneg {U : Window} {φ : ℂ → ℂ}
    (hφ : IsConformalBijection φ (points hWin) (points U)) {δ : ℝ} (hδ : 0 < δ) (y z : ℂ) :
    0 ≤ confPushTest hφ (InteractingSLE.LocalSets.bumpTestH δ hδ y) z := by
  have h0 : ∀ w, 0 ≤ InteractingSLE.LocalSets.bumpTestH δ hδ y w := fun w => by
    rw [P25.bumpTestH_apply]
    split_ifs
    · exact InteractingSLE.GFF.bumpFun_nonneg _ _ _
    · exact le_rfl
  change 0 ≤ SmallGammaGeodesics.CC.confPullFun _ _ _ z
  by_cases hz : z ∈ (U : Set ℂ)
  · rw [SmallGammaGeodesics.CC.confPullFun_of_mem hz]
    exact mul_nonneg (sq_nonneg _) (h0 _)
  · rw [SmallGammaGeodesics.CC.confPullFun_of_notMem hz]

/-- The half-plane local set of a full record. -/
theorem lset_of {U : Window} {φ : ℂ → ℂ} (hφ : IsConformalBijection φ (points hWin) (points U))
    {Ω : Type} {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h g : Ω → Fld U} {A : Ω → Window} {v : Ω → ℂ → ℝ} (c : ℝ)
    (hR : FullRecord 𝒢 P U h g A) (hsub : ∀ ω, A ω ≤ U)
    (hharm : ∀ᵐ ω ∂P, Harmonic (points (A ω)) (v ω))
    (hmean : ∀ᵐ ω ∂P, ∀ θ : Test U, tsupport θ ⊆ points (A ω) → g ω θ = ∫ z, v ω z * θ z)
    (hcell : ∀ᵐ ω ∂P, ∀ y ∈ points (A ω),
      IsSimplyConnected (connectedComponentIn (points (A ω)) y)) :
    P25.LSet 𝒢 P (fun ω => P25.fieldH hφ c (h ω)) (fun ω => rem φ (A ω))
      (fun ω => P25.fieldH hφ c (g ω)) (fun ω y => v ω (φ y) - c) where
  le := hR.le
  meas := (measurable_rem hφ).comp hR.om
  rel := fun _ => rem_open hφ _
  gm := (measurable_fieldH hφ c).comp hR.gm
  cond := side_cond hφ hR hsub c
  harm := hharm.mono fun ω hv => side_harmonic hφ (hsub ω) hv c
  eq := by
    filter_upwards [hharm, hmean] with ω hv hm ψ hψ
    exact side_mean hφ (hsub ω) c hv hm ψ hψ
  cells := hcell.mono fun ω hω => side_cells hφ (hsub ω) hω

/-- Countably many deterministic points, each almost surely in `A`, are dense. -/
theorem exists_points {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {U : Window} {A : Ω → Window} (hA : Measurable A)
    (hnull : ∀ᵐ ω ∂P, volume (points U \ points (A ω)) = 0) :
    ∃ D : Set ℂ, D.Countable ∧ (∀ z ∈ D, z ∈ points U ∧ ∀ᵐ ω ∂P, z ∈ points (A ω)) ∧
      ∀ O : Set ℂ, IsOpen O → O ⊆ points U → O.Nonempty → (D ∩ O).Nonempty := by
  have hm : MeasurableSet {q : Ω × ℂ | q.2 ∈ points U → q.2 ∈ points (A q.1)} := by
    have h1 : MeasurableSet {q : Ω × ℂ | q.2 ∈ points (A q.1)} :=
      P201.meas_mem2.preimage ((hA.comp measurable_fst).prodMk measurable_snd)
    have h2 : MeasurableSet {q : Ω × ℂ | q.2 ∈ points U} :=
      U.isOpen.measurableSet.preimage measurable_snd
    exact (h2.compl.union h1).congr (by ext q; simp [imp_iff_not_or])
  have h1 : ∀ᵐ ω ∂P, ∀ᵐ z ∂(volume : Measure ℂ), z ∈ points U → z ∈ points (A ω) := by
    filter_upwards [hnull] with ω hω
    rw [ae_iff]
    refine measure_mono_null (fun z hz => ?_) hω
    simp only [mem_ofPred, Classical.not_imp] at hz
    exact hz
  have h2 : ∀ᵐ z ∂(volume : Measure ℂ), ∀ᵐ ω ∂P, z ∈ points U → z ∈ points (A ω) :=
    (Measure.ae_ae_comm (p := fun ω z => z ∈ points U → z ∈ points (A ω)) hm).1 h1
  let S : Set ℂ := {z | z ∈ points U ∧ ∀ᵐ ω ∂P, z ∈ points U → z ∈ points (A ω)}
  obtain ⟨D, hDc, hDS, hSD⟩ := TopologicalSpace.exists_countable_dense_subset S
  refine ⟨D, hDc, fun z hz => ⟨(hDS hz).1, (hDS hz).2.mono fun ω h => h (hDS hz).1⟩,
    fun O hO hOU hne => ?_⟩
  have h3 : (O ∩ S).Nonempty := by
    have h4 : 0 < volume O := hO.measure_pos _ hne
    by_contra hn
    rw [not_nonempty_iff_eq_empty] at hn
    refine h4.ne' (measure_mono_null (fun z hz => ?_) (ae_iff.1 h2))
    intro h
    exact (hn ▸ (⟨hz, hOU hz, h⟩ : z ∈ O ∩ S) : z ∈ (∅ : Set ℂ))
  obtain ⟨z, hzO, hzS⟩ := h3
  obtain ⟨w, hw, hwD⟩ := mem_closure_iff.1 (hSD hzS) O hO hzO
  exact ⟨w, hwD, hw⟩

/-- **The free part of the second record lies in the free part of the first.** -/
theorem two_records (hJ : FullRecordUnion) {Ω : Type} (𝒢 𝒦 : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {U : Window}
    (hU : S43.BoundedDisk U) (c : ℝ) {h gA gB : Ω → Fld U} {A E : Ω → Window}
    {vA : Ω → ℂ → ℝ} {e : Ω → ℝ} (hl : P.map h = gffLaw U (fun _ => c))
    (hA : FullRecord 𝒢 P U h gA A) (hB : FullRecord 𝒦 P U h gB E)
    (hAs : ∀ ω, A ω ≤ U) (hEs : ∀ ω, E ω ≤ U)
    (hi : LQGMetric.CondIndepEv (MeasurableSpace.comap h inferInstance) 𝒢 𝒦 P)
    (hvh : ∀ᵐ ω ∂P, Harmonic (points (A ω)) (vA ω))
    (hvb : ∀ᵐ ω ∂P, ∀ z ∈ points (A ω), |vA ω z - c| ≤ 2 * heightGap)
    (hvm : ∀ᵐ ω ∂P, ∀ θ : Test U, tsupport θ ⊆ points (A ω) → gA ω θ = ∫ z, vA ω z * θ z)
    (hgb : ∀ θ : Test U, (∀ z, 0 ≤ θ z) →
      ∀ᵐ ω ∂P, |gA ω θ - c * ∫ z, θ z| ≤ 2 * heightGap * ∫ z, θ z)
    (hnull : ∀ᵐ ω ∂P, volume (points U \ points (A ω)) = 0)
    (cA : ∀ᵐ ω ∂P, ∀ y ∈ points (A ω),
      IsSimplyConnected (connectedComponentIn (points (A ω)) y))
    (he : Measurable[𝒦] e)
    (heb : ∀ᵐ ω ∂P, (points (E ω)).Nonempty → 2 * heightGap ≤ |e ω - c|)
    (cE : ∀ᵐ ω ∂P, (points (E ω)).Nonempty →
      IsConnected (points (E ω)) ∧ IsSimplyConnected (points (E ω)))
    (hme : ∀ᵐ ω ∂P, ∀ θ : Test U, tsupport θ ⊆ points (E ω) → gB ω θ = ∫ z, e ω * θ z) :
    ∀ᵐ ω ∂P, E ω ≤ A ω := by
  obtain ⟨φ, hφ⟩ := P25.exists_chart hU
  have hp : 0 < 2 * heightGap := mul_pos (by norm_num) P201.gap_pos
  have hcellE : ∀ᵐ ω ∂P, ∀ y ∈ points (E ω),
      IsSimplyConnected (connectedComponentIn (points (E ω)) y) := cE.mono fun ω h y hy => by
    rw [(h ⟨y, hy⟩).1.isPreconnected.connectedComponentIn hy]
    exact (h ⟨y, hy⟩).2
  have hh := P25.isGFF_fieldH (P := P) hφ hU.2 hA.hm hl
  have LA := lset_of hφ c hA hAs hvh hvm cA
  have LB := lset_of (v := fun ω _ => e ω) hφ c hB hEs
    (ae_of_all _ fun ω z _ => InnerProductSpace.harmonicAt_const (e ω)) hme hcellE
  have hci : LQGMetric.CondIndepEv
      (MeasurableSpace.comap (fun ω => P25.fieldH hφ c (h ω)) inferInstance) 𝒢 𝒦 P := by
    rw [P25.comap_fieldH_eq hφ]; exact hi
  have hcells : ∀ᵐ ω ∂P, ∀ z ∈ H \ (rem φ (A ω) ∪ rem φ (E ω)),
      IsSimplyConnected (connectedComponentIn (H \ (rem φ (A ω) ∪ rem φ (E ω))) z) := by
    filter_upwards [LA.cells, LB.cells] with ω h1 h2
    exact P1099.union_cells (LA.rel ω).2 (LB.rel ω).2 h1 h2
  obtain ⟨gC, vC, hC⟩ := hJ Ω 𝒢 𝒦 P _ _ _ _ _ _ _ hh LA LB hci hcells
  have hbd : BoundedFullMean P (fun ω => P25.fieldH hφ c (gA ω)) (2 * heightGap) :=
    fun δ hδ y => (hgb _ (push_nonneg hφ hδ y)).mono fun ω hω => pt_le hφ hp.le hδ y hω
  obtain ⟨D, hDc, hD, hdense⟩ := exists_points P (hA.om.mono hA.le le_rfl) hnull
  have key : ∀ w ∈ D, ∀ᵐ ω ∂P, w ∈ points (E ω) → E ω ≤ A ω := by
    intro w hw
    obtain ⟨z, hz, hzw⟩ := hφ.2.surjOn (hD w hw).1
    have hmemA : ∀ ω, z ∉ rem φ (A ω) ↔ w ∈ points (A ω) := fun ω => by
      have h1 : z ∈ H \ rem φ (A ω) ↔ z ∈ H ∩ φ ⁻¹' points (A ω) := by rw [compl_rem hφ (hAs ω)]
      exact ⟨fun h => hzw ▸ (h1.1 ⟨hz, h⟩).2, fun h => (h1.2 ⟨hz, by
        show φ z ∈ points (A ω); rw [hzw]; exact h⟩).2⟩
    have hmemE : ∀ ω, z ∉ rem φ (E ω) ↔ w ∈ points (E ω) := fun ω => by
      have h1 : z ∈ H \ rem φ (E ω) ↔ z ∈ H ∩ φ ⁻¹' points (E ω) := by rw [compl_rem hφ (hEs ω)]
      exact ⟨fun h => hzw ▸ (h1.1 ⟨hz, h⟩).2, fun h => (h1.2 ⟨hz, by
        show φ z ∈ points (E ω); rw [hzw]; exact h⟩).2⟩
    have havoid : ∀ᵐ ω ∂P, z ∉ rem φ (A ω) := (hD w hw).2.mono fun ω h => (hmemA ω).2 h
    have hwE : MeasurableSet[𝒦] {ω | w ∈ points (E ω)} := hB.om (P201.meas_mem w)
    have sgn : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ᵐ ω ∂P,
        ω ∈ {ω | w ∈ points (E ω)} ∩ {ω | 2 * heightGap ≤ σ * (e ω - c)} → E ω ≤ A ω := by
      intro σ hσ
      have hG : MeasurableSet[𝒦]
          ({ω | w ∈ points (E ω)} ∩ {ω | 2 * heightGap ≤ σ * (e ω - c)}) :=
        hwE.inter (((he.sub_const c).const_mul σ) measurableSet_Ici)
      have hx := P1020.ae_component_subset P802.Extremal_of 𝒢 𝒦 _ P _ _ _ _ _ gC _ _ vC
        hh LA LB hC le_sup_left le_sup_right (2 * heightGap) hp hbd z hz havoid _ hG
        (ae_of_all _ fun ω hω => (hmemE ω).2 hω.1) σ hσ (by
          filter_upwards [hvb] with ω hv hω y hy hyA
          have hy1 : y ∈ H \ rem φ (E ω) := connectedComponentIn_subset _ _ hy
          have hy2 : y ∈ H ∩ φ ⁻¹' points (A ω) := by
            rw [← compl_rem hφ (hAs ω)]; exact ⟨hy1.1, hyA⟩
          have h3 := abs_le.1 (hv _ hy2.2)
          have h4 : σ * (vA ω (φ y) - c) ≤ 2 * heightGap := by
            rcases hσ with rfl | rfl
            · rw [one_mul]; exact h3.2
            · rw [neg_one_mul]; exact neg_le.1 h3.1
          exact h4.trans hω.2)
      filter_upwards [hx, cE] with ω h1 h2 hω
      have hzE := (hmemE ω).2 hω.1
      have hcon : IsConnected (H \ rem φ (E ω)) := side_connected hφ (hEs ω) (h2 ⟨w, hω.1⟩).1
      have hs := h1 hω
      rw [hcon.isPreconnected.connectedComponentIn ⟨hz, hzE⟩] at hs
      have h5 := image_mono (f := φ) (hs.trans (connectedComponentIn_subset _ _))
      rwa [image_rem hφ (hEs ω), image_rem hφ (hAs ω)] at h5
    filter_upwards [sgn 1 (Or.inl rfl), sgn (-1) (Or.inr rfl), heb] with ω h1 h2 h3 hω
    have h4 := h3 ⟨w, hω⟩
    rcases le_total 0 (e ω - c) with h0 | h0
    · exact h1 ⟨hω, by show 2 * heightGap ≤ 1 * (e ω - c); rwa [one_mul, ← abs_of_nonneg h0]⟩
    · exact h2 ⟨hω, by show 2 * heightGap ≤ -1 * (e ω - c); rwa [neg_one_mul, ← abs_of_nonpos h0]⟩
  filter_upwards [(ae_ball_iff hDc).2 key] with ω hω
  rcases (points (E ω)).eq_empty_or_nonempty with h0 | h0
  · intro z hz; exact (h0 ▸ (show z ∈ points (E ω) from hz) : z ∈ (∅ : Set ℂ)).elim
  · obtain ⟨w, hwD, hwE⟩ := hdense _ (E ω).isOpen (hEs ω) h0
    exact hω w hwD hwE

end CriticalFK.P1211
