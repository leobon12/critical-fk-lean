import CriticalFK.P1371Chart
import CriticalFK.P1209Data

/-! P1371: the Gaussian input of the comparison (`P1187.Nested`) for a random window
which is a side of some wall, and the bound for its averaged errors in every chart. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open IGBlueprint hiding H
open scoped Classical ENNReal
open QuantumZipper (H)
open InteractingSLE.GFF InteractingSLE.LocalSets
namespace CriticalFK.P1371
open S10 P801 P1209
open P1183 hiding dsk
open P25 (Fr rd covJ kap)
open P25.Disc
open P1187 (up Lifts Nested side_bound measurable_J)

variable {Ω : Type} {𝒢 𝒥 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {S : Ω → Window} {W₂ : Ω → S10.Wall} {s₂ : Side} {A₀ G : Set Ω}
  {X M : PlaneTest → Ω → ℝ} {c : Ω → ℝ} {v : Ω → ℂ → ℝ} {r : Ω × ℂ → ℝ}

theorem nested (D : CellData 𝒢 𝒥 P S W₂ s₂ A₀ G X M c v r) (k n : ℕ) :
    Nested 𝒢 𝒥 P (fun ω => up (lft n) (TA k n A₀ S ω))
      (fun ω => up (lft n) (TC k n A₀ G S W₂ s₂ ω)) (dif k n c r) := by
  intro δ hδ y
  set a : ℂ := rationalPoint k with ha
  by_cases hB : closedBall (y - lft n) δ ⊆ points hole
  swap
  · refine Or.inl fun ω h => hB ((P1187.free_ball hδ h).trans fun z hz => ?_)
    unfold TC at hz
    split_ifs at hz with hG
    · exact mem_hole.2 hz.2
    · exact hz.elim
  right
  set M₀ : ℝ := δ ^ 2 * bumpMass with hM
  have hM0 : M₀ ≠ 0 := by have := bumpMass_pos; positivity
  set β : Test hole := bumpTest (y - lft n) hδ hB with hβ
  have hβc : ⇑β = bumpFun (y - lft n) δ := coe_bumpTest _ _ _
  set χ : Test hole := M₀⁻¹ • β with hχ
  have hχc : ∀ z, χ z = M₀⁻¹ * bumpFun (y - lft n) δ z := fun z => by rw [← hβc]; rfl
  have hχ1 : ∫ z, χ z = 1 := by
    simp_rw [hχc]; rw [integral_const_mul, P1187.integral_bump hδ, inv_mul_cancel₀ hM0]
  have hsupp : tsupport χ ⊆ closedBall (y - lft n) δ := by
    refine closure_minimal (fun z hz => ?_) isClosed_closedBall
    by_contra hc
    exact hz (by
      rw [hχc, bumpFun_eq_zero hδ (not_le.1 fun k => hc (mem_closedBall.2 k)).le, mul_zero])
  set φ : PlaneTest := pull a χ with hφ
  have hφ1 : mass φ = 1 := (mass_pull a χ).trans hχ1
  have hK := φ.hasCompactSupport.isCompact
  have h𝒢 : 𝒢 ≤ mΩ := D.le1.trans D.le2
  set O : Ω → Window := fun ω => S ω ⊓ sideWindow (W₂ ω) s₂ with hO
  have mS : Measurable[𝒢] S := D.mS
  have mO : Measurable[𝒥] O := P201.meas_inf.comp (Measurable.prodMk (mS.mono D.le1 le_rfl)
    ((P206.measurable_sideWindow s₂).comp D.mW₂))
  have gr : ∀ {𝒜 : MeasurableSpace Ω} {O : Ω → Window}, Measurable[𝒜] O →
      Measurable[𝒜] fun ω => greenCov (points (O ω)) φ φ := fun hO =>
    Lib.N21_2Fin.measurable_greenCov_open (fun ω => (_ : Window).isOpen)
      (fun _ hK => hO (Lib.N2_3.measurableSet_subset_window hK)) φ φ
  set A : Set Ω := A₀ ∩ {ω | tsupport φ ⊆ points (S ω)} with hA
  set C : Set Ω := G ∩ {ω | tsupport φ ⊆ points (O ω)} with hC
  have mA : MeasurableSet[𝒢] A := D.mA.inter (mS (Lib.N2_3.measurableSet_subset_window hK))
  have mC : MeasurableSet[𝒥] C := D.mG.inter (mO (Lib.N2_3.measurableSet_subset_window hK))
  have hadm : ∀ {O : Window}, (∃ (Y : S10.Wall) (u : Side), Y.Valid ∧ O = sideWindow Y u) →
      LQGMetric.ZBAdmissible O := by
    rintro _ ⟨Y, u, hY, rfl⟩
    exact P206.side_admissible hY u
  have n2 : ∀ᵐ ω ∂P, ω ∈ A → 0 ≤ greenCov (points (S ω)) φ φ := by
    filter_upwards [D.valid] with ω h hω
    have hc : ⇑(asTest (S ω) φ) = ⇑φ := Lib.N2_3.coe_asTest φ hω.2
    have := Lib.N26_1Fin.greenCov_nonneg (hadm (h hω.1)) le_rfl (asTest (S ω) φ)
    rwa [hc] at this
  have n0 : ∀ᵐ ω ∂P, ω ∈ C → 0 ≤ greenCov (points (O ω)) φ φ := by
    filter_upwards [D.valid] with ω h hω
    have hc : ⇑(asTest (S ω) φ) = ⇑φ :=
      Lib.N2_3.coe_asTest φ (hω.2.trans fun _ k => k.1)
    have := Lib.N26_1Fin.greenCov_nonneg (hadm (h (D.sub hω.1)))
      (show O ω ≤ S ω from inf_le_left) (asTest (S ω) φ)
    rwa [hc] at this
  refine ⟨C.indicator (X φ), A.indicator (X φ), C.indicator (M φ),
    A.indicator fun ω => c ω * mass φ,
    C.indicator (fun ω => max (greenCov (points (O ω)) φ φ) 0),
    A.indicator (fun ω => max (greenCov (points (S ω)) φ φ) 0),
    (D.mX φ).indicator (D.le2 _ mC), (D.mX φ).indicator (h𝒢 _ mA),
    P1187.condGauss_of_scalar h𝒢 mA (D.mX φ) (D.mc.mul_const _) (gr mS) n2 (D.own φ),
    P1187.condGauss_of_scalar D.le2 mC (D.mX φ) (D.mM φ) (gr mO) n0 (D.joint φ), ?_⟩
  filter_upwards [D.valid, D.valid₂, D.mean, n0, n2] with ω hv hv₂ hm n0 n2 hF
  have hball := P1187.free_ball hδ hF
  have hy : δ < y.im := by have := hF.1; linarith
  have hy0 : y - lft n ∈ points (TC k n A₀ G S W₂ s₂ ω) := hball (mem_closedBall_self hδ.le)
  have hG : ω ∈ G := by
    by_contra h
    rw [TC, ite_eq_right h] at hy0
    exact hy0.elim
  have hL : ω ∈ A₀ ∧ P1211.fil (P1211.pre a (S ω)) ≤ dsk n := by
    by_contra h
    have := TC_le k n A₀ G S W₂ s₂ ω hy0
    rw [TA, ite_eq_right h] at this
    exact this.elim
  obtain ⟨Y, u, hW, eS⟩ := hv hL.1
  have eT : P1211.fil (P1211.pre a (S ω)) = sid a Y u := by rw [eS, sid_eq a hW]
  have eA : TA k n A₀ S ω = sid a Y u := (ite_eq_left hL).trans eT
  have hLd : sid a Y u ≤ dsk n := eT ▸ hL.2
  have eC : TC k n A₀ G S W₂ s₂ ω = punct (sid a Y u ⊓ sid a (W₂ ω) s₂) := by
    rw [TC, ite_eq_left hG, eA]
  have mt : Match a (O ω) (punct (sid a Y u ⊓ sid a (W₂ ω) s₂)) :=
    ((show Match a (S ω) (sid a Y u) from eS ▸ match_sid a hW u).inf (match_sid a (hv₂ hG) s₂)).punct
  rw [eC] at hball hy0
  have hs : tsupport φ ⊆ points (O ω) := support_pull mt (hsupp.trans hball)
  have hωC : ω ∈ C := ⟨hG, hs⟩
  have hωA : ω ∈ A := ⟨hL.1, hs.trans fun _ k => k.1⟩
  have haS : a ∉ points (S ω) := fun h => off_of_dsk hW hLd (by
    rw [eS, P206.points_side] at h; exact h)
  obtain ⟨m1, m2, m3⟩ := hm hG
  simp only [indicator_of_mem hωA, indicator_of_mem hωC, max_eq_left (n0 hωC),
    max_eq_left (n2 hωA)]
  have hz : bk a (y - lft n) ∈ points (O ω) := (mt _ hy0.2).1 hy0
  refine ⟨trivial, ?_, ?_⟩
  · rw [hφ1, mul_one, dif, m2 φ hs, m3 _ hz]
    congr 1
    rw [hφ, integral_pull]
    have h0 : Harmonic (points (punct (sid a Y u ⊓ sid a (W₂ ω) s₂)))
        (fun w => v ω (bk a w)) :=
      LQGMetric.harmonicOnNhd_comp_holo (O ω).isOpen (TopologicalSpace.Opens.isOpen _) m1
        (fun w hw => ((differentiableAt_inv hw.2).add_const a).differentiableWithinAt)
        fun w hw => (mt w hw.2).1 hw
    have h1 := integral_mul_bumpFun_of_harmonic (TopologicalSpace.Opens.isOpen _) h0 hδ hball
    have h2 : (fun z => v ω (bk a z) * χ z) =
        fun z => M₀⁻¹ * (v ω (bk a z) * bumpFun (y - lft n) δ z) := by
      funext z; rw [hχc]; ring
    rw [h2, integral_const_mul, h1, ← hM]
    field_simp
  · have g : ∀ V : Window, V ≤ dsk n → greenCov (points V) χ χ =
        covJ δ hδ (up (lft n) V) y y / M₀ ^ 2 := fun V hV => by
      have hadm : LQGMetric.ZBAdmissible (dsk n) :=
        LQGMetric.zbAdmissible_of_isBounded isBounded_ball
      have hBd : closedBall (y - lft n) δ ⊆ points (dsk n) :=
        hball.trans fun _ h => hLd h.1.1
      have e1 : ⇑χ = ⇑(M₀⁻¹ • (bumpTest (y - lft n) hδ hBd : Test (dsk n))) := by
        funext z; rw [hχc]; rfl
      rw [e1, P1131.greenCov_smul hadm hV, P1187.covJ_up (lifts_of_dsk hV) hδ hy rfl, inv_pow,
        div_eq_inv_mul]
      rfl
    rw [hφ, green_pull (show Match a (S ω) (sid a Y u) from eS ▸ match_sid a hW u) haS, green_pull mt fun h => haS h.1, eA, eC,
      g _ hLd, g _ ((punct_le _).trans (inf_le_left.trans hLd)), P25.rd, ← sub_div]

/-- The averaged error of the window in the chart `(k, n)`, seen from the point `z`. -/
def JT (k n : ℕ) (A₀ G : Set Ω) (S : Ω → Window) (W₂ : Ω → S10.Wall) (s₂ : Side) (c : Ω → ℝ)
    (r : Ω × ℂ → ℝ) (z : ℂ) (η T ρ : ℝ) (ω : Ω) : ℝ≥0∞ :=
  P1187.J η T ρ (up (lft n) (TA k n A₀ S ω)) (up (lft n) (TC k n A₀ G S W₂ s₂ ω)) z
    fun y => dif k n c r (ω, y)

omit [IsProbabilityMeasure P] in
theorem measurable_JT (D : CellData 𝒢 𝒥 P S W₂ s₂ A₀ G X M c v r) (k n : ℕ) (z : ℂ)
    (η T ρ : ℝ) : Measurable (JT k n A₀ G S W₂ s₂ c r z η T ρ) := by
  have h := D.le1.trans D.le2
  exact measurable_J
    ((P1187.measurable_up _).comp (measurable_TA k n (D.mS.mono h le_rfl) (h _ D.mA)))
    (fun ω => P1187.up_rel _ _)
    ((P1187.measurable_up _).comp (measurable_TC k n s₂ (D.mS.mono h le_rfl)
      (D.mW₂.mono D.le2 le_rfl) (h _ D.mA) (D.le2 _ D.mG)))
    (fun ω => P1187.up_rel _ _) (measurable_dif k n (D.mc.mono h le_rfl) D.mr) η T ρ z

theorem bound_JT (D : CellData 𝒢 𝒥 P S W₂ s₂ A₀ G X M c v r) (k n : ℕ) (z : ℂ)
    {η : ℝ} (hη : 0 < η) (T : ℝ) {ρ : ℝ} (hρ : ρ < 1) :
    ∫⁻ ω, JT k n A₀ G S W₂ s₂ c r z η T ρ ω ∂P ≤ kap η T * mass (ball 0 ρ) := by
  have h := D.le1.trans D.le2
  refine side_bound (nested D k n) D.le1
    ((P1187.measurable_up _).comp (measurable_TA k n D.mS D.mA)) (fun ω => P1187.up_rel _ _)
    ((P1187.measurable_up _).comp (measurable_TC k n s₂ (D.mS.mono D.le1 le_rfl)
      D.mW₂ (D.le1 _ D.mA) D.mG)) (fun ω => P1187.up_rel _ _)
    (measurable_dif k n (D.mc.mono h le_rfl) D.mr) D.le2 ?_ hη T hρ z
  filter_upwards [D.valid] with ω hv y hy
  by_cases hL : ω ∈ A₀ ∧ P1211.fil (P1211.pre (rationalPoint k) (S ω)) ≤ dsk n
  · obtain ⟨Y, u, hY, eS⟩ := hv hL.1
    have eT : P1211.fil (P1211.pre (rationalPoint k) (S ω)) = sid (rationalPoint k) Y u := by
      rw [eS, sid_eq _ hY]
    have e : TA k n A₀ S ω = sid (rationalPoint k) Y u := (ite_eq_left hL).trans eT
    simp only [e] at hy ⊢
    exact simply_up hY (eT ▸ hL.2) y hy
  · have e : TA k n A₀ S ω = ⊥ := ite_eq_right hL
    rw [e, P1187.compl_up] at hy
    exact hy.2.elim

omit mΩ in
/-- At one sample the averaged error is the one of the wall and of the harmonic mean. -/
theorem JT_eq {k n : ℕ} {ω : Ω} {Y : S10.Wall} {u : Side} {f : ℂ → ℝ} {z t ρ : _}
    (hA : ω ∈ A₀) (hG : ω ∈ G) (hY : Y.Valid) (hW₂ : (W₂ ω).Valid) (eS : S ω = sideWindow Y u)
    (hk : sid (rationalPoint k) Y u ≤ dsk n)
    (hr : ∀ y ∈ points (S ω ⊓ sideWindow (W₂ ω) s₂), r (ω, y) = f y) :
    JT k n A₀ G S W₂ s₂ c r ((z - rationalPoint k)⁻¹ + lft n) t t⁻¹ ρ ω =
      Err k n Y (W₂ ω) u s₂ (c ω) f z t ρ := by
  have eT : P1211.fil (P1211.pre (rationalPoint k) (S ω)) = sid (rationalPoint k) Y u := by
    rw [eS, sid_eq _ hY]
  have eA : TA k n A₀ S ω = sid (rationalPoint k) Y u :=
    (ite_eq_left ⟨hA, by rw [eT]; exact hk⟩).trans eT
  have eC : TC k n A₀ G S W₂ s₂ ω =
      punct (sid (rationalPoint k) Y u ⊓ sid (rationalPoint k) (W₂ ω) s₂) := by
    rw [TC, ite_eq_left hG, eA]
  rw [JT, Err, eA, eC]
  refine J_congr fun y hy => ?_
  rw [P1187.compl_up] at hy
  have h1 := (((match_sid (rationalPoint k) hY u).inf
    (match_sid (rationalPoint k) hW₂ s₂)).punct _ hy.2.2).1 hy.2
  rw [dif, hr _ (by rw [eS]; exact h1)]

end CriticalFK.P1371
