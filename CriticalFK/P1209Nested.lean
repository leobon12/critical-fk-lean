import CriticalFK.P1209Chart

/-! P1209: the Gaussian input of the comparison (`P1187.Nested`) for a side which may
contain the pole, in each of the countably many charts. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open IGBlueprint hiding H
open scoped Classical ENNReal
open QuantumZipper (H)
open InteractingSLE.GFF InteractingSLE.LocalSets
namespace CriticalFK.P1209
open S10 P801 P1183
open P25 (Fr rd covJ)
open P1074 (ScalarLawOn)
open P1187 (up Lifts Nested)

variable {Ω : Type} {𝒢 𝒥 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- One side of a wall with its own record, and a finer record of the intersection with
the side of a second wall. `v` is the harmonic mean of the finer record. -/
structure SideData (𝒢 𝒥 : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (W W₂ : Ω → S10.Wall) (s s₂ : Side) (A₀ G : Set Ω) (X X₂ M : PlaneTest → Ω → ℝ)
    (c : Ω → ℝ) (v : Ω → ℂ → ℝ) (r : Ω × ℂ → ℝ) : Prop where
  le1 : 𝒢 ≤ 𝒥
  le2 : 𝒥 ≤ mΩ
  mW : Measurable[𝒢] W
  mW₂ : Measurable[𝒥] W₂
  mA : MeasurableSet[𝒢] A₀
  mG : MeasurableSet[𝒥] G
  sub : G ⊆ A₀
  valid : ∀ᵐ ω ∂P, ω ∈ A₀ → (W ω).Valid
  valid₂ : ∀ᵐ ω ∂P, ω ∈ G → (W₂ ω).Valid
  mc : Measurable[𝒢] c
  mX : ∀ φ, Measurable (X φ)
  mX₂ : ∀ φ, Measurable (X₂ φ)
  mM : ∀ φ, Measurable[𝒥] (M φ)
  mr : Measurable r
  own : ∀ φ : PlaneTest, ScalarLawOn 𝒢 P (A₀ ∩ {ω | tsupport φ ⊆ points (sideWindow (W ω) s)})
    (X₂ φ) (fun ω => c ω * mass φ) (fun ω => greenCov (points (sideWindow (W ω) s)) φ φ)
  joint : ∀ φ : PlaneTest,
    ScalarLawOn 𝒥 P (G ∩ {ω | tsupport φ ⊆ points (sideWindow (W ω) s ⊓ sideWindow (W₂ ω) s₂)})
      (X φ) (M φ) (fun ω => greenCov (points (sideWindow (W ω) s ⊓ sideWindow (W₂ ω) s₂)) φ φ)
  agree : ∀ᵐ ω ∂P, ∀ φ, X φ ω = X₂ φ ω
  mean : ∀ᵐ ω ∂P, ω ∈ G →
    Harmonic (points (sideWindow (W ω) s ⊓ sideWindow (W₂ ω) s₂)) (v ω) ∧
    (∀ φ : PlaneTest, tsupport φ ⊆ points (sideWindow (W ω) s ⊓ sideWindow (W₂ ω) s₂) →
      M φ ω = ∫ z, v ω z * φ z) ∧
    ∀ z ∈ points (sideWindow (W ω) s ⊓ sideWindow (W₂ ω) s₂), r (ω, z) = v ω z

/-- The side in the chart `(k, n)`; empty if it is not contained in the disc. -/
def WA (k n : ℕ) (A₀ : Set Ω) (W : Ω → S10.Wall) (s : Side) (ω : Ω) : Window :=
  if ω ∈ A₀ ∧ sid (rationalPoint k) (W ω) s ≤ dsk n then sid (rationalPoint k) (W ω) s else ⊥

/-- The intersection in the chart `(k, n)`, without the origin. -/
def WC (k n : ℕ) (A₀ G : Set Ω) (W W₂ : Ω → S10.Wall) (s s₂ : Side) (ω : Ω) : Window :=
  if ω ∈ G then punct (WA k n A₀ W s ω ⊓ sid (rationalPoint k) (W₂ ω) s₂) else ⊥

/-- The difference of the two means in the chart `(k, n)`. -/
def dif (k n : ℕ) (c : Ω → ℝ) (r : Ω × ℂ → ℝ) (p : Ω × ℂ) : ℝ :=
  r (p.1, bk (rationalPoint k) (p.2 - lft n)) - c p.1

omit mΩ in
theorem WA_le (k n : ℕ) (A₀ : Set Ω) (W : Ω → S10.Wall) (s : Side) (ω : Ω) :
    WA k n A₀ W s ω ≤ dsk n := by
  unfold WA
  split_ifs with h
  · exact h.2
  · exact bot_le

omit mΩ in
theorem WC_le (k n : ℕ) (A₀ G : Set Ω) (W W₂ : Ω → S10.Wall) (s s₂ : Side) (ω : Ω) :
    WC k n A₀ G W W₂ s s₂ ω ≤ WA k n A₀ W s ω := by
  unfold WC
  split_ifs with h
  · exact (punct_le _).trans inf_le_left
  · exact bot_le

omit mΩ in
theorem measurable_WA {𝒜 : MeasurableSpace Ω} (k n : ℕ) {A₀ : Set Ω} {W : Ω → S10.Wall} (s : Side)
    (hW : Measurable[𝒜] W) (hA : MeasurableSet[𝒜] A₀) : Measurable[𝒜] (WA k n A₀ W s) := by
  have h : Measurable[𝒜] fun ω => sid (rationalPoint k) (W ω) s := (measurable_sid _ s).comp hW
  exact Measurable.ite (hA.inter (h (Lib.N25_1.measurableSet_le_window (dsk n)))) h
    measurable_const

omit mΩ in
theorem measurable_WC {𝒜 : MeasurableSpace Ω} (k n : ℕ) {A₀ G : Set Ω} {W W₂ : Ω → S10.Wall}
    (s s₂ : Side) (hW : Measurable[𝒜] W) (hW₂ : Measurable[𝒜] W₂) (hA : MeasurableSet[𝒜] A₀)
    (hG : MeasurableSet[𝒜] G) : Measurable[𝒜] (WC k n A₀ G W W₂ s s₂) := by
  have h : Measurable[𝒜] fun ω => sid (rationalPoint k) (W₂ ω) s₂ := (measurable_sid _ s₂).comp hW₂
  have h1 : Measurable[𝒜] fun ω => WA k n A₀ W s ω ⊓ sid (rationalPoint k) (W₂ ω) s₂ :=
    P201.meas_inf.comp (Measurable.prodMk (measurable_WA k n s hW hA) h)
  have e : ∀ V : Window, punct V = V ⊓ hole := fun V => by
    ext z; exact ⟨fun h => ⟨h.1, trivial, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  have h2 : Measurable[𝒜] fun ω => punct (WA k n A₀ W s ω ⊓ sid (rationalPoint k) (W₂ ω) s₂) := by
    simp only [e]
    exact P201.meas_inf.comp (Measurable.prodMk h1 measurable_const)
  exact Measurable.ite hG h2 measurable_const

theorem measurable_dif (k n : ℕ) {c : Ω → ℝ} {r : Ω × ℂ → ℝ} (hc : Measurable c)
    (hr : Measurable r) : Measurable (dif k n c r) := by
  have h : Measurable fun y : ℂ => bk (rationalPoint k) (y - lft n) := by
    unfold bk; fun_prop
  exact (hr.comp (measurable_fst.prodMk (h.comp measurable_snd))).sub (hc.comp measurable_fst)

variable {W W₂ : Ω → S10.Wall} {s s₂ : Side} {A₀ G : Set Ω} {X X₂ M : PlaneTest → Ω → ℝ}
    {c : Ω → ℝ} {v : Ω → ℂ → ℝ} {r : Ω × ℂ → ℝ}

theorem nested (D : SideData 𝒢 𝒥 P W W₂ s s₂ A₀ G X X₂ M c v r) (k n : ℕ) :
    Nested 𝒢 𝒥 P (fun ω => up (lft n) (WA k n A₀ W s ω))
      (fun ω => up (lft n) (WC k n A₀ G W W₂ s s₂ ω)) (dif k n c r) := by
  intro δ hδ y
  set a : ℂ := rationalPoint k with ha
  by_cases hB : closedBall (y - lft n) δ ⊆ points hole
  swap
  · refine Or.inl fun ω h => hB ((P1187.free_ball hδ h).trans fun z hz => ?_)
    unfold WC at hz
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
  set S : Ω → Window := fun ω => sideWindow (W ω) s with hS
  set O : Ω → Window := fun ω => sideWindow (W ω) s ⊓ sideWindow (W₂ ω) s₂ with hO
  have mS : Measurable[𝒢] S := (P206.measurable_sideWindow s).comp D.mW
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
  have n2 : ∀ᵐ ω ∂P, ω ∈ A → 0 ≤ greenCov (points (S ω)) φ φ := by
    filter_upwards [D.valid] with ω h hω
    have hc : ⇑(asTest (S ω) φ) = ⇑φ := Lib.N2_3.coe_asTest φ hω.2
    have := Lib.N26_1Fin.greenCov_nonneg (P206.side_admissible (h hω.1) s) le_rfl (asTest (S ω) φ)
    rwa [hc] at this
  have n0 : ∀ᵐ ω ∂P, ω ∈ C → 0 ≤ greenCov (points (O ω)) φ φ := by
    filter_upwards [D.valid] with ω h hω
    have hc : ⇑(asTest (S ω) φ) = ⇑φ :=
      Lib.N2_3.coe_asTest φ (hω.2.trans fun _ k => k.1)
    have := Lib.N26_1Fin.greenCov_nonneg (P206.side_admissible (h (D.sub hω.1)) s)
      (show O ω ≤ S ω from inf_le_left) (asTest (S ω) φ)
    rwa [hc] at this
  refine ⟨C.indicator (X φ), A.indicator (X₂ φ), C.indicator (M φ),
    A.indicator fun ω => c ω * mass φ,
    C.indicator (fun ω => max (greenCov (points (O ω)) φ φ) 0),
    A.indicator (fun ω => max (greenCov (points (S ω)) φ φ) 0),
    (D.mX φ).indicator (D.le2 _ mC), (D.mX₂ φ).indicator (h𝒢 _ mA),
    P1187.condGauss_of_scalar h𝒢 mA (D.mX₂ φ) (D.mc.mul_const _) (gr mS) n2 (D.own φ),
    P1187.condGauss_of_scalar D.le2 mC (D.mX φ) (D.mM φ) (gr mO) n0 (D.joint φ), ?_⟩
  filter_upwards [D.valid, D.valid₂, D.agree, D.mean, n0, n2] with ω hv hv₂ hag hm n0 n2 hF
  have hball := P1187.free_ball hδ hF
  have hy : δ < y.im := by have := hF.1; linarith
  have hy0 : y - lft n ∈ points (WC k n A₀ G W W₂ s s₂ ω) := hball (mem_closedBall_self hδ.le)
  have hG : ω ∈ G := by
    by_contra h
    rw [WC, ite_eq_right h] at hy0
    exact hy0.elim
  have hL : ω ∈ A₀ ∧ sid a (W ω) s ≤ dsk n := by
    by_contra h
    have := WC_le k n A₀ G W W₂ s s₂ ω hy0
    rw [WA, ite_eq_right h] at this
    exact this.elim
  have eA : WA k n A₀ W s ω = sid a (W ω) s := ite_eq_left hL
  have eC : WC k n A₀ G W W₂ s s₂ ω = punct (sid a (W ω) s ⊓ sid a (W₂ ω) s₂) := by
    rw [WC, ite_eq_left hG, eA]
  have hW := hv hL.1
  have mt : Match a (O ω) (punct (sid a (W ω) s ⊓ sid a (W₂ ω) s₂)) :=
    ((match_sid a hW s).inf (match_sid a (hv₂ hG) s₂)).punct
  rw [eC] at hball hy0
  have hs : tsupport φ ⊆ points (O ω) := support_pull mt (hsupp.trans hball)
  have hωC : ω ∈ C := ⟨hG, hs⟩
  have hωA : ω ∈ A := ⟨hL.1, hs.trans fun _ k => k.1⟩
  have haS : a ∉ points (S ω) := fun h => off_of_dsk hW hL.2 (by
    rw [P206.points_side] at h; exact h)
  obtain ⟨m1, m2, m3⟩ := hm hG
  simp only [indicator_of_mem hωA, indicator_of_mem hωC, max_eq_left (n0 hωC),
    max_eq_left (n2 hωA)]
  have hz : bk a (y - lft n) ∈ points (O ω) := (mt _ hy0.2).1 hy0
  refine ⟨hag φ, ?_, ?_⟩
  · rw [hφ1, mul_one, dif, m2 φ hs, m3 _ hz]
    congr 1
    rw [hφ, integral_pull]
    have h0 : Harmonic (points (punct (sid a (W ω) s ⊓ sid a (W₂ ω) s₂)))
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
        hball.trans fun _ h => hL.2 h.1.1
      have e1 : ⇑χ = ⇑(M₀⁻¹ • (bumpTest (y - lft n) hδ hBd : Test (dsk n))) := by
        funext z; rw [hχc]; rfl
      rw [e1, P1131.greenCov_smul hadm hV, P1187.covJ_up (lifts_of_dsk hV) hδ hy rfl, inv_pow,
        div_eq_inv_mul]
      rfl
    rw [hφ, green_pull (match_sid a hW s) haS, green_pull mt fun h => haS h.1, eA, eC,
      g _ hL.2, g _ ((punct_le _).trans (inf_le_left.trans hL.2)), P25.rd, ← sub_div]

end CriticalFK.P1209
