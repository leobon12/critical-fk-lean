import CriticalFK.P766JP856Inner

/-! Copy of `P856` for the path `jumpReadout` (P766).
P856: **the Markov property at a passage** (`P470.Gap5`): from the continuation of the exploration behind the passage, the fresh field in the
remaining disk, the invariance under automorphisms and the law of the remaining disk. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal BoundedContinuousFunction Classical
namespace CriticalFK.P766.J.P856
open CriticalFK.P470
open S05 S07 S11 S44 P470
open P104 (cn ctest GoodD jInt model)
open F04 (positiveQuadrant)
open LQGMetric (CoordJ pairJ pairJInv)

variable {a : Bool} {r : ℝ}

/-- The canonical field of a disk in coordinates. -/
def pc (d : MarkedD) : CoordJ → ℝ := pairJ hWin (cn 2 d)

theorem measurable_pc : Measurable pc := (LQGMetric.measurableEmbedding_pairJ hWin).measurable.comp (P104.measurable_canon1 2)

theorem jInt_pc {v : ℝ × ℝ} (hv : v ∈ positiveQuadrant) (Φ : (CoordJ → ℝ) →ᵇ ℝ≥0) : jInt 2 (ctest 2 Φ) v = ∫⁻ d, Φ (pc d) ∂J 2 v :=
  lintegral_congr_ae ((ae_goodD hv).mono fun _ hd => ctest_cn hd Φ)

/-- The test with one more condition on the frozen path. -/
def cut (a : Bool) (r : ℝ) {n : ℕ} (τ : Tst n) {C : Set LengthPath} (hC : MeasurableSet C) : Tst n where
  θ := (fr a r ⁻¹' C).indicator τ.θ
  p := τ.p
  G := τ.G
  mθ := τ.mθ.indicator (measurable_fr hC)
  mp := τ.mp
  mG := τ.mG
  iG := τ.iG
  lθ := fun v => (indicator_le_self _ _ v).trans (τ.lθ v)
  lG := τ.lG

theorem cut_W {n : ℕ} (τ : Tst n) {C : Set LengthPath} (hC : MeasurableSet C) (E : S05.E) :
    (cut a r τ hC).W E = τ.W E * C.indicator 1 (fr a r E.lengths) := by
  show (fr a r ⁻¹' C).indicator τ.θ E.lengths * _ = τ.θ E.lengths * _ * _
  by_cases h : fr a r E.lengths ∈ C
  · rw [indicator_of_mem (show E.lengths ∈ fr a r ⁻¹' C from h), indicator_of_mem h, Pi.one_apply, mul_one]; rfl
  · rw [indicator_of_notMem (show E.lengths ∉ fr a r ⁻¹' C from h), indicator_of_notMem h, zero_mul, mul_zero]

theorem cut_open {n : ℕ} {τ : Tst n} (h : τ.Closed (hit a r)) {C : Set LengthPath} (hC : MeasurableSet C) : (cut a r τ hC).Open (hit a r) := by
  refine Tst.Closed.open _ fun v v' s h1 h2 => ⟨?_, (h v v' s h1 h2).2⟩
  show (fr a r ⁻¹' C).indicator τ.θ v' = (fr a r ⁻¹' C).indicator τ.θ v
  simp only [indicator, mem_preimage, fr_stable h1 h2, (h v v' s h1 h2).1]

theorem cut_ok {n : ℕ} {τ : Tst n} (h : τ.Ok (hit a r)) {C : Set LengthPath} (hC : MeasurableSet C) : (cut a r τ hC).Ok (hit a r) :=
  fun v hv => h v fun h0 => hv (by
    show (fr a r ⁻¹' C).indicator τ.θ v = 0
    simp only [indicator, h0, ite_self])

/-- The disk with the split at the end of the frozen path. -/
def kV (a : Bool) (r : ℝ) : Kernel LengthPath MarkedD := jKer.comap (V a r) measurable_V
instance : IsFiniteKernel (kV a r) := by unfold kV; infer_instance
theorem kV_apply (p : LengthPath) : kV a r p = J 2 (V a r p) := rfl

/-- **The law of the frozen path and the canonical field of the remaining disk.** -/
theorem law_eq (H : Hyp) {z : Split} (T : Typ z) (hF : Finite1 z a r) (U : UptoLaw z (hit a r)) {n : ℕ} (τ : Tst n)
    (hcl : τ.Closed (hit a r)) (hok : τ.Ok (hit a r)) {Q : Measure (MarkedD × Fld dWin)} [IsFiniteMeasure Q] (hQ : Q ≪ sL z)
    (wd : ∀ g : MarkedD × Fld dWin → ℝ≥0∞, ∫⁻ w, τ.W (ex w) * g w ∂sL z = ∫⁻ w, g w ∂Q)
    (hc : AEMeasurable (fun w => cS a r w) (sL z)) :
    Q.map (fun w => (fr a r (Ln w), pc (cS a r w))) = ((Q.map fun w => fr a r (Ln w)) ⊗ₘ kV a r).map fun q => (q.1, pc q.2) := by
  have mf : AEMeasurable (fun w => fr a r (Ln w)) Q := (measurable_fr.comp_aemeasurable (H.aem_ln T)).mono_ac hQ
  have mc : AEMeasurable (fun w => pc (cS a r w)) Q := (measurable_pc.comp_aemeasurable hc).mono_ac hQ
  have mg : Measurable fun q : LengthPath × MarkedD => (q.1, pc q.2) := measurable_fst.prodMk (measurable_pc.comp measurable_snd)
  have hF' := hQ.ae_le hF
  -- one test on each side
  have key : ∀ {C : Set LengthPath}, MeasurableSet C → ∀ Φ : (CoordJ → ℝ) →ᵇ ℝ≥0,
      ∫⁻ w, C.indicator 1 (fr a r (Ln w)) * Φ (pc (cS a r w)) ∂Q =
        ∫⁻ w, C.indicator 1 (fr a r (Ln w)) * ∫⁻ d, Φ (pc d) ∂kV a r (fr a r (Ln w)) ∂Q := by
    intro C hC Φ
    have h := U n (cut a r τ hC) (cut_open hcl hC) (cut_ok hok hC) Φ
    simp only [cut_W, mul_assoc] at h
    rw [wd, wd] at h
    refine Eq.trans (lintegral_congr_ae ?_) (h.trans (lintegral_congr_ae ?_))
    · filter_upwards [hQ.ae_le (H.ae_smp T), hF'] with w S ⟨e, h1, h2, _⟩
      exact congrArg _ (post_cS S h1 h2 Φ).symm
    · filter_upwards [hF'] with w ⟨e, h1, _, h3⟩
      have h4 : (Ln w).val (hit a r (Ln w)).toNNReal = V a r (fr a r (Ln w)) := by rw [V_fr h1, h1, ENNReal.toNNReal_coe]
      have h5 : V a r (fr a r (Ln w)) ∈ positiveQuadrant := by rw [V_fr h1]; exact h3
      refine congrArg _ ?_
      rw [h4, jInt_pc h5]; rfl
  refine Measure.ext_prod fun {C B} hC hB => ?_
  -- for a fixed set of paths two finite measures on the coordinates
  have mC : Measurable (C.indicator (1 : LengthPath → ℝ≥0∞)) := measurable_one.indicator hC
  let slc : Measure (LengthPath × (CoordJ → ℝ)) → Measure (CoordJ → ℝ) := fun ρ => (ρ.restrict (Prod.fst ⁻¹' C)).map Prod.snd
  have hR : ∀ ρ, slc ρ B = ρ (C ×ˢ B) := fun ρ => by
    show ((ρ.restrict (Prod.fst ⁻¹' C)).map Prod.snd) B = _
    rw [Measure.map_apply measurable_snd hB, Measure.restrict_apply (measurable_snd hB), inter_comm]; rfl
  have hI : ∀ (ρ : Measure (LengthPath × (CoordJ → ℝ))) (Φ : (CoordJ → ℝ) →ᵇ ℝ≥0),
      ∫⁻ y, Φ y ∂(slc ρ) = ∫⁻ q, C.indicator 1 q.1 * Φ q.2 ∂ρ := fun ρ Φ => by
    have m1 : Measurable fun y : CoordJ → ℝ => ((Φ y : ℝ≥0) : ℝ≥0∞) := Φ.continuous.measurable.coe_nnreal_ennreal
    show ∫⁻ y, Φ y ∂((ρ.restrict (Prod.fst ⁻¹' C)).map Prod.snd) = _
    rw [lintegral_map m1 measurable_snd, ← lintegral_indicator (measurable_fst hC)]
    refine lintegral_congr fun q => ?_
    by_cases h : q.1 ∈ C
    · rw [indicator_of_mem (show q ∈ Prod.fst ⁻¹' C from h), indicator_of_mem h, Pi.one_apply, one_mul]
    · rw [indicator_of_notMem (show q ∉ Prod.fst ⁻¹' C from h), indicator_of_notMem h, zero_mul]
  rw [← hR, ← hR]
  refine congrArg (fun m : Measure (CoordJ → ℝ) => m B) ?_
  refine ext_of_forall_lintegral_eq_of_IsFiniteMeasure fun Φ => ?_
  have m1 : Measurable fun y : CoordJ → ℝ => ((Φ y : ℝ≥0) : ℝ≥0∞) := Φ.continuous.measurable.coe_nnreal_ennreal
  have m2 : Measurable fun q : LengthPath × (CoordJ → ℝ) => C.indicator (1 : LengthPath → ℝ≥0∞) q.1 * Φ q.2 :=
    (mC.comp measurable_fst).mul (m1.comp measurable_snd)
  have m3 : Measurable fun q : LengthPath × MarkedD => C.indicator (1 : LengthPath → ℝ≥0∞) q.1 * Φ (pc q.2) := m2.comp mg
  rw [hI, hI, lintegral_map' m2.aemeasurable (mf.prodMk mc), lintegral_map m2 mg, Measure.lintegral_compProd m3,
    lintegral_map' (Measurable.lintegral_kernel_prod_right' (κ := kV a r) m3).aemeasurable mf]
  refine (key hC Φ).trans (lintegral_congr fun w => ?_)
  exact (lintegral_const_mul _ (m1.comp measurable_pc)).symm

/-- **The Markov property at a passage.** -/
theorem Gap5_of : CriticalFK.P766.J.Gap5 := by
  intro H z a r T hF hT C Fr M U n τ hcl hok Υ m1 m2
  have i1 : IsProbabilityMeasure (J 2 z) := J_prob T.pos
  have i2 : IsProbabilityMeasure (sL z) := by
    show IsProbabilityMeasure ((J 2 z).prod (levelLaw 0)); infer_instance
  have s1 : StandardBorelSpace (FiniteMeasure ℂ) := P189.finite_standard
  have s2 : StandardBorelSpace MarkedD := P155.marked_standard
  have s3 : StandardBorelSpace (Fld dWin) := LQGMetric.standardBorelSpace_distOn _
  have hW : AEMeasurable (fun w => τ.W (ex w)) (sL z) := τ.aemW T.meas
  obtain ⟨mX, FL⟩ := Fr
  have FL := FL n τ hcl hok
  set Q := (sL z).withDensity fun w => τ.W (ex w) with hQd
  have hQ : Q ≪ sL z := withDensity_absolutelyContinuous _ _
  have i3 : IsFiniteMeasure Q := isFiniteMeasure_withDensity (ne_top_of_le_ne_top (measure_ne_top (sL z) univ)
    ((lintegral_mono fun w => τ.W_le _).trans (by rw [lintegral_one])))
  have wd : ∀ g : MarkedD × Fld dWin → ℝ≥0∞, ∫⁻ w, τ.W (ex w) * g w ∂sL z = ∫⁻ w, g w ∂Q := fun g =>
    (lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _ hW (ae_of_all _ fun w => (τ.W_le _).trans_lt ENNReal.one_lt_top) g).symm
  rw [wd, wd]
  have law := law_eq H T hF U τ hcl hok hQ wd mX.fst.snd
  have mY : AEMeasurable (fun w => (fr a r (Ln w), cS a r w)) Q := mX.fst.mono_ac hQ
  have mX := mX.mono_ac hQ
  have mf : AEMeasurable (fun w => fr a r (Ln w)) Q := mY.fst
  have mZ : AEMeasurable (fun w => (fr a r (Ln w), pc (cS a r w))) Q := mf.prodMk (measurable_pc.comp_aemeasurable mY.snd)
  have hV : ∀ᵐ w ∂Q, vE a r w = V a r (fr a r (Ln w)) ∧ vE a r w ∈ positiveQuadrant := by
    filter_upwards [hQ.ae_le hF] with w ⟨e, h1, _, h3⟩
    have h4 : vE a r w = (Ln w).val e := by unfold vE eT; rw [h1, ENNReal.toNNReal_coe]
    exact ⟨by rw [h4, V_fr h1], by rw [h4]; exact h3⟩
  -- the integrand in terms of the remaining disk and its field
  let Ψ : (LengthPath × MarkedD) × Fld dWin → ℝ≥0∞ := fun q => Υ q.1.1 (rd0 (V a r q.1.1) q.1.2 (gE (q.1.2, q.2)))
  let h : LengthPath × (CoordJ → ℝ) → ℝ≥0∞ := fun q => ∫⁻ k, Υ q.1 (rd0 (V a r q.1) (model 2 (pairJInv hWin q.2, V a r q.1))
    (gE (model 2 (pairJInv hWin q.2, V a r q.1), k))) ∂levelLaw 0
  have hh : ∀ p d, h (p, pc d) = ∫⁻ k, Υ p (rd0 (V a r p) (model 2 (cn 2 d, V a r p)) (gE (model 2 (cn 2 d, V a r p), k))) ∂levelLaw 0 :=
    fun p d => by simp only [h, pc, LQGMetric.pairJInv_pairJ]
  have e1 : (fun w => Υ (fr a r (Ln w)) (rd (ex w) (eT a r w))) =ᵐ[Q] fun w => Ψ ((fr a r (Ln w), cS a r w), cK a r w) := by
    filter_upwards [hQ.ae_le C, hV] with w ⟨_, _, _, c⟩ v
    show Υ _ _ = Υ _ (rd0 (V a r (fr a r (Ln w))) _ _)
    rw [c, ← v.1]
  have sY : Sep ((LengthPath × MarkedD) × Fld dWin) := (sep_path.prod (Sep.of _)).prod (Sep.of _)
  have mΨ := aem_map_of (μ := Q) sY mX (f := Ψ) ((m1.mono_ac hQ).congr e1)
  have good : ∀ᵐ q ∂Q.map (fun w => ((fr a r (Ln w), cS a r w), cK a r w)), DOK q.1.2 ∧ HasSplit q.1.2 (V a r q.1.1) ∧
      V a r q.1.1 ∈ positiveQuadrant ∧ RawOK (cF (q.1.2, q.2)) q.1.2 (gE (q.1.2, q.2)) := by
    refine ae_map_of sY mX ?_
    filter_upwards [hQ.ae_le C, hV] with w ⟨c1, c2, c3, _⟩ v
    rw [v.1] at c2 v
    exact ⟨c1, c2, v.2, c3⟩
  rw [lintegral_congr_ae e1, ← lintegral_map' mΨ mX]
  rw [FL] at mΨ good ⊢
  rw [lintegral_prod _ mΨ, lintegral_map' mΨ.lintegral_prod_right' mY]
  -- the inner integral sees only the canonical field
  have e2 : (fun w => ∫⁻ k, Ψ ((fr a r (Ln w), cS a r w), k) ∂levelLaw 0) =ᵐ[Q] fun w => h (fr a r (Ln w), pc (cS a r w)) := by
    filter_upwards [ae_of_ae_map mY (Measure.ae_ae_of_ae_prod good), ae_of_ae_map mY (Measure.ae_ae_of_ae_prod mΨ.ae_eq_mk)] with w g1 g2
    obtain ⟨k, k1, k2, k3, -⟩ := g1.exists
    rw [hh]
    exact mob M k3 k1 k2 (g1.mono fun _ q => q.2.2.2) (G := Υ (fr a r (Ln w))) ⟨_, mΨ.measurable_mk.comp measurable_prodMk_left, g2⟩
  have mh := aem_map_of (μ := Q) (sep_path.prod (Sep.of _)) mZ (f := h) ((mΨ.lintegral_prod_right'.comp_aemeasurable mY).congr e2)
  rw [lintegral_congr_ae e2, ← lintegral_map' mh mZ]
  rw [law] at mh ⊢
  -- the law of the remaining disk
  have mg : Measurable fun q : LengthPath × MarkedD => (q.1, pc q.2) := measurable_fst.prodMk (measurable_pc.comp measurable_snd)
  have m3 := mh.measurable_mk.comp mg
  rw [lintegral_congr_ae mh.ae_eq_mk, lintegral_map mh.measurable_mk mg]
  refine (Measure.lintegral_compProd m3).trans ?_
  rw [lintegral_map' (Measurable.lintegral_kernel_prod_right' (κ := kV a r) m3).aemeasurable mf]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_of_ae_map mf (Measure.ae_ae_of_ae_compProd (ae_of_ae_map mg.aemeasurable mh.ae_eq_mk)), hV, hQ.ae_le hT, hQ.ae_le m2] with w g1 v T' m
  rw [back H M T' (G := Υ (fr a r (Ln w))) m, v.1]
  refine lintegral_congr_ae (g1.mono fun d hd => ?_)
  exact hd.symm.trans (hh _ d)

end CriticalFK.P766.J.P856
