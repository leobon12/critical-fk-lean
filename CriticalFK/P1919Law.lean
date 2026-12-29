import CriticalFK.P1919Frame

/-! P1919: the exact law of the drawn sphere, from the exact law of the cut records. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1919
open S08 S48 I01 P495 P1637 P1699 P534 H23 P1758

/-- The length of the loop is read from the two rooted disks. -/
theorem scale_view {J : Measure CutRecord} [SFinite J] (j₂ : J.map recordPair = pairsLaw) (hv : ∀ᵐ r ∂J, 0 < r.2.1.1.1) :
    ∀ᵐ x ∂J.prod P494.unif, P494.scaleOf (diskPair x) = x.1.2.1.1.1 := by
  have mS : MeasurableSet {q : P494.Seen | P494.scaleOf q.2 = q.1.1} :=
    measurableSet_eq_fun (P494.measurable_scaleOf.comp measurable_snd) measurable_fst.fst
  let G : P494.Seen → ℝ≥0∞ := {q : P494.Seen | P494.scaleOf q.2 = q.1.1}ᶜ.indicator 1
  have hG : Measurable G := measurable_one.indicator mS.compl
  have mv : Measurable fun x : CutRecord × ℝ => P494.view (recordPair x.1, x.2) :=
    P494.measurable_view.comp ((measurable_recordPair.comp measurable_fst).prodMk measurable_snd)
  have hw : ∀ n, ∀ᵐ x ∂J.prod P494.unif, x.1.2.1.1.1 ∈ win n → P494.scaleOf (diskPair x) = x.1.2.1.1.1 := fun n => by
    have e := P1816.window_int j₂ hG n
    have e0 : ∀ y : LoopDisk × LoopDisk, G (P494.place y) = 0 := fun y =>
      indicator_of_notMem (show P494.place y ∉ {q : P494.Seen | P494.scaleOf q.2 = q.1.1}ᶜ from not_not.2 rfl) _
    simp only [e0, mul_zero, lintegral_zero] at e
    have mW : MeasurableSet {x : CutRecord × ℝ | x.1.2.1.1.1 ∈ win n} :=
      (by fun_prop : Measurable fun x : CutRecord × ℝ => x.1.2.1.1.1) measurableSet_Icc
    have e2 := (lintegral_eq_zero_iff (hG.comp mv)).1 e
    rw [EventuallyEq, ae_restrict_iff' mW] at e2
    filter_upwards [e2] with x hx hm
    by_contra hc
    have h1 : G (P494.view (recordPair x.1, x.2)) = 0 := hx hm
    rw [show G (P494.view (recordPair x.1, x.2)) = 1 from indicator_of_mem (by rw [diskPair_view] at hc; exact hc) _] at h1
    exact one_ne_zero h1
  filter_upwards [ae_all_iff.2 hw, Measure.quasiMeasurePreserving_fst.ae hv] with x h1 h2
  obtain ⟨n, hn⟩ := win_cover h2
  exact h1 n hn

/-- The records in a new frame keep the length of the loop. -/
theorem moved_length (h9 : S08.P5_9) (hL : S48.LengthAgreement) (hC : S02.CLE4SphereLaw) {J : Measure CutRecord} [SigmaFinite J]
    (j₂ : J.map recordPair = pairsLaw) (hgood : ∀ᵐ r ∂J, PalmGood r.1 ∧ RecordGood r)
    (hJ : (J ⊗ₘ freeMarks).map (fun x => P623.movedPalm x.1.1 x.2) = criticalDecoratedPalm) {ℓ : ST2.State × ST3.Loop → ℝ} (hℓ : IsLength ℓ) :
    ∀ᵐ x ∂J ⊗ₘ freeMarks, ℓ ((P623.movedPalm x.1.1 x.2).1, (P623.movedPalm x.1.1 x.2).2.2.1) = x.1.2.1.1.1 := by
  let Q : Measure (CutRecord × Marks) := J ⊗ₘ freeMarks
  have hQ : Q.map Prod.fst = J := Measure.fst_compProd J freeMarks
  have lift {p : CutRecord → Prop} (h : ∀ᵐ r ∂J, p r) : ∀ᵐ x ∂Q, p x.1 := by
    rw [← hQ] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  have hmarks : ∀ᵐ x ∂Q, ST2.DistinctMarks x.2 ∧ x.2 2 ∉ x.1.1.2.2.1.trace := by
    have hm : MeasurableSet {x : CutRecord × Marks | ST2.DistinctMarks x.2 ∧ x.2 2 ∉ x.1.1.2.2.1.trace} := by
      have ht : Measurable (fun x : CutRecord × Marks => (x.1.1.2.2.1, x.2 2)) :=
        measurable_fst.fst.snd.snd.fst.prodMk ((measurable_pi_apply 2).comp measurable_snd)
      exact (measurable_snd P49.measurableSet_distinct).inter (ht P170.measurableSet_trace).compl
    exact (Measure.ae_compProd_iff hm).2 (hgood.mono fun r hr => hr.1.distinct.and (third_off hr.1))
  have hvalid : ∀ᵐ x ∂Q, (P782.moveRecord x).Valid 2 := by
    filter_upwards [lift hgood, hmarks] with x h1 h3
    exact P782.moved_valid h1.2.valid h1.1.simple h3.1 h3.2
  have mM := P782.measurable_moveRecord
  have := P189.record_standard
  have : PolishSpace ST3.LoopCollection := ST3.collection_polish
  have : PolishSpace ST3.Loop := ST3.loop_polish
  have hmv : ∀ᵐ r ∂Q.map P782.moveRecord, r.Valid 2 := by
    rcases (isEmpty_or_nonempty (CutRecord × Marks)).symm with h0 | h0
    · exact MoT.S15O3.ae_map_law mM.aemeasurable hvalid
    · have h1 : Q = 0 := Measure.eq_zero_of_isEmpty _
      simp [h1]
  have k1 : (Q.map P782.moveRecord).map Prod.fst = criticalDecoratedPalm := by
    rw [Measure.map_map measurable_fst mM]; exact hJ
  have k2 : (Q.map P782.moveRecord).map recordPair = pairsLaw := by
    rw [Measure.map_map measurable_recordPair mM, ← j₂]
    conv_rhs => rw [← hQ, Measure.map_map measurable_recordPair measurable_fst]
    rfl
  have hr := ae_of_ae_map mM.aemeasurable (good_of_law h9 hL hC k1 k2 hmv)
  have a1 := P1816.length_palm hℓ
  rw [← hJ] at a1
  have mv : Measurable fun x : CutRecord × Marks => P623.movedPalm x.1.1 x.2 :=
    P782.measurable_movedPalm.comp (measurable_fst.fst.prodMk measurable_snd)
  filter_upwards [ae_of_ae_map mv.aemeasurable a1, hr] with x b1 b2 using b1.trans b2.length

variable {ℓ : ST2.State × ST3.Loop → ℝ} {g : S09.SphereMarked → ℝ≥0∞}

/-- The palm point with the flag of the drawn sphere. -/
def blueOf (d : DecoratedPalmPoint) : DecoratedPalmPoint := (d.1, d.2.1, d.2.2.1, false)

/-- The weight of a palm point. -/
def palmWeight (ℓ : ST2.State × ST3.Loop → ℝ) (d : DecoratedPalmPoint) : ℝ≥0∞ :=
  ENNReal.ofReal (P1816.shape.weight (ℓ (d.1, d.2.2.1))) / redProb (blueOf d)

theorem palmWeight_measurable (hℓ : Measurable ℓ) : Measurable (palmWeight ℓ) := by
  have m1 : Measurable fun d : DecoratedPalmPoint => ℓ (d.1, d.2.2.1) := hℓ.comp (by fun_prop)
  have m2 : Measurable blueOf := by unfold blueOf; fun_prop
  exact (((weight_measurable P1816.shape).comp m1).ennreal_ofReal).div (redProb_measurable.comp m2)

theorem exactWeight_eq (z : S09.SphereMarked) : exactWeight ℓ z = palmWeight ℓ (palmOf z) := by
  unfold exactWeight palmWeight
  rw [redProb_eq]; rfl

theorem exactWeight_measurable (hℓ : Measurable ℓ) : Measurable (exactWeight ℓ) := by
  rw [show exactWeight ℓ = fun z => palmWeight ℓ (palmOf z) from funext exactWeight_eq]
  exact (palmWeight_measurable hℓ).comp palmOf_measurable

/-- The exact measure, before it is normalized. -/
def exactMeasure (ℓ : ST2.State × ST3.Loop → ℝ) : Measure S09.SphereMarked :=
  (S09.sphereMarkedLaw.restrict {z | z.2.2 = false}).withDensity (exactWeight ℓ)

/-- The integrand on the Palm measure. -/
def blueInt (ℓ : ST2.State × ST3.Loop → ℝ) (g : S09.SphereMarked → ℝ≥0∞) (d : DecoratedPalmPoint) : ℝ≥0∞ :=
  if d.2.2.2 = false then palmWeight ℓ d * marked g d else 0

theorem blue_measurable : MeasurableSet {d : DecoratedPalmPoint | d.2.2.2 = false} :=
  (by fun_prop : Measurable fun d : DecoratedPalmPoint => d.2.2.2) (measurableSet_singleton false)

theorem blueInt_measurable (hℓ : Measurable ℓ) (hg : Measurable g) : Measurable (blueInt ℓ g) :=
  Measurable.ite blue_measurable ((palmWeight_measurable hℓ).mul (marked_measurable hg)) measurable_const

/-- The exact measure on the Palm measure of sphere, loops and marked loop. -/
theorem exact_int (hℓ : Measurable ℓ) (hg : Measurable g) : ∫⁻ z, g z ∂exactMeasure ℓ = ∫⁻ d, blueInt ℓ g d ∂criticalDecoratedPalm := by
  have mF : MeasurableSet {z : S09.SphereMarked | z.2.2 = false} :=
    (by fun_prop : Measurable fun z : S09.SphereMarked => z.2.2) (measurableSet_singleton false)
  have mE := exactWeight_measurable hℓ
  have mI : Measurable ({z : S09.SphereMarked | z.2.2 = false}.indicator (exactWeight ℓ * g)) := (mE.mul hg).indicator mF
  unfold exactMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _ mE hg, ← lintegral_indicator mF, ← P743.palm_bind false,
    Measure.lintegral_bind (P743.markKernel_measurable false).aemeasurable mI.aemeasurable]
  refine lintegral_congr fun d => ?_
  have mk : Measurable fun p : Marks => (((d.1, d.2.1), p), d.2.2.1, P743.turn false d.2.2.2) := by fun_prop
  refine (lintegral_map mI mk).trans ?_
  change ∫⁻ p, _ ∂P782.palmMarks d = _
  have hb : P743.turn false d.2.2.2 = d.2.2.2 := by simp [P743.turn]
  rw [hb]
  obtain ⟨s, Γ, L, b⟩ := d
  cases b
  · have e : ∀ p : Marks, {z : S09.SphereMarked | z.2.2 = false}.indicator (exactWeight ℓ * g) (((s, Γ), p), L, false) =
        palmWeight ℓ (s, Γ, L, false) * g (markedOf (s, Γ, L, false) p) := fun p => by
      rw [indicator_of_mem (show (((s, Γ), p), L, false) ∈ {z : S09.SphereMarked | z.2.2 = false} from rfl), Pi.mul_apply, exactWeight_eq]
      rfl
    have mg : Measurable fun p : Marks => g (markedOf (s, Γ, L, false) p) := hg.comp (markedOf_measurable.comp measurable_prodMk_left)
    simp only [e]
    rw [lintegral_const_mul _ mg]; rfl
  · have e : ∀ p : Marks, {z : S09.SphereMarked | z.2.2 = false}.indicator (exactWeight ℓ * g) (((s, Γ), p), L, true) = 0 := fun p =>
      indicator_of_notMem (by simp) _
    simp only [e, lintegral_zero]; rfl

/-- One record: the frame puts 1/(area of the red side). -/
theorem record_refr {r : CutRecord} (hr : PalmGood r.1) (hg : Measurable g)
    (hl : ∀ᵐ p ∂P782.palmMarks r.1, ℓ ((P623.movedPalm r.1 p).1, (P623.movedPalm r.1 p).2.2.1) = r.2.1.1.1) :
    ENNReal.ofReal (P1816.shape.weight r.2.1.1.1) * refr g r.1 = ∫⁻ p, blueInt ℓ g (P623.movedPalm r.1 p) ∂P782.palmMarks r.1 := by
  have ha : redProb r.1 ≠ 0 := by rw [redProb_eq]; exact (hr.sides _).ne'
  have mm : Measurable fun n : Marks => marked g (P623.movedPalm r.1 n) :=
    (marked_measurable hg).comp (P782.measurable_movedPalm.comp measurable_prodMk_left)
  unfold refr
  rw [red_lintegral ha mm, ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 ha), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae ?_
  filter_upwards [hl, hr.distinct, third_off hr] with p h1 hp ho
  have hf := moved_flag hr hp ho
  by_cases h : p 2 ∈ redSide r.1
  · have h2 := hf.2 h
    have h3 : blueOf (P623.movedPalm r.1 p) = P623.movedPalm r.1 p := Prod.ext rfl (Prod.ext rfl (Prod.ext rfl h2.symm))
    unfold blueInt
    rw [indicator_of_mem (show p ∈ Prod.mk r.1 ⁻¹' redSet from h), ite_eq_left h2, palmWeight, h1, h3, redProb_moved hr hp h, div_eq_mul_inv,
      mul_assoc]
  · unfold blueInt
    rw [indicator_of_notMem (show p ∉ Prod.mk r.1 ⁻¹' redSet from h), ite_eq_right (fun k => h (hf.1 k)), mul_zero, mul_zero]

/-- The two densities together: s^5 exp(-s-1/s). -/
theorem dens_weight {x : CutRecord × ℝ} (h : P494.scaleOf (diskPair x) = x.1.2.1.1.1) :
    P1816.dens x * unitWeight (diskPair x) = ENNReal.ofReal P1816.factor * ENNReal.ofReal (P1816.shape.weight x.1.2.1.1.1) := by
  have hf := P1816.factor_pos.le
  unfold P1816.dens unitWeight
  rw [h, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hf]
  congr 1
  have e3 : P1816.shape.weight x.1.2.1.1.1 = x.1.2.1.1.1 ^ (5 : ℕ) * Real.exp (-x.1.2.1.1.1 - 1 / x.1.2.1.1.1) := by
    rw [← Real.rpow_natCast]; simp [P1758.Shape.weight, P1816.shape]
  rw [e3]; ring

theorem unitWeight_measurable : Measurable unitWeight := by
  have := P494.measurable_scaleOf
  unfold unitWeight; fun_prop

/-- **The disks of area one, the record, the frame, the marks: the exact measure up to a constant.** -/
theorem roots_int (h9 : S08.P5_9) (hL : S48.LengthAgreement) (hC : S02.CLE4SphereLaw) {κ : Kernel (LoopDisk × LoopDisk) (CutRecord × ℝ)}
    (hκ : IsRecordKernel κ) (hℓ : IsLength ℓ) : ∃ c : ℝ≥0∞, ∀ g : S09.SphereMarked → ℝ≥0∞, Measurable g →
      ∫⁻ y, ∫⁻ x, refr g x.1.1 ∂κ y ∂unitRoots = c * ∫⁻ z, g z ∂exactMeasure ℓ := by
  obtain ⟨iκ, J, sJ, j₁, j₂, hgood, hJ, hk⟩ := hκ
  have hv : ∀ᵐ r ∂J, 0 < r.2.1.1.1 := hgood.mono fun r hr => hr.2.valid.1.1
  have pu : IsProbabilityMeasure P494.unif := inferInstance
  have hlen := Measure.ae_ae_of_ae_compProd (moved_length h9 hL hC j₂ hgood hJ hℓ)
  refine ⟨(twoDisks.withDensity unitWeight univ)⁻¹ * ENNReal.ofReal P1816.factor, fun g hg => ?_⟩
  have mR := refr_measurable hg
  have mR' : Measurable fun x : CutRecord × ℝ => refr g x.1.1 := mR.comp measurable_fst.fst
  have mK : Measurable fun y => ∫⁻ x, refr g x.1.1 ∂κ y := mR'.lintegral_kernel
  have mU := unitWeight_measurable
  have mP : Measurable fun w : (LoopDisk × LoopDisk) × (CutRecord × ℝ) => unitWeight w.1 * refr g w.2.1.1 :=
    (mU.comp measurable_fst).mul (mR'.comp measurable_snd)
  have mD : Measurable fun x : CutRecord × ℝ => (diskPair x, x) := diskPair_measurable.prodMk measurable_id
  have mB := blueInt_measurable hℓ.borel hg
  have mv : Measurable fun x : CutRecord × Marks => P623.movedPalm x.1.1 x.2 :=
    P782.measurable_movedPalm.comp (measurable_fst.fst.prodMk measurable_snd)
  have mW : Measurable fun r : CutRecord => ENNReal.ofReal (P1816.shape.weight r.2.1.1.1) * refr g r.1 :=
    ((weight_measurable P1816.shape).comp (by fun_prop : Measurable fun r : CutRecord => r.2.1.1.1)).ennreal_ofReal.mul (mR.comp measurable_fst)
  unfold unitRoots S09.normalizedFinite
  rw [lintegral_smul_measure, smul_eq_mul, mul_assoc]
  refine congrArg _ ?_
  calc ∫⁻ y, ∫⁻ x, refr g x.1.1 ∂κ y ∂twoDisks.withDensity unitWeight
      = ∫⁻ y, ∫⁻ x, unitWeight y * refr g x.1.1 ∂κ y ∂twoDisks := by
        rw [lintegral_withDensity_eq_lintegral_mul _ mU mK]
        exact lintegral_congr fun y => (lintegral_const_mul _ mR').symm
    _ = ∫⁻ w, unitWeight w.1 * refr g w.2.1.1 ∂(twoDisks ⊗ₘ κ) := (Measure.lintegral_compProd mP).symm
    _ = ∫⁻ x, P1816.dens x * (unitWeight (diskPair x) * refr g x.1.1) ∂J.prod P494.unif := by
        rw [hk, lintegral_map mP mD]
        exact lintegral_withDensity_eq_lintegral_mul _ P1816.dens_measurable' (mP.comp mD)
    _ = ∫⁻ x, ENNReal.ofReal P1816.factor * (ENNReal.ofReal (P1816.shape.weight x.1.2.1.1.1) * refr g x.1.1) ∂J.prod P494.unif :=
        lintegral_congr_ae ((scale_view j₂ hv).mono fun x hx => by
          change P1816.dens x * (unitWeight (diskPair x) * refr g x.1.1) = _
          rw [← mul_assoc, dens_weight hx, mul_assoc])
    _ = ENNReal.ofReal P1816.factor * ∫⁻ r, ENNReal.ofReal (P1816.shape.weight r.2.1.1.1) * refr g r.1 ∂J := by
        have mW' : Measurable fun x : CutRecord × ℝ => ENNReal.ofReal (P1816.shape.weight x.1.2.1.1.1) * refr g x.1.1 := mW.comp measurable_fst
        rw [lintegral_const_mul _ mW', lintegral_prod _ mW'.aemeasurable]
        simp only [lintegral_const, measure_univ, mul_one]
    _ = ENNReal.ofReal P1816.factor * ∫⁻ r, ∫⁻ p, blueInt ℓ g (P623.movedPalm r.1 p) ∂freeMarks r ∂J := by
        refine congrArg _ (lintegral_congr_ae ?_)
        filter_upwards [hgood, hlen] with r h1 h2 using record_refr h1.1 hg h2
    _ = ENNReal.ofReal P1816.factor * ∫⁻ z, g z ∂exactMeasure ℓ := by
        rw [exact_int hℓ.borel hg, ← hJ, lintegral_map mB mv]
        exact congrArg _ (Measure.lintegral_compProd (mB.comp mv)).symm

end CriticalFK.P1919
#print axioms CriticalFK.P1919.roots_int
