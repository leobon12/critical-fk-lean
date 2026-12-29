import CriticalFK.P100CutLaw

/-! The forgotten Poisson cuts and the tagged stable jumps are Poisson with the same intensity. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P100
open CriticalFK.S05 CriticalFK.P102

/-! ## The marked intensity without its marks -/

instance (γ : ℝ) (b : Bool) : SFinite (sizeIntensity γ b) := by
  unfold sizeIntensity; infer_instance

theorem ae_size_pos (γ : ℝ) (b : Bool) : ∀ᵐ l ∂sizeIntensity γ b, 0 < l :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

/-- The disk kernel, zero at lengths which are not positive. -/
def posKernel {γ : ℝ} (hK : Measurable (K γ)) : Kernel ℝ S05.D :=
  ⟨fun l => if 0 < l then K γ l else 0, Measurable.ite measurableSet_Ioi hK measurable_const⟩

theorem posKernel_finite {γ : ℝ} (hK : Measurable (K γ))
    (h1 : ∀ l > 0, IsProbabilityMeasure (K γ l)) : IsFiniteKernel (posKernel hK) := by
  refine ⟨1, ENNReal.one_lt_top, fun l => ?_⟩
  change (if 0 < l then K γ l else 0) univ ≤ 1
  split_ifs with h
  · haveI := h1 l h
    exact prob_le_one
  · simp

theorem marked_bind {γ : ℝ} (hK : Measurable (K γ))
    (h1 : ∀ l > 0, IsProbabilityMeasure (K γ l)) (b : Bool) :
    (sizeIntensity γ b).bind (fun l => (K γ l).map (fun d => (l, d))) =
      (sizeIntensity γ b).bind (Kernel.id ×ₖ posKernel hK) := by
  haveI := posKernel_finite hK h1
  refine Measure.bind_congr_right ?_
  filter_upwards [ae_size_pos γ b] with l hl
  have e : posKernel hK l = K γ l := ite_eq_left hl
  rw [Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod, e]

theorem lintegral_marked {γ : ℝ} (hK : Measurable (K γ))
    (h1 : ∀ l > 0, IsProbabilityMeasure (K γ l)) (b : Bool) {G : ℝ × ℝ → ℝ≥0∞}
    (hG : Measurable G) :
    ∫⁻ a, G (a.1, a.2.1) ∂markedIntensity γ (K γ) b =
      ∫⁻ s in Ioi (0 : ℝ), ∫⁻ l, G (s, l) ∂sizeIntensity γ b := by
  haveI := posKernel_finite hK h1
  unfold markedIntensity
  rw [marked_bind hK h1 b]
  have m0 : Measurable fun a : ℝ × ℝ × S05.D => G (a.1, a.2.1) :=
    hG.comp (measurable_fst.prodMk measurable_snd.fst)
  refine (lintegral_prod _ m0.aemeasurable).trans (lintegral_congr fun s => ?_)
  have m : Measurable fun q : ℝ × S05.D => G (s, q.1) :=
    hG.comp (measurable_const.prodMk measurable_fst)
  rw [Measure.lintegral_bind (Kernel.measurable _).aemeasurable m.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_size_pos γ b] with l hl
  haveI := h1 l hl
  have e : posKernel hK l = K γ l := ite_eq_left hl
  rw [Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod, e]
  refine (lintegral_map m (measurable_const.prodMk measurable_id)).trans ?_
  simp

/-! ## The signed measure through sign and size -/

theorem lintegral_signed (γ : ℝ) {G : Bool × ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ u, G (decide (0 < u), |u|) ∂signedLevyMeasure γ =
      ∑ b : Bool, ∫⁻ l, G (b, l) ∂sizeIntensity γ b := by
  have mH : Measurable fun u : ℝ => G (decide (0 < u), |u|) :=
    hG.comp (measurable_sign.prodMk measurable_id.abs)
  have size : ∀ b, ∫⁻ l, G (b, l) ∂sizeIntensity γ b =
      ∫⁻ l in Ioi (0 : ℝ), signedDensity γ (sg b * l) * G (b, l) := by
    intro b
    have mp : Measurable fun l : ℝ => ENNReal.ofReal (jumpCoefficient γ b * l ^ (-1 - index γ)) :=
      ((measurable_id.pow_const _).const_mul _).ennreal_ofReal
    unfold sizeIntensity
    have m0 : Measurable fun l : ℝ => G (b, l) := hG.comp (measurable_const.prodMk measurable_id)
    refine (lintegral_withDensity_eq_lintegral_mul _ mp m0).trans ?_
    refine setLIntegral_congr_fun measurableSet_Ioi fun l hl => ?_
    simp only [Pi.mul_apply, signedDensity_sg γ b (mem_Ioi.1 hl)]
  set g : ℝ → ℝ≥0∞ := fun u => signedDensity γ u * G (decide (0 < u), |u|)
  have hpos : ∫⁻ u in Ioi (0 : ℝ), g u = ∫⁻ l, G (true, l) ∂sizeIntensity γ true := by
    rw [size true]
    refine setLIntegral_congr_fun measurableSet_Ioi fun l hl => ?_
    have hl' : 0 < l := hl
    simp [g, sg, hl', abs_of_pos hl']
  have hneg : ∫⁻ u in (Ioi (0 : ℝ))ᶜ, g u = ∫⁻ l, G (false, l) ∂sizeIntensity γ false := by
    rw [size false, compl_Ioi, ← Measure.restrict_congr_set (Iio_ae_eq_Iic (a := (0 : ℝ)) (μ := volume)),
      ← lintegral_indicator measurableSet_Iio, ← lintegral_indicator measurableSet_Ioi,
      lintegral_sg false]
    refine lintegral_congr fun l => ?_
    by_cases hl : 0 < l
    · have h1 : sg false * l ∈ Iio (0 : ℝ) := by simp [sg, hl]
      have h2 : ¬ (0 < sg false * l) := by simp [sg, hl.le]
      rw [indicator_of_mem h1, indicator_of_mem (show l ∈ Ioi (0 : ℝ) from hl)]
      have h3 : |sg false * l| = l := by simp [sg, abs_of_pos hl]
      simp only [g, h2, decide_false, h3]
    · have h1 : sg false * l ∉ Iio (0 : ℝ) := by simpa [sg] using hl
      rw [indicator_of_notMem h1, indicator_of_notMem (show l ∉ Ioi (0 : ℝ) from hl)]
  unfold signedLevyMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_signedDensity γ) mH]
  change ∫⁻ u, g u = _
  rw [← lintegral_add_compl g measurableSet_Ioi, hpos, hneg, Fintype.sum_bool]

/-! ## Equality of the intensities -/

theorem forget_intensity {γ : ℝ} (hK : Measurable (K γ))
    (h1 : ∀ l > 0, IsProbabilityMeasure (K γ l)) :
    (allCutIntensity γ).map forget = (intensity γ).map (tag false) + (intensity γ).map (tag true) := by
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have mm : ∀ i p : Bool, Measurable fun a : ℝ × ℝ × S05.D => ((a.1, i, p, a.2.1, a.2.2) : CutAtom) :=
    fun i p => measurable_fst.prodMk (measurable_const.prodMk (measurable_const.prodMk
      (measurable_snd.fst.prodMk measurable_snd.snd)))
  have L : ∀ i, ∫⁻ q, F q ∂(intensity γ).map (tag i) =
      ∑ p : Bool, ∫⁻ s in Ioi (0 : ℝ), ∫⁻ l, F (i, s, p, l) ∂sizeIntensity γ p := by
    intro i
    rw [lintegral_map hF (measurable_tag i), intensity]
    have m0 : Measurable fun a : ℝ × ℝ => F (tag i a) := hF.comp (measurable_tag i)
    refine (lintegral_prod _ m0.aemeasurable).trans ?_
    have : ∀ s, ∫⁻ u, F (tag i (s, u)) ∂signedLevyMeasure γ =
        ∑ p : Bool, ∫⁻ l, F (i, s, p, l) ∂sizeIntensity γ p := fun s =>
      lintegral_signed γ (G := fun q => F (i, s, q.1, q.2)) (hF.comp
        (measurable_const.prodMk (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))))
    simp_rw [this]
    refine lintegral_finset_sum _ fun p _ => ?_
    exact Measurable.lintegral_prod_right' (f := fun q : ℝ × ℝ => F (i, q.1, p, q.2)) (hF.comp
      (measurable_const.prodMk (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))))
  rw [lintegral_map hF measurable_forget, lintegral_add_measure, L, L]
  unfold allCutIntensity
  have mF : Measurable fun a : CutAtom => F (forget a) := hF.comp measurable_forget
  have R : ∀ i p : Bool, ∫⁻ a, F (forget a) ∂(markedIntensity γ (K γ) p).map
      (fun a => ((a.1, i, p, a.2.1, a.2.2) : CutAtom)) =
      ∫⁻ s in Ioi (0 : ℝ), ∫⁻ l, F (i, s, p, l) ∂sizeIntensity γ p := by
    intro i p
    refine (lintegral_map mF (mm i p)).trans ?_
    exact lintegral_marked hK h1 p (G := fun q => F (i, q.1, p, q.2)) (hF.comp
      (measurable_const.prodMk (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))))
  simp only [lintegral_finsetSum_measure, R]
  rw [Fintype.sum_bool, add_comm]

/-! ## Sigma-finiteness -/

theorem sigmaFinite_sizes {M : Measure Q}
    (h : ∀ n : ℕ, M {a | a.2.1 ≤ n ∧ eps n < a.2.2.2} ≠ ⊤) (h0 : M {a | a.2.2.2 ≤ 0} = 0) :
    SigmaFinite M := by
  refine ⟨⟨⟨fun n => {a | a.2.1 ≤ n ∧ eps n < a.2.2.2} ∪ {a | a.2.2.2 ≤ 0}, fun _ => trivial,
    fun n => (measure_union_le _ _).trans_lt (by rw [h0, add_zero]; exact (h n).lt_top), ?_⟩⟩⟩
  refine eq_univ_of_forall fun a => ?_
  rcases le_or_gt a.2.2.2 0 with ha | ha
  · exact mem_iUnion.2 ⟨0, Or.inr ha⟩
  · obtain ⟨m, hm⟩ := exists_nat_ge a.2.1
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one ha (by norm_num : (1 / 2 : ℝ) < 1)
    refine mem_iUnion.2 ⟨max m k, Or.inl ⟨hm.trans (by exact_mod_cast le_max_left m k), ?_⟩⟩
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right m k)).trans_lt hk

theorem tag_sigmaFinite {γ : ℝ} (h : Subcritical γ) (i : Bool) :
    SigmaFinite ((intensity γ).map (tag i)) := by
  refine sigmaFinite_sizes (fun n => ?_) ?_
  · have m0 : MeasurableSet {a : Q | a.2.1 ≤ n ∧ eps n < a.2.2.2} :=
      (measurableSet_le measurable_snd.fst measurable_const).inter
        (measurableSet_lt measurable_const measurable_snd.snd.snd)
    rw [Measure.map_apply (measurable_tag i) m0]
    exact intensity_large h n (eps_pos n)
  · rw [Measure.map_apply (measurable_tag i) (measurableSet_le measurable_snd.snd.snd measurable_const)]
    have e : tag i ⁻¹' {a : Q | a.2.2.2 ≤ 0} = univ ×ˢ {(0 : ℝ)} := by
      ext a; simp [tag]
    rw [e, intensity, Measure.prod_prod]
    have : signedLevyMeasure γ {(0 : ℝ)} = 0 :=
      (withDensity_absolutelyContinuous _ _) (by simp)
    rw [this, mul_zero]

/-! ## The law -/

theorem joint_poisson {γ : ℝ} (h : Subcritical γ) (t : ℝ≥0) :
    Lev.IsPoisson (joint t) (((intensity γ).map (tag false) + (intensity γ).map (tag true)).restrict
      (early t)) ((stableJumpsLaw γ).prod (stableJumpsLaw γ)) := by
  haveI : IsProbabilityMeasure (stableJumpsLaw γ) := by unfold stableJumpsLaw; infer_instance
  haveI := tag_sigmaFinite h false
  haveI := tag_sigmaFinite h true
  have m : ∀ i, Measurable (tagged i) := fun i =>
    (Measure.measurable_map _ (measurable_tag i)).comp S04J0.measurable_pointMeasure
  have p := fun i => POIA.isPoisson_map (isPoisson γ) (measurable_tag i)
  have p1 : Lev.IsPoisson (fun j : RawJumps × RawJumps => tagged false j.1)
      ((intensity γ).map (tag false)) ((stableJumpsLaw γ).prod (stableJumpsLaw γ)) :=
    POIA.isPoisson_of_identDistrib (p false) ⟨(m false).aemeasurable,
      ((m false).comp measurable_fst).aemeasurable, by
        have q := Measure.map_map (μ := (stableJumpsLaw γ).prod (stableJumpsLaw γ)) (m false) measurable_fst
        rw [Measure.map_fst_prod, measure_univ, one_smul] at q
        exact q⟩
  have p2 : Lev.IsPoisson (fun j : RawJumps × RawJumps => tagged true j.2)
      ((intensity γ).map (tag true)) ((stableJumpsLaw γ).prod (stableJumpsLaw γ)) :=
    POIA.isPoisson_of_identDistrib (p true) ⟨(m true).aemeasurable,
      ((m true).comp measurable_snd).aemeasurable, by
        have q := Measure.map_map (μ := (stableJumpsLaw γ).prod (stableJumpsLaw γ)) (m true) measurable_snd
        rw [Measure.map_snd_prod, measure_univ, one_smul] at q
        exact q⟩
  exact POIA.isPoisson_restrict (POIA.isPoisson_add p1 p2 ((m false).comp measurable_fst).aemeasurable
    ((m true).comp measurable_snd).aemeasurable (indepFun_prod (m false) (m true)))
    (measurableSet_early t)

theorem measurable_joint (t : ℝ≥0) : Measurable (joint t) := by
  have m : ∀ i, Measurable (tagged i) := fun i =>
    (Measure.measurable_map _ (measurable_tag i)).comp S04J0.measurable_pointMeasure
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp only [joint, Measure.restrict_apply hs, Measure.add_apply]
  exact ((Measure.measurable_coe (hs.inter (measurableSet_early t))).comp ((m false).comp measurable_fst)).add
    ((Measure.measurable_coe (hs.inter (measurableSet_early t))).comp ((m true).comp measurable_snd))

theorem prob_stableJumps (γ : ℝ) : IsProbabilityMeasure (stableJumpsLaw γ) := by
  unfold stableJumpsLaw; infer_instance

/-- **The forgotten Poisson cuts have the law of the tagged stable jumps.** -/
theorem forget_law {γ : ℝ} (h : Subcritical γ) (hK : Measurable (K γ))
    (h1 : ∀ l > 0, IsProbabilityMeasure (K γ l)) (t : ℝ≥0) :
    IsProbabilityMeasure (poissonCuts γ t) ∧
    (poissonCuts γ t).map (fun C => C.map forget) =
      ((stableJumpsLaw γ).prod (stableJumpsLaw γ)).map (joint t) := by
  haveI := prob_stableJumps γ
  haveI := tag_sigmaFinite h false
  haveI := tag_sigmaFinite h true
  set I : Measure CutAtom := (allCutIntensity γ).restrict {a | a.1 ≤ t} with hI
  set M : Measure Q := ((intensity γ).map (tag false) + (intensity γ).map (tag true)).restrict (early t)
  have hM : I.map forget = M := by
    simp only [M, ← forget_intensity hK h1]
    rw [Measure.restrict_map measurable_forget (measurableSet_early t)]
    rfl
  haveI sI : SigmaFinite I := by
    haveI : SigmaFinite (I.map forget) := by rw [hM]; infer_instance
    exact SigmaFinite.of_map I measurable_forget.aemeasurable this
  have e : poissonCuts γ t = (poissonSeq I).map pointMeasure := by
    unfold poissonCuts
    exact dite_eq_left (inferInstance : SFinite I)
  have p := POIA.isPoisson_map (S04J0.isPoisson_poissonSeq I) measurable_forget
  rw [hM] at p
  have mP : Measurable fun r : ℕ → Option CutAtom => (pointMeasure r).map forget :=
    (Measure.measurable_map _ measurable_forget).comp S04J0.measurable_pointMeasure
  have idd := POIA.identDistrib p (joint_poisson h t) mP.aemeasurable (measurable_joint t).aemeasurable
  have pr : IsProbabilityMeasure ((poissonSeq I).map pointMeasure) := inferInstance
  refine ⟨by rw [e]; exact pr, ?_⟩
  rw [e, Measure.map_map (Measure.measurable_map _ measurable_forget) S04J0.measurable_pointMeasure]
  exact idd.map_eq

theorem ae_regular_pair {γ : ℝ} (h : Subcritical γ) :
    ∀ᵐ j ∂(stableJumpsLaw γ).prod (stableJumpsLaw γ), Regular γ j.1 ∧ Regular γ j.2 := by
  haveI := prob_stableJumps γ
  exact (Measure.quasiMeasurePreserving_fst.ae (ae_regular h)).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_regular h))

theorem measurable_stopped (t : ℝ≥0) : Measurable fun w : LengthPath => stoppedPath w t :=
  measurable_pi_iff.2 fun s => (measurable_pi_apply (min s t)).comp measurable_subtype_coe

/-- **The changes read from the Poisson cuts have the law of the stopped stable pair.** -/
theorem cuts_law {γ : ℝ} (h : Subcritical γ) (hK : Measurable (K γ))
    (h1 : ∀ l > 0, IsProbabilityMeasure (K γ l)) (t : ℝ≥0) :
    (poissonCuts γ t).map (fun C => changes γ t (C.map forget)) =
      (stableLaw γ).map (fun w => stoppedPath w t) := by
  have hC := P102.StableConstruction_of γ h
  change (poissonCuts γ t).map (changes γ t ∘ fun C => C.map forget) = _
  rw [← Measure.map_map (measurable_changes γ t) (Measure.measurable_map _ measurable_forget),
    (forget_law h hK h1 t).2, Measure.map_map (measurable_changes γ t) (measurable_joint t), stableLaw,
    AEMeasurable.map_map_of_aemeasurable (measurable_stopped t).aemeasurable hC.1]
  refine Measure.map_congr ?_
  filter_upwards [ae_regular_pair h] with j hj
  funext s
  have c := change_joint γ hj.1.good hj.2.good (min_le_right s t)
  simp only [Function.comp, changes, c.1, c.2, stoppedPath, stablePair_val hj.1 hj.2]

/-- The change of an output, read from the forgotten cuts. -/
theorem increments_forget (γ : ℝ) (o : StripOutput) (t s : ℝ≥0) :
    outputIncrements γ o (min s t) = changes γ t (o.1.map forget) s := by
  unfold outputIncrements changes
  rw [cutsChange_forget, cutsChange_forget]

end CriticalFK.P100
#print axioms CriticalFK.P100.cuts_law
