import CriticalFK.P761Shift
import CriticalFK.P761Fuse
import CriticalFK.P601
import CriticalFK.P170Cut

/-! P761: all perimeters are copies of the perimeter one; the unnormalised pair law as one image
of a product measure. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P761
open S49 P621
open ST3 (LoopCollection)
attribute [local irreducible] chg

/-! ## Measurability -/

theorem measurable_up : Measurable fun p : ℝ × Core => up p.1 p.2 :=
  (Lib.N25_2.measurable_shiftMap.comp (measurable_snd.fst.prodMk measurable_fst)).prodMk
    measurable_snd.snd

theorem measurable_fac {f : ℝ → ℝ} (hf : Measurable f) {g : ℝ × S04.DiskState → FiniteMeasure ℂ}
    (hg : Measurable g) : Measurable fun p : ℝ × S04.DiskState => P230.fac (f p.1) • g p := by
  refine Measurable.subtype_mk ?_
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have h1 : Measurable fun p : ℝ × S04.DiskState => ((P230.fac (f p.1) : ℝ≥0) : ℝ≥0∞) := by
    unfold P230.fac
    exact (Real.measurable_exp.comp (hf.comp measurable_fst)).real_toNNReal.coe_nnreal_ennreal
  exact h1.mul ((Measure.measurable_coe hA).comp (measurable_subtype_coe.comp hg))

theorem measurable_resc2 : Measurable fun p : ℝ × S04.DiskState => P230.resc p.1 p.2 :=
  (Lib.N25_2.measurable_shiftMap.comp (measurable_snd.fst.prodMk measurable_fst)).prodMk
    ((measurable_fac (measurable_const.mul measurable_id) measurable_snd.snd.fst).prodMk
      (measurable_fac measurable_id measurable_snd.snd.snd))

/-- The perimeter of a core. -/
def per (I : Core) : ℝ := (perim 2 I.1).toReal

theorem measurable_per : Measurable per :=
  ((Measure.measurable_coe MeasurableSet.univ).comp
    (P601.measurable_circleLen.comp measurable_fst)).ennreal_toReal

/-! ## Scaling -/

theorem disk_scale {l : ℝ} (hl : 0 < l) :
    S04.diskLaw 2 l = (S04.diskLaw 2 1).map (P230.resc (Real.log l)) := by
  simpa only [S04.criticalDisk, Real.exp_log hl, mul_one] using
    P230.criticalDisk_resc P430.disk_limit one_pos (Real.log l)

theorem exp_two_log {l : ℝ} (hl : 0 < l) : Real.exp (2 * Real.log l) = l ^ 2 := by
  rw [two_mul, Real.exp_add, Real.exp_log hl, pow_two]

instance disk_prob (l : ℝ) : IsProbabilityMeasure (S04.diskLaw 2 l) :=
  P101.disk_prob (Or.inr rfl) l

theorem measurable_weight : Measurable fun d : S04.DiskState => ENNReal.ofReal (S08.diskArea d) :=
  P170.measurable_diskArea.ennreal_ofReal

instance weighted_sigma (l : ℝ) : SigmaFinite (areaWeightedDisk l) := by
  unfold areaWeightedDisk; infer_instance

theorem weighted_scale {l : ℝ} (hl : 0 < l) : areaWeightedDisk l =
    ENNReal.ofReal (l ^ 2) • (areaWeightedDisk 1).map (P230.resc (Real.log l)) := by
  have hr := P230.measurable_resc (Real.log l)
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  have h1 : Measurable fun d => g (P230.resc (Real.log l) d) := hg.comp hr
  have h2 : Measurable ((fun d => ENNReal.ofReal (S08.diskArea d)) * g) := measurable_weight.mul hg
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_map hg hr, areaWeightedDisk, areaWeightedDisk,
    lintegral_withDensity_eq_lintegral_mul _ measurable_weight hg,
    lintegral_withDensity_eq_lintegral_mul _ measurable_weight h1, disk_scale hl,
    lintegral_map h2 hr, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun d => ?_
  simp only [Pi.mul_apply]
  rw [diskArea_resc, exp_two_log hl, ENNReal.ofReal_mul (sq_nonneg l), mul_assoc]

instance disc_sigma : SigmaFinite (discLaw 2 1) := by
  have h := P601.E1_marks_of 1 one_pos
  refine SigmaFinite.of_map _ h.2.2.1 ?_
  rw [h.2.2.2.1]
  refine SigmaFinite.withDensity_of_ne_top' fun v => ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
  unfold S04.areaDensity
  split_ifs
  · exact ENNReal.ofReal_ne_top
  · exact ENNReal.zero_ne_top

instance core_sigma : SigmaFinite (coreLaw 1) := by unfold coreLaw; infer_instance

theorem measurable_upc (c : ℝ) : Measurable (up c) := measurable_up.comp measurable_prodMk_left

theorem core_scale {l : ℝ} (hl : 0 < l) : coreLaw l =
    ENNReal.ofReal (l ^ 2) • (coreLaw 1).map (up (Real.log l)) := by
  have h := (P601.E1_marks_of 1 one_pos).2.2.2.2.1 l hl
  rw [mul_one] at h
  have hs := P230.measurable_shift_const (U := pWin) (Real.log l)
  have e : up (Real.log l) = Prod.map (fun h : PField => shift h (Real.log l)) id := rfl
  rw [coreLaw, coreLaw, h, Measure.prod_smul_left, e, ← Measure.map_prod_map _ _ hs measurable_id,
    Measure.map_id]

theorem per_up {l : ℝ} (hl : 0 < l) : ∀ᵐ I ∂coreLaw 1, per (up (Real.log l) I) = l := by
  have h1 : ∀ᵐ h ∂discLaw 2 l, (perim 2 h).toReal = l :=
    (P601.E1_marks_of l hl).2.1.mono fun h H => by
      rw [perim, H.1.2.1, ENNReal.toReal_ofReal hl.le]
  have h2 : ∀ᵐ I ∂coreLaw l, per I = l := Measure.quasiMeasurePreserving_fst.ae h1
  have hc : ENNReal.ofReal (l ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (pow_pos hl 2)).ne'
  rw [core_scale hl] at h2
  exact ae_of_ae_map (measurable_upc _).aemeasurable
    ((Measure.absolutelyContinuous_smul hc).ae_le h2)

/-! ## The raw pair law -/

/-- The density of the perimeter after both sides are scaled to perimeter one. -/
def lengthLaw (C : ℝ) : Measure ℝ := (volume.restrict (Ioi (0 : ℝ))).withDensity fun l =>
  ENNReal.ofReal (C * l ^ (-(5 : ℝ))) * (ENNReal.ofReal (l ^ 2) * ENNReal.ofReal (l ^ 2))

instance length_sigma (C : ℝ) : SigmaFinite (lengthLaw C) :=
  SigmaFinite.withDensity_of_ne_top' fun _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)

theorem measurable_five (C : ℝ) : Measurable fun l : ℝ => ENNReal.ofReal (C * l ^ (-(5 : ℝ))) := by
  fun_prop

theorem length_integral (C : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) : ∫⁻ l, g l ∂lengthLaw C =
    ∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal (C * l ^ (-(5 : ℝ))) *
      (ENNReal.ofReal (l ^ 2) * (ENNReal.ofReal (l ^ 2) * g l)) := by
  rw [lengthLaw, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hg]
  refine lintegral_congr fun l => ?_
  simp only [Pi.mul_apply, mul_assoc]

/-- The data without perimeter: two disks of perimeter one, phase, loops. -/
abbrev Data := (S04.DiskState × S04.DiskState) × ℝ × (Bool → LoopCollection)
def dataLaw : Measure Data := ((areaWeightedDisk 1).prod (areaWeightedDisk 1)).prod
  (S08.phaseLaw.prod (Measure.pi (fun _ : Bool => nest)))

instance phase_prob : IsProbabilityMeasure S08.phaseLaw := ⟨by simp [S08.phaseLaw]⟩
instance data_sigma : SigmaFinite dataLaw := by unfold dataLaw; infer_instance

/-- Give both disks the perimeter `l`. -/
def grow (x : ℝ × Data) : RawPair :=
  (x.1, (P230.resc (Real.log x.1) x.2.1.1, P230.resc (Real.log x.1) x.2.1.2), x.2.2)

theorem measurable_grow : Measurable grow := by
  have hl : Measurable fun x : ℝ × Data => Real.log x.1 := Real.measurable_log.comp measurable_fst
  exact measurable_fst.prodMk (((measurable_resc2.comp (hl.prodMk measurable_snd.fst.fst)).prodMk
    (measurable_resc2.comp (hl.prodMk measurable_snd.fst.snd))).prodMk measurable_snd.snd)

theorem measurable_growl (l : ℝ) : Measurable fun y : Data => grow (l, y) :=
  measurable_grow.comp measurable_prodMk_left

theorem fibre_eq {l : ℝ} (hl : 0 < l) :
    (((areaWeightedDisk l).prod (areaWeightedDisk l)).prod
      (S08.phaseLaw.prod (Measure.pi (fun _ : Bool => nest)))).map (Prod.mk l) =
    (ENNReal.ofReal (l ^ 2) * ENNReal.ofReal (l ^ 2)) • dataLaw.map fun y => grow (l, y) := by
  have hr := P230.measurable_resc (Real.log l)
  have e : (fun y : Data => grow (l, y)) = Prod.mk l ∘
      Prod.map (Prod.map (P230.resc (Real.log l)) (P230.resc (Real.log l))) id := rfl
  rw [weighted_scale hl, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    Measure.prod_smul_left, Measure.map_smul _ measurable_prodMk_left.aemeasurable, e,
    ← Measure.map_map measurable_prodMk_left ((hr.prodMap hr).prodMap measurable_id), dataLaw,
    ← Measure.map_prod_map _ _ (hr.prodMap hr) measurable_id, Measure.map_id,
    ← Measure.map_prod_map _ _ hr hr]

theorem measurable_fibre : Measurable fun l : ℝ =>
    (ENNReal.ofReal (l ^ 2) * ENNReal.ofReal (l ^ 2)) • dataLaw.map fun y => grow (l, y) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have h : Measurable fun l : ℝ => dataLaw (Prod.mk l ⁻¹' (grow ⁻¹' A)) :=
    measurable_measure_prodMk_left (measurable_grow hA)
  have h2 : Measurable fun l : ℝ => (ENNReal.ofReal (l ^ 2) * ENNReal.ofReal (l ^ 2)) *
      dataLaw (Prod.mk l ⁻¹' (grow ⁻¹' A)) := by fun_prop
  refine Eq.mp (congrArg Measurable (funext fun l => Eq.symm ?_)) h2
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply (measurable_growl l) hA]
  rfl

/-- **The raw pair law is one image of a product.** -/
theorem raw_eq (C : ℝ) : rawPairLaw C = ((lengthLaw C).prod dataLaw).map grow := by
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  have hpos : ∀ᵐ l ∂(volume.restrict (Ioi (0 : ℝ))).withDensity
      (fun l => ENNReal.ofReal (C * l ^ (-(5 : ℝ)))), 0 < l :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
  have hgg : Measurable fun x : ℝ × Data => g (grow x) := hg.comp measurable_grow
  have hi : Measurable fun l : ℝ => ∫⁻ y, g (grow (l, y)) ∂dataLaw :=
    hgg.lintegral_prod_right'
  have hb : ∀ l : ℝ, ∫⁻ x, g x ∂((ENNReal.ofReal (l ^ 2) * ENNReal.ofReal (l ^ 2)) •
      dataLaw.map fun y => grow (l, y)) =
      (ENNReal.ofReal (l ^ 2) * ENNReal.ofReal (l ^ 2)) * ∫⁻ y, g (grow (l, y)) ∂dataLaw := by
    intro l
    rw [lintegral_smul_measure, smul_eq_mul,
      lintegral_map hg (measurable_growl l)]
  rw [rawPairLaw, Measure.lintegral_bind ⟨_, measurable_fibre, hpos.mono fun l hl => fibre_eq hl⟩
      hg.aemeasurable, lintegral_map hg measurable_grow,
    lintegral_prod _ hgg.aemeasurable, length_integral C hi,
    lintegral_congr_ae (hpos.mono fun l hl => by
      show _ = (ENNReal.ofReal (l ^ 2) * ENNReal.ofReal (l ^ 2)) * ∫⁻ y, g (grow (l, y)) ∂dataLaw
      rw [fibre_eq hl, hb l]),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_five C) (by fun_prop)]
  refine lintegral_congr fun l => ?_
  simp only [Pi.mul_apply, mul_assoc]

#print axioms raw_eq
end CriticalFK.P761
