import CriticalFK.P763Scale
import CriticalFK.P763Window

/-! P763: `P621.Gap6`. Two disks of perimeter `l` are unit disks scaled by `l²`; the total-area window has mass `1/2` for `dl/l`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P763
open S04 S08 P621
open ST3 (LoopCollection)

theorem scale_scale {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (d : DiskState) :
    scaleDisk B (scaleDisk A d) = scaleDisk (A * B) d := by
  rw [P494.scaleDisk_eq hA, P494.scaleDisk_eq hB, P494.scaleDisk_eq (mul_pos hA hB)]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change IGBlueprint.shift (IGBlueprint.shift d.1 (Real.log A / 2)) (Real.log B / 2) = _
    rw [P494.shift_shift, ← add_div, ← Real.log_mul hA.ne' hB.ne']
  · change B.toNNReal • A.toNNReal • d.2.1 = _
    rw [smul_smul, ← Real.toNNReal_mul hB.le, mul_comm B A]
  · change (Real.sqrt B).toNNReal • (Real.sqrt A).toNNReal • d.2.2 = _
    rw [smul_smul, ← Real.toNNReal_mul (Real.sqrt_nonneg _), mul_comm (Real.sqrt B), ← Real.sqrt_mul hA.le]

/-- Total area of the two unit disks. -/
def total (x : Base) : ℝ := diskArea x.1.1 + diskArea x.1.2

/-- The normalization map of S08. -/
def pairOut (y : (DiskState × DiskState) × ℝ) : QuantumPair :=
  let A := diskArea y.1.1 + diskArea y.1.2
  ((A ^ (-(1 / 2 : ℝ)), diskArea y.1.1 / A), (scaleDiskAt 2 A⁻¹ y.1.1, scaleDiskAt 2 A⁻¹ y.1.2), y.2)

def out (x : Base) : QuantumPair × (Bool → LoopCollection) := (pairOut (x.1, x.2.1), x.2.2)

def density (x : Base) : ℝ≥0∞ :=
  unitPairWeight (shape 2) criticalPalmConstant (diskArea x.1.1) (diskArea x.1.2)

theorem area_lift {l : ℝ} (hl : 0 < l) (x : Base) : rawArea (lift (l, x)) = l ^ 2 * total x := by
  have h2 : 0 < l ^ 2 := by positivity
  change diskArea (scaleDisk (l ^ 2) x.1.1) + diskArea (scaleDisk (l ^ 2) x.1.2) = _
  rw [P494.area_scale h2, P494.area_scale h2, total, mul_add]

theorem normalize_lift {l : ℝ} (hl : 0 < l) {x : Base} (hs : 0 < total x) :
    normalizePair (lift (l, x)) = out x := by
  have h2 : 0 < l ^ 2 := by positivity
  have e1 : l / Real.sqrt (l ^ 2 * total x) = total x ^ (-(1 / 2 : ℝ)) := by
    have hq := Real.sqrt_pos.2 hs
    rw [Real.sqrt_mul h2.le, Real.sqrt_sq hl.le, Real.rpow_neg hs.le, ← Real.sqrt_eq_rpow]
    field_simp
  have e2 : diskArea (scaleDisk (l ^ 2) x.1.1) / (l ^ 2 * total x) = diskArea x.1.1 / total x := by
    rw [P494.area_scale h2, mul_div_mul_left _ _ h2.ne']
  have e3 (d : DiskState) : scaleDiskAt 2 (l ^ 2 * total x)⁻¹ (scaleDisk (l ^ 2) d) = scaleDiskAt 2 (total x)⁻¹ d := by
    change scaleDisk _ (scaleDisk _ d) = scaleDisk _ d
    rw [scale_scale h2 (by positivity)]
    congr 1
    field_simp
  unfold normalizePair
  rw [area_lift hl]
  change (((l / _, diskArea (scaleDisk (l ^ 2) x.1.1) / _), (scaleDiskAt 2 _ (scaleDisk (l ^ 2) x.1.1),
    scaleDiskAt 2 _ (scaleDisk (l ^ 2) x.1.2)), x.2.1), x.2.2) = _
  rw [e1, e2, e3, e3]
  rfl

theorem radial {a b l : ℝ} (ha : 0 ≤ a) (hl : 0 < l) :
    ENNReal.ofReal (1 / Real.pi ^ 2 * l ^ (-(5 : ℝ))) * (ENNReal.ofReal (l ^ 2 * a) * ENNReal.ofReal (l ^ 2 * b)) =
      ENNReal.ofReal (1 / Real.pi ^ 2 * (a * b)) * ENNReal.ofReal l⁻¹ := by
  have e : l ^ (-(5 : ℝ)) = (l ^ 5)⁻¹ := by
    rw [Real.rpow_neg hl.le, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by rw [e]; positivity),
    ← ENNReal.ofReal_mul' (inv_nonneg.2 hl.le), e]
  congr 1
  field_simp

theorem density_eq {x : Base} (hs : 0 < total x) :
    density x = ENNReal.ofReal (1 / Real.pi ^ 2 * (diskArea x.1.1 * diskArea x.1.2)) * ENNReal.ofReal (1 / 2) := by
  have h1 : shape 2 = 1 := by norm_num [shape]
  have hs' : diskArea x.1.1 + diskArea x.1.2 ≠ 0 := hs.ne'
  rw [density, unitPairWeight, h1, criticalPalmConstant, ← ENNReal.ofReal_mul' (by norm_num),
    show (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  congr 1
  field_simp

/-- The perimeter is integrated out. -/
theorem inner_integral (A : Set (QuantumPair × (Bool → LoopCollection))) (x : Base) :
    ∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal (1 / Real.pi ^ 2 * l ^ (-(5 : ℝ))) *
      (lift ⁻¹' (normalizePair ⁻¹' A ∩ rawWindow)).indicator weight (l, x) = (out ⁻¹' A).indicator density x := by
  have ha := area_nonneg x.1.1
  have hb := area_nonneg x.1.2
  rcases (add_nonneg ha hb).eq_or_lt with h0 | hs
  · have a0 : diskArea x.1.1 = 0 := by linarith
    have hd : density x = 0 := by simp [density, unitPairWeight, a0]
    have hw (l : ℝ) : weight (l, x) = 0 := by simp [weight, a0]
    simp [indicator_apply, hd, hw]
  · change 0 < total x at hs
    set c := ENNReal.ofReal (1 / Real.pi ^ 2 * (diskArea x.1.1 * diskArea x.1.2)) with hc
    set V : Set ℝ := {l | l ^ 2 * total x ∈ Icc 1 (Real.exp 1)} with hV
    have mV : MeasurableSet V := ((measurable_id.pow_const 2).mul_const _) measurableSet_Icc
    have e : ∀ l ∈ Ioi (0 : ℝ), ENNReal.ofReal (1 / Real.pi ^ 2 * l ^ (-(5 : ℝ))) *
        (lift ⁻¹' (normalizePair ⁻¹' A ∩ rawWindow)).indicator weight (l, x) =
        (out ⁻¹' A).indicator (fun _ => c) x * V.indicator (fun l => ENNReal.ofReal l⁻¹) l := by
      intro l hl
      have m1 : ((l, x) ∈ lift ⁻¹' (normalizePair ⁻¹' A ∩ rawWindow)) ↔ x ∈ out ⁻¹' A ∧ l ∈ V := by
        change (normalizePair (lift (l, x)) ∈ A ∧ rawArea (lift (l, x)) ∈ Icc 1 (Real.exp 1)) ↔ _
        rw [normalize_lift hl hs, area_lift hl]
        rfl
      by_cases h1 : x ∈ out ⁻¹' A
      · by_cases h2 : l ∈ V
        · rw [indicator_of_mem (m1.2 ⟨h1, h2⟩), indicator_of_mem h1, indicator_of_mem h2]
          exact radial ha hl
        · rw [indicator_of_notMem fun h => h2 (m1.1 h).2, indicator_of_notMem h2, mul_zero, mul_zero]
      · rw [indicator_of_notMem fun h => h1 (m1.1 h).1, indicator_of_notMem h1, mul_zero, zero_mul]
    rw [setLIntegral_congr_fun measurableSet_Ioi e,
      lintegral_const_mul _ (measurable_inv.ennreal_ofReal.indicator mV), lintegral_indicator mV,
      Measure.restrict_restrict mV, inter_comm, hV, window_mass hs]
    by_cases h1 : x ∈ out ⁻¹' A
    · rw [indicator_of_mem h1, indicator_of_mem h1, density_eq hs]
    · rw [indicator_of_notMem h1, indicator_of_notMem h1, zero_mul]

theorem measurable_rawArea : Measurable rawArea :=
  (P170.measurable_diskArea.comp measurable_snd.fst.fst).add (P170.measurable_diskArea.comp measurable_snd.fst.snd)

theorem measurable_normalizePair : Measurable normalizePair := by
  have h := P494.measurable_scaleDisk
  have a := measurable_rawArea
  refine Measurable.prodMk (((measurable_fst.div a.sqrt).prodMk
    ((P170.measurable_diskArea.comp measurable_snd.fst.fst).div a)).prodMk (Measurable.prodMk ?_ measurable_snd.snd.fst))
    measurable_snd.snd.snd
  exact (h.comp (a.inv.prodMk measurable_snd.fst.fst)).prodMk (h.comp (a.inv.prodMk measurable_snd.fst.snd))

theorem measurable_pairOut : Measurable pairOut := by
  have h := P494.measurable_scaleDisk
  have a1 := P170.measurable_diskArea.comp
    (measurable_fst.fst : Measurable fun y : (DiskState × DiskState) × ℝ => y.1.1)
  have a := a1.add (P170.measurable_diskArea.comp
    (measurable_fst.snd : Measurable fun y : (DiskState × DiskState) × ℝ => y.1.2))
  refine Measurable.prodMk ((a.pow_const _).prodMk (a1.div a)) (Measurable.prodMk ?_ measurable_snd)
  exact (h.comp (a.inv.prodMk measurable_fst.fst)).prodMk (h.comp (a.inv.prodMk measurable_fst.snd))

theorem measurable_out : Measurable out :=
  (measurable_pairOut.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd

def pairWeight (y : DiskState × DiskState) : ℝ≥0∞ :=
  unitPairWeight (shape 2) criticalPalmConstant (diskArea y.1) (diskArea y.2)

theorem measurable_pairWeight : Measurable pairWeight := by
  have h1 : Measurable fun y : DiskState × DiskState => diskArea y.1 := P170.measurable_diskArea.comp measurable_fst
  have h2 : Measurable fun y : DiskState × DiskState => diskArea y.2 := P170.measurable_diskArea.comp measurable_snd
  unfold pairWeight unitPairWeight
  fun_prop

/-- Two unit disks and the phase. -/
def pairs : Measure ((DiskState × DiskState) × ℝ) := ((diskLaw 2 1).prod (diskLaw 2 1)).prod phaseLaw

instance : IsProbabilityMeasure pairs := by unfold pairs; infer_instance

def assoc : Base → ((DiskState × DiskState) × ℝ) × (Bool → LoopCollection) := MeasurableEquiv.prodAssoc.symm

theorem measurable_assoc : Measurable assoc := MeasurableEquiv.prodAssoc.symm.measurable

theorem map_assoc : base.map assoc = pairs.prod nests := by
  have h : (pairs.prod nests).map MeasurableEquiv.prodAssoc = base := Measure.prodAssoc_prod
  have hi : assoc ∘ MeasurableEquiv.prodAssoc = id := funext fun _ => rfl
  rw [← h, Measure.map_map measurable_assoc MeasurableEquiv.prodAssoc.measurable, hi, Measure.map_id]

/-- The law of S08 with decorations, over the same base. -/
theorem target_eq : decoratedPairLaw (homogeneousPairLaw 2 criticalPalmConstant) S49.nest =
    (base.withDensity density).map out := by
  have hu : Measurable fun y : (DiskState × DiskState) × ℝ => pairWeight y.1 := measurable_pairWeight.comp measurable_fst
  have hg : Measurable fun z : ((DiskState × DiskState) × ℝ) × (Bool → LoopCollection) => pairWeight z.1.1 :=
    hu.comp measurable_fst
  have mp : Measurable (Prod.map pairOut (id : (Bool → LoopCollection) → _)) := measurable_pairOut.prodMap measurable_id
  have e1 : homogeneousPairLaw 2 criticalPalmConstant = (pairs.withDensity fun y => pairWeight y.1).map pairOut := rfl
  calc decoratedPairLaw (homogeneousPairLaw 2 criticalPalmConstant) S49.nest
      = ((pairs.withDensity fun y => pairWeight y.1).map pairOut).prod (nests.map id) := by
        rw [Measure.map_id, ← e1]; rfl
    _ = ((pairs.withDensity fun y => pairWeight y.1).prod nests).map (Prod.map pairOut id) :=
        Measure.map_prod_map _ _ measurable_pairOut measurable_id
    _ = ((pairs.prod nests).withDensity fun z => pairWeight z.1.1).map (Prod.map pairOut id) :=
        congrArg (fun μ => Measure.map (Prod.map pairOut id) μ) (prod_withDensity_left hu)
    _ = ((base.map assoc).withDensity fun z => pairWeight z.1.1).map (Prod.map pairOut id) := by rw [map_assoc]
    _ = ((base.withDensity density).map assoc).map (Prod.map pairOut id) :=
        congrArg (fun μ => Measure.map (Prod.map pairOut id) μ) (withDensity_map_eq measurable_assoc hg)
    _ = (base.withDensity density).map (Prod.map pairOut id ∘ assoc) := Measure.map_map mp measurable_assoc
    _ = (base.withDensity density).map out := rfl

theorem Gap6_of : CriticalFK.P621.Gap6 := by
  unfold P621.Gap6
  rw [target_eq]
  ext A hA
  have mW : MeasurableSet rawWindow := measurable_rawArea measurableSet_Icc
  have mN := measurable_normalizePair hA
  rw [Measure.map_apply measurable_normalizePair hA, Measure.restrict_apply mN, raw_apply _ (mN.inter mW),
    Measure.map_apply measurable_out hA, withDensity_apply _ (measurable_out hA),
    ← lintegral_indicator (measurable_out hA)]
  exact lintegral_congr fun x => inner_integral A x

#print axioms Gap6_of
end CriticalFK.P763
