import CriticalFK.P621Plan
import CriticalFK.P494Kernel

/-! P763: the area-weighted disks of perimeter `l` as images of unit disks, and the law of the raw pair as an integral over the
perimeter and two unit disks. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P763
open S04 S08 P621
open ST3 (LoopCollection)

abbrev Base := (DiskState × DiskState) × ℝ × (Bool → LoopCollection)

def nests : Measure (Bool → LoopCollection) := Measure.pi fun _ : Bool => S49.nest

instance : IsProbabilityMeasure nests := by unfold nests; infer_instance

/-- Two unit disks, the phase and the decorations. -/
def base : Measure Base := ((diskLaw 2 1).prod (diskLaw 2 1)).prod (phaseLaw.prod nests)

instance : IsProbabilityMeasure base := by unfold base; infer_instance

theorem area_nonneg (d : DiskState) : 0 ≤ diskArea d := ENNReal.toReal_nonneg

theorem withDensity_map_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {f : X → Y} {g : Y → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    (μ.map f).withDensity g = (μ.withDensity (g ∘ f)).map f := by
  ext A hA
  rw [withDensity_apply _ hA, Measure.map_apply hf hA, withDensity_apply _ (hf hA), setLIntegral_map hA hg hf]
  rfl

theorem weighted_eq {l : ℝ} (hl : 0 < l) :
    areaWeightedDisk l =
      ((diskLaw 2 1).withDensity fun d => ENNReal.ofReal (l ^ 2 * diskArea d)).map (scaleDisk (l ^ 2)) := by
  have h2 : 0 < l ^ 2 := by positivity
  rw [areaWeightedDisk, P494.disk_scale hl,
    withDensity_map_eq (P494.measurable_scaleAt _) P170.measurable_diskArea.ennreal_ofReal]
  congr 2
  funext d
  exact congrArg ENNReal.ofReal (P494.area_scale h2 d)

def weight (p : ℝ × Base) : ℝ≥0∞ :=
  ENNReal.ofReal (p.1 ^ 2 * diskArea p.2.1.1) * ENNReal.ofReal (p.1 ^ 2 * diskArea p.2.1.2)

def lift (p : ℝ × Base) : RawPair :=
  (p.1, (scaleDisk (p.1 ^ 2) p.2.1.1, scaleDisk (p.1 ^ 2) p.2.1.2), p.2.2)

theorem measurable_weight : Measurable weight := by
  have h := P170.measurable_diskArea
  unfold weight
  exact ((measurable_fst.pow_const 2).mul (h.comp measurable_snd.fst.fst)).ennreal_ofReal.mul
    ((measurable_fst.pow_const 2).mul (h.comp measurable_snd.fst.snd)).ennreal_ofReal

theorem measurable_lift : Measurable lift := by
  have h := P494.measurable_scaleDisk
  unfold lift
  exact measurable_fst.prodMk (((h.comp ((measurable_fst.pow_const 2).prodMk measurable_snd.fst.fst)).prodMk
    (h.comp ((measurable_fst.pow_const 2).prodMk measurable_snd.fst.snd))).prodMk measurable_snd.snd)

/-- The slice at one perimeter. -/
def slice (l : ℝ) : Measure RawPair :=
  (base.withDensity fun x => weight (l, x)).map fun x => lift (l, x)

theorem slice_apply (l : ℝ) {A : Set RawPair} (hA : MeasurableSet A) :
    slice l A = ∫⁻ x, (lift ⁻¹' A).indicator weight (l, x) ∂base := by
  have hm : Measurable fun x : Base => lift (l, x) := measurable_lift.comp measurable_prodMk_left
  rw [slice, Measure.map_apply hm hA, withDensity_apply _ (hm hA), ← lintegral_indicator (hm hA)]
  rfl

theorem measurable_slice : Measurable slice := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  simp only [slice_apply _ hA]
  exact (measurable_weight.indicator (measurable_lift hA)).lintegral_prod_right'

theorem slice_eq {l : ℝ} (hl : 0 < l) :
    (((areaWeightedDisk l).prod (areaWeightedDisk l)).prod (phaseLaw.prod nests)).map (Prod.mk l) = slice l := by
  have hs := P494.measurable_scaleAt (l ^ 2)
  have hf : Measurable fun d : DiskState => ENNReal.ofReal (l ^ 2 * diskArea d) :=
    (P170.measurable_diskArea.const_mul _).ennreal_ofReal
  rw [weighted_eq hl, Measure.map_prod_map _ _ hs hs, prod_withDensity hf hf]
  have e : phaseLaw.prod nests = (phaseLaw.prod nests).map id := Measure.map_id.symm
  rw [e, Measure.map_prod_map _ _ (hs.prodMap hs) measurable_id,
    prod_withDensity_left (f := fun z : DiskState × DiskState => ENNReal.ofReal (l ^ 2 * diskArea z.1) *
      ENNReal.ofReal (l ^ 2 * diskArea z.2)) ((hf.comp measurable_fst).mul (hf.comp measurable_snd)),
    Measure.map_map measurable_prodMk_left ((hs.prodMap hs).prodMap measurable_id)]
  rfl

theorem raw_apply (C : ℝ) {A : Set RawPair} (hA : MeasurableSet A) :
    rawPairLaw C A = ∫⁻ x, (∫⁻ l in Ioi (0 : ℝ),
      ENNReal.ofReal (C * l ^ (-(5 : ℝ))) * (lift ⁻¹' A).indicator weight (l, x)) ∂base := by
  have hd : Measurable fun l : ℝ => ENNReal.ofReal (C * l ^ (-(5 : ℝ))) := by fun_prop
  have hi := measurable_weight.indicator (measurable_lift hA)
  have e : rawPairLaw C = ((volume.restrict (Ioi (0 : ℝ))).withDensity
      fun l => ENNReal.ofReal (C * l ^ (-(5 : ℝ)))).bind slice := by
    refine Measure.bind_congr_right ?_
    refine (withDensity_absolutelyContinuous _ _).ae_le ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with l hl using slice_eq hl
  rw [e, Measure.bind_apply hA measurable_slice.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ hd (g := fun l => slice l A)
      ((Measure.measurable_coe hA).comp measurable_slice)]
  simp only [Pi.mul_apply, slice_apply _ hA]
  rw [lintegral_lintegral_swap ((hd.comp measurable_snd).mul (hi.comp measurable_swap)).aemeasurable]
  refine lintegral_congr fun l => ?_
  exact (lintegral_const_mul _ (hi.comp measurable_prodMk_left)).symm

end CriticalFK.P763
