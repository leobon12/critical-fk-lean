import CriticalFK.P1158Sum
import CriticalFK.P480Mass
import CriticalFK.P505

/-! P1158: from the integral over samples to the sum over cut codes and disks. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1158
open I01 P594 S03

instance filling_countable : Countable S08.Filling := inferInstanceAs (Countable (Σ p : ℕ, Disk p))

instance core_countable (x : PalmSample) : Countable (Core x) := by
  unfold Core
  infer_instance

theorem withTape_measurable (x : PalmSample) : Measurable (withTape x) :=
  (P191.measurable_sigma_in x.1).comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)

open scoped CriticalFK.P505 in
theorem holeDisk_measurable (l : S12.Address) (x : PalmSample) (q : Core x) :
    MeasurableSet {u : Seeds | HoleDisk l (withTape x u) (ofCore (x := x) q)} := by
  exact measurableSet_setOfPred.2 ((measurable_of_countable (fun o : Option (FanCaller
    (ST1.representative x.2.1.1.1)) => ∃ d, o = some d ∧ core (x := x) d.disk = q)).comp
      (P505.finiteCaller_measurable x.2.1.1 x.2.2 l))

/-- Averages over the tape determine the integral, by the law of the cut code. -/
theorem code_sum {P : ℝ} {g : PalmSample → ℝ≥0∞} (hg : Measurable g) (κ : P191.CutCode → ℝ≥0∞)
    (h : ∀ x, palmWeight P x ≠ 0 → ∫⁻ u, g (withTape x u) ∂seedsLaw = κ (P659.readCode x)) :
    ∫⁻ x, g x ∂pairLaw P = ∑' c, S48.mixedCode P {c} * κ c := by
  have hκ : Measurable κ := measurable_of_countable κ
  have hw := P659.palmWeight_measurable P
  have hi : ∫⁻ x, palmWeight P x * g x ∂palmSource =
      ∫⁻ x, palmWeight P x * κ (P659.readCode x) ∂palmSource := by
    have : IsProbabilityMeasure seedsLaw := P659.seeds_probability
    unfold palmSource
    rw [lintegral_sum_measure, lintegral_sum_measure]
    refine tsum_congr fun k => ?_
    have : IsProbabilityMeasure (finiteLaw k) := by unfold finiteLaw; infer_instance
    have m1 : Measurable fun x => palmWeight P x * g x := hw.mul hg
    have m2 : Measurable fun x => palmWeight P x * κ (P659.readCode x) :=
      hw.mul (hκ.comp P659.readCode_measurable)
    have i1 := P191.measurable_sigma_in (E := fun k : ℕ => FiniteSample k × ST1.Flag (ST4.size k)) k
    rw [lintegral_map m1 i1, lintegral_map m2 i1]
    refine (lintegral_prod_symm _ (m1.comp i1).aemeasurable).trans
      (Eq.trans ?_ (lintegral_prod_symm _ (m2.comp i1).aemeasurable).symm)
    refine lintegral_congr fun t => ?_
    have m3 : Measurable fun y : FiniteSample k => (⟨k,(y,t)⟩ : PalmSample) :=
      i1.comp (measurable_id.prodMk measurable_const)
    unfold finiteLaw
    refine (lintegral_prod _ (m1.comp m3).aemeasurable).trans
      (Eq.trans ?_ (lintegral_prod _ (m2.comp m3).aemeasurable).symm)
    refine lintegral_congr fun y => ?_
    have h1 := h ⟨k,((y,fun _ => 0),t)⟩
    have m4 : Measurable fun u : Seeds => g ⟨k,((y,u),t)⟩ :=
      hg.comp (withTape_measurable ⟨k,((y,fun _ => 0),t)⟩)
    change ∫⁻ u, palmWeight P ⟨k,((y,fun _ => 0),t)⟩ * g ⟨k,((y,u),t)⟩ ∂seedsLaw =
      ∫⁻ _, palmWeight P ⟨k,((y,fun _ => 0),t)⟩ * κ (P659.readCode ⟨k,((y,fun _ => 0),t)⟩) ∂seedsLaw
    rw [lintegral_const_mul _ m4, lintegral_const, measure_univ, mul_one]
    by_cases h0 : palmWeight P ⟨k,((y,fun _ => 0),t)⟩ = 0
    · rw [h0, zero_mul, zero_mul]
    · exact congrArg _ (h1 h0)
  have h2 : ∫⁻ x, g x ∂pairLaw P = ∫⁻ x, κ (P659.readCode x) ∂pairLaw P := by
    unfold pairLaw S15.weightedPrototype
    rw [lintegral_smul_measure, lintegral_smul_measure,
      lintegral_withDensity_eq_lintegral_mul _ hw hg,
      lintegral_withDensity_eq_lintegral_mul (g := fun x => κ (P659.readCode x)) _ hw
        (hκ.comp P659.readCode_measurable)]
    exact congrArg _ hi
  rw [h2, ← lintegral_map hκ P659.readCode_measurable, P659.pairLaw_readCode P505.ring_law,
    lintegral_countable']
  exact tsum_congr fun c => mul_comm _ _

/-- A point: a sample (its tape does not matter) with an embedded disk of the map. -/
abbrev Pt := Σ x : PalmSample, Core x

def fillOf (z : Pt) : S08.Filling := z.2.1.1

/-- The contribution of the disk z.2, averaged over the tape and the marks. -/
def part (l : S12.Address) (J : PalmSample × MosaicMarks → ℕ → ℝ≥0∞) (z : Pt) (v : ℕ) : ℝ≥0∞ :=
  ∫⁻ u, {u : Seeds | HoleDisk l (withTape z.1 u) (ofCore (x := z.1) z.2)}.indicator
    (fun u => ∫⁻ m, J (withTape z.1 u,m) v ∂mosaicMarkLaw) u ∂seedsLaw

instance marks_sfinite : SFinite mosaicMarkLaw := by
  have : IsProbabilityMeasure seedsLaw := P659.seeds_probability
  unfold mosaicMarkLaw
  infer_instance

/-- The part of the marks integral at a fixed tape. -/
def slice (J : PalmSample × MosaicMarks → ℕ → ℝ≥0∞) (x : PalmSample) (v : ℕ) (u : Seeds) : ℝ≥0∞ :=
  ∫⁻ m, J (withTape x u,m) v ∂mosaicMarkLaw

theorem slice_measurable {J : PalmSample × MosaicMarks → ℕ → ℝ≥0∞} (hJ : ∀ v, Measurable fun w => J w v)
    (x : PalmSample) (v : ℕ) : Measurable (slice J x v) :=
  Measurable.lintegral_prod_right' (f := fun p : Seeds × MosaicMarks => J (withTape x p.1,p.2) v)
    ((hJ v).comp (((withTape_measurable x).comp measurable_fst).prodMk measurable_snd))

def holeTapes (l : S12.Address) (x : PalmSample) (q : Core x) : Set Seeds :=
  {u | HoleDisk l (withTape x u) (ofCore (x := x) q)}

theorem slice_split (l : S12.Address) (J : PalmSample × MosaicMarks → ℕ → ℝ≥0∞)
    (hJ : ∀ v, Measurable fun w => J w v) (h0 : ∀ w v, J w v ≠ 0 → (finiteCaller w.1 l).isSome)
    (a : S08.Filling → ℕ → ℝ≥0∞) (b : PalmSample × MosaicMarks → ℕ → ℝ≥0∞)
    (hb : ∀ w d, finiteCaller w.1 l = some d → b w = a d.disk.filling) (x : PalmSample) (u : Seeds) :
    ∫⁻ m, ∑' v, J (withTape x u,m) v * b (withTape x u,m) v ∂mosaicMarkLaw =
      ∑' q : Core x, ∑' v, (holeTapes l x q).indicator (slice J x v) u * a q.1.1 v := by
  have mm : ∀ v, Measurable fun m => J (withTape x u,m) v := fun v =>
    (hJ v).comp (measurable_const.prodMk measurable_id)
  cases hd : finiteCaller (withTape x u) l with
  | none =>
    have z : ∀ m v, J (withTape x u,m) v = 0 := fun m v => by
      by_contra h
      have h1 := h0 _ v h
      rw [hd] at h1
      cases h1
    have z' : ∀ v, slice J x v u = 0 := fun v => by simp [slice, z]
    have z2 : ∀ (q : Core x) v, (holeTapes l x q).indicator (slice J x v) u = 0 := fun q v => by
      unfold indicator; split_ifs
      · exact z' v
      · rfl
    simp [z, z2]
  | some d =>
    have hb' : ∀ m, b (withTape x u,m) = a d.disk.filling := fun m => hb (withTape x u,m) d hd
    let q0 : Core x := core (x := x) d.disk
    have h1 : ∑' q : Core x, ∑' v, (holeTapes l x q).indicator (slice J x v) u * a q.1.1 v =
        ∑' v, (holeTapes l x q0).indicator (slice J x v) u * a q0.1.1 v := by
      refine tsum_eq_single q0 fun q hq => ENNReal.tsum_eq_zero.2 fun v => ?_
      rw [indicator_of_notMem, zero_mul]
      rintro ⟨d', hd', h⟩
      obtain rfl : d = d' := Option.some.inj (hd.symm.trans hd')
      exact hq h.symm
    have h2 : u ∈ holeTapes l x q0 := ⟨d, hd, rfl⟩
    have h3 : ∀ v, AEMeasurable (fun m => J (withTape x u,m) v * a d.disk.filling v) mosaicMarkLaw :=
      fun v => ((mm v).mul_const (a d.disk.filling v)).aemeasurable
    calc _ = ∫⁻ m, ∑' v, J (withTape x u,m) v * a d.disk.filling v ∂mosaicMarkLaw :=
          lintegral_congr fun m => by rw [hb' m]
      _ = ∑' v, ∫⁻ m, J (withTape x u,m) v * a d.disk.filling v ∂mosaicMarkLaw := lintegral_tsum h3
      _ = ∑' v, slice J x v u * a d.disk.filling v :=
          tsum_congr fun v => lintegral_mul_const (a d.disk.filling v) (mm v)
      _ = _ := by
          rw [h1]
          exact tsum_congr fun v => by rw [indicator_of_mem h2]; rfl

/-- What depends on the outside, and on the filling of the disk, splits over the disks. -/
theorem tape_split (l : S12.Address) (J : PalmSample × MosaicMarks → ℕ → ℝ≥0∞)
    (hJ : ∀ v, Measurable fun w => J w v) (h0 : ∀ w v, J w v ≠ 0 → (finiteCaller w.1 l).isSome)
    (a : S08.Filling → ℕ → ℝ≥0∞) (b : PalmSample × MosaicMarks → ℕ → ℝ≥0∞)
    (hb : ∀ w d, finiteCaller w.1 l = some d → b w = a d.disk.filling) (x : PalmSample) :
    ∫⁻ u, ∫⁻ m, ∑' v, J (withTape x u,m) v * b (withTape x u,m) v ∂mosaicMarkLaw ∂seedsLaw =
      ∑' q : Core x, ∑' v, part l J ⟨x,q⟩ v * a q.1.1 v := by
  have hi : ∀ (q : Core x) v, Measurable ((holeTapes l x q).indicator (slice J x v)) := fun q v =>
    (slice_measurable hJ x v).indicator (holeDisk_measurable l x q)
  rw [lintegral_congr (slice_split l J hJ h0 a b hb x),
    lintegral_tsum fun q => (Measurable.tsum fun v => (hi q v).mul_const _).aemeasurable]
  refine tsum_congr fun q => ?_
  rw [lintegral_tsum fun v => ((hi q v).mul_const _).aemeasurable]
  exact tsum_congr fun v => lintegral_mul_const _ (hi q v)

end CriticalFK.P1158
