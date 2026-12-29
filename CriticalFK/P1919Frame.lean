import CriticalFK.H23Defs

/-! P1919: the drawn sphere as an integral over cut record, frame and free marks; two fresh frames one after the other are one. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1919
open S08 S48 I01 P1637 P1699 P534 H23

/-- Mean over three free area marks of the sphere. -/
def marked (g : S09.SphereMarked → ℝ≥0∞) (d : DecoratedPalmPoint) : ℝ≥0∞ := ∫⁻ m, g (markedOf d m) ∂P782.palmMarks d

/-- Mean over a frame with red third point, and then over free marks. -/
def refr (g : S09.SphereMarked → ℝ≥0∞) (d : DecoratedPalmPoint) : ℝ≥0∞ := ∫⁻ p, marked g (P623.movedPalm d p) ∂redMarks d

theorem reframed_eq (g : S09.SphereMarked → ℝ≥0∞) : reframed g = fun z => refr g (palmOf z) := rfl

theorem markedOf_measurable : Measurable fun q : DecoratedPalmPoint × Marks => markedOf q.1 q.2 := by unfold markedOf; fun_prop

theorem palmOf_measurable : Measurable palmOf := by unfold palmOf; fun_prop

variable {g : S09.SphereMarked → ℝ≥0∞}

theorem marked_measurable (hg : Measurable g) : Measurable (marked g) :=
  (hg.comp markedOf_measurable).lintegral_kernel_prod_right' (κ := P782.palmMarks)

theorem refr_measurable (hg : Measurable g) : Measurable (refr g) :=
  ((marked_measurable hg).comp P782.measurable_movedPalm).lintegral_kernel_prod_right' (κ := redMarks)

theorem reframed_measurable (hg : Measurable g) : Measurable (reframed g) := (refr_measurable hg).comp palmOf_measurable

/-- The flag is not read. -/
theorem marked_congr {d d' : DecoratedPalmPoint} (h1 : d.1 = d'.1) (h2 : d.2.1 = d'.2.1) (h3 : d.2.2.1 = d'.2.2.1) :
    marked g d = marked g d' := by
  obtain ⟨s, Γ, L, b⟩ := d
  obtain ⟨s', Γ', L', b'⟩ := d'
  obtain rfl : s = s' := h1
  obtain rfl : Γ = Γ' := h2
  obtain rfl : L = L' := h3
  rfl

/-- **The drawn sphere.** -/
theorem drawn_int (κ : Kernel (LoopDisk × LoopDisk) (CutRecord × ℝ)) [IsMarkovKernel κ] (y : LoopDisk × LoopDisk) (hg : Measurable g) :
    ∫⁻ z, g z ∂(allK κ).map drawnSphere y = ∫⁻ x, refr g x.1.1 ∂κ y := by
  have m2 : Measurable fun a : Draw => marked g (P623.movedPalm a.1.1.1 a.2) :=
    (marked_measurable hg).comp (P782.measurable_movedPalm.comp (measurable_fst.fst.fst.prodMk measurable_snd))
  rw [Kernel.map_apply _ drawnSphere_measurable, lintegral_map hg drawnSphere_measurable]
  exact (allK_lintegral κ y (hg.comp drawnSphere_measurable)).trans (drawK_lintegral κ y m2)

theorem red_good {x : DecoratedPalmPoint} (hx : PalmGood x) : ∀ᵐ p ∂redMarks x, ST2.DistinctMarks p ∧ p 2 ∈ redSide x := by
  have ha : redProb x ≠ 0 := by rw [redProb_eq]; exact (hx.sides _).ne'
  have hS : MeasurableSet {p : Marks | p 2 ∈ redSide x} := measurable_prodMk_left P1699.redSet_measurable
  have hd : ∀ᵐ p ∂redMarks x, ST2.DistinctMarks p := (red_ac x).ae_le hx.distinct
  exact hd.and ((red_ae ha hS).2 (ae_of_all _ fun p hp => hp))

/-- The red side in the new frame. -/
theorem red_moved {x : DecoratedPalmPoint} (hx : PalmGood x) {p : Marks} (hp : ST2.DistinctMarks p) (hr : p 2 ∈ redSide x) :
    redSide (P623.movedPalm x p) = (ST2.normalizingMap p).symm '' redSide x := by
  have h := moved_red hx hp hr
  unfold redSide at h ⊢
  rw [h.2]; exact h.1

theorem redProb_moved {x : DecoratedPalmPoint} (hx : PalmGood x) {p : Marks} (hp : ST2.DistinctMarks p) (hr : p 2 ∈ redSide x) :
    redProb (P623.movedPalm x p) = redProb x := by
  rw [redProb_eq, redProb_eq, red_moved hx hp hr]
  change ((ST2.resampledState x.1 p).2 : Measure ST3.Sphere) _ = _
  rw [P49.resampledState_area]
  refine ((ST2.normalizingMap p).symm.toMeasurableEquiv.map_apply _).trans ?_
  congr 1
  exact preimage_image_eq _ (ST2.normalizingMap p).symm.injective

/-- Two frames one after the other are one, for sphere, loops and marked loop. -/
theorem marked_twice (x : DecoratedPalmPoint) {p n : Marks} (hp : ST2.DistinctMarks p) (hn : ST2.DistinctMarks n) :
    marked g (P623.movedPalm (P623.movedPalm x p) (readIn p n)) = marked g (P623.movedPalm x n) := by
  have ht := congrArg Homeomorph.symm (P49.normalizingMap_trans hp hn)
  refine marked_congr (P49.resampledState_comp x.1 hp hn) ?_ ?_
  · change ST3.mapCollection _ (ST3.mapCollection _ _) = ST3.mapCollection _ _
    rw [← P38.mapCollection_trans, ← ht]; rfl
  · change ST3.Loop.map _ (ST3.Loop.map _ _) = ST3.Loop.map _ _
    rw [← P38.loop_map_trans, ← ht]; rfl

/-- **A frame after a frame gives the same mean.** -/
theorem refr_moved {x : DecoratedPalmPoint} (hx : PalmGood x) (hg : Measurable g) {p : Marks} (hp : ST2.DistinctMarks p)
    (hr : p 2 ∈ redSide x) : refr g (P623.movedPalm x p) = refr g x := by
  have ha : redProb x ≠ 0 := by rw [redProb_eq]; exact (hx.sides _).ne'
  have ha' : redProb (P623.movedPalm x p) ≠ 0 := by rw [redProb_moved hx hp hr]; exact ha
  have mm : ∀ d : DecoratedPalmPoint, Measurable fun n : Marks => marked g (P623.movedPalm d n) := fun d =>
    (marked_measurable hg).comp (P782.measurable_movedPalm.comp measurable_prodMk_left)
  have hc : Measurable (readIn p) :=
    measurable_pi_iff.2 fun i => (ST2.normalizingMap p).symm.continuous.measurable.comp (measurable_pi_apply i)
  have ek : P782.palmMarks (P623.movedPalm x p) = (P782.palmMarks x).map (readIn p) := by
    change ST2.threeAreaMarks ((ST2.resampledState x.1 p).2 : Measure ST2.Sphere) = _
    rw [P49.resampledState_area, P49.threeAreaMarks_map]; rfl
  unfold refr
  rw [red_lintegral ha' (mm _), red_lintegral ha (mm _), redProb_moved hx hp hr, ek,
    lintegral_map ((mm _).indicator (measurable_prodMk_left P1699.redSet_measurable)) hc]
  refine congrArg _ (lintegral_congr_ae (hx.distinct.mono fun n hn => ?_))
  have h1 : readIn p n ∈ Prod.mk (P623.movedPalm x p) ⁻¹' redSet ↔ n ∈ Prod.mk x ⁻¹' redSet := by
    change (ST2.normalizingMap p).symm (n 2) ∈ redSide (P623.movedPalm x p) ↔ n 2 ∈ redSide x
    rw [red_moved hx hp hr, (ST2.normalizingMap p).symm.injective.mem_set_image]
  simp only [indicator, h1, marked_twice x hp hn]

/-- **The new frame does not change the drawn sphere**, over one record. -/
theorem refr_twice {x : DecoratedPalmPoint} (hx : PalmGood x) (hg : Measurable g) : refr (reframed g) x = refr g x := by
  have e : ∀ᵐ p ∂redMarks x, marked (reframed g) (P623.movedPalm x p) = refr g x := by
    filter_upwards [red_good hx] with p ⟨hp, hr⟩
    have h1 : ∀ m, reframed g (markedOf (P623.movedPalm x p) m) = refr g x := fun m => by
      have h2 : palmOf (markedOf (P623.movedPalm x p) m) = P623.movedPalm x p :=
        Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (moved_red hx hp hr).2.symm))
      change refr g (palmOf (markedOf (P623.movedPalm x p) m)) = _
      rw [h2, refr_moved hx hg hp hr]
    unfold marked
    simp only [h1, lintegral_const, measure_univ, mul_one]
  unfold refr at e ⊢
  rw [lintegral_congr_ae e, lintegral_const, measure_univ, mul_one]

end CriticalFK.P1919
#print axioms CriticalFK.P1919.refr_twice
