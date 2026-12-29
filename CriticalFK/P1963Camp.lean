import CriticalFK.P1964Walls
import CriticalFK.P1966Loops
import CriticalFK.P65Inversion

/-! P1963, part 9: **`signedPalm` as a Campbell measure of walls** (`signed_int`): draw the sphere; draw field and walls, count a wall, throw the flag; then paint. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal Classical
namespace CriticalFK.P1963
open S08 S10 P1942 P705
open ST3 (Loop LoopCollection)
open I01 (wallBlue flipSample)

/-- The walls with field, one counted. -/
def camp : Measure PalmSample := wallCampbell (preliminaryLaw false)

instance camp_sfinite [IsProbabilityMeasure (preliminaryLaw false)] : SFinite camp := by unfold camp wallCampbell; infer_instance

/-- Paint: the side c of L gets blue. -/
def paint (l : Loop × Bool) (w : WallSample) : WallSample := if wallBlue l.1 (pt 0) w ↔ pt 0 ∈ sideDomain l.1 l.2 then w else flipSample w

theorem paint_measurable : Measurable fun p : (Loop × Bool) × WallSample => paint p.1 p.2 := by
  have h1 := P589.Colours.wallBlue_measurable (L := fun p : (Loop × Bool) × WallSample => p.1.1) (p := fun _ => pt 0) (w := Prod.snd) (by fun_prop) measurable_const measurable_snd
  have h2 : MeasurableSet {p : (Loop × Bool) × WallSample | pt 0 ∈ sideDomain p.1.1 p.1.2} :=
    (by fun_prop : Measurable fun p : (Loop × Bool) × WallSample => ((p.1,pt 0) : (Loop × Bool) × ST3.Sphere)) P170.measurableSet_side
  exact Measurable.ite (h1.iff h2) measurable_snd (P589.Colours.flipSample_measurable.comp measurable_snd)

theorem paint_eq (d : DecoratedPalmPoint) (w : WallSample) : paintTarget (tgt d) w = paint d.2.2 w := by
  unfold paintTarget paint tgt
  simp only [decide_eq_true_eq]

/-- The kernel of J' is the companion, painted. -/
theorem seen_int [IsMarkovKernel I01.fieldCompanionKernel] (d : DecoratedPalmPoint) {g : AuxiliaryField → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ J, g J ∂P1853.seenKernel (tgt d) = ∫⁻ w, g (paint d.2.2 w).1 ∂I01.fieldCompanionKernel (d.1,d.2.1) := by
  have mp : Measurable (paint d.2.2) := paint_measurable.comp measurable_prodMk_left
  rw [P1853.seenKernel, Kernel.map_apply _ measurable_fst, targetKernel_apply, show paintTarget (tgt d) = paint d.2.2 from funext (paint_eq d),
    lintegral_map hg measurable_fst, lintegral_map (f := fun w : WallSample => g w.1) (hg.comp measurable_fst) mp]
  rfl

/-- Counted walls and counted loops, for a functional of field and walls. -/
theorem camp_int (hb : PreliminaryCoupling false (preliminaryLaw false)) {g : WallSample × Loop → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g (x.1,x.2.loop) ∂camp = ∫⁻ w, ∫⁻ L, g (w,L) ∂loopCounting (unmarked w.2) ∂preliminaryLaw false := by
  have hG : Measurable fun x : PalmSample => g (x.1,x.2.loop) := hg.comp (measurable_fst.prodMk (P209.measurable_loop.comp measurable_snd))
  have hs (n : ℕ) : Measurable fun x : WallSample => (x, selectedWall x.2 n) :=
    measurable_id.prodMk ((P208.measurable_selectedWall n).comp measurable_snd)
  rw [camp, wallCampbell, lintegral_sum_measure]
  have h1 (n : ℕ) : ∫⁻ x, g (x.1,x.2.loop) ∂((preliminaryLaw false).restrict {x | (x.2 n).isSome}).map (fun x => (x, selectedWall x.2 n)) =
      ∫⁻ x, (if (x.2 n).isSome then g (x,(selectedWall x.2 n).loop) else 0) ∂preliminaryLaw false := by
    rw [lintegral_map hG (hs n), ← lintegral_indicator (P208.measurable_wallSelected n)]
    refine lintegral_congr fun x => ?_
    simp only [indicator_apply, mem_ofPred_eq]
  have h2 (n : ℕ) : Measurable fun x : WallSample => if (x.2 n).isSome then g (x,(selectedWall x.2 n).loop) else 0 :=
    Measurable.ite (P208.measurable_wallSelected n) (hG.comp (hs n)) measurable_const
  simp_rw [h1]
  rw [← lintegral_tsum fun n => (h2 n).aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [hb.2.2.1] with w hw
  have e := P1166.occurrenceSum_unmarked hw.1 fun q => g (w,q.2)
  rw [← e]
  unfold P1166.occurrenceSum loopCounting
  rw [lintegral_sum_measure]
  exact tsum_congr fun i => (lintegral_dirac' _ (hg.comp measurable_prodMk_left)).symm

/-- **`signedPalm`, drawn from the walls.** -/
theorem signed_int (hC : S02.CLE4SphereLaw) (h6 : P6_1) {f : (ST2.State × Loop × Bool) × AuxiliaryField → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f ((y.1.1,y.1.2.2),y.2) ∂signedPalm =
      ∫⁻ s, ∫⁻ q, f ((s,q.1.2.loop,q.2),(paint (q.1.2.loop,q.2) q.1.1).1) ∂camp.prod fairSide ∂(ST2.Pcrit : Measure ST2.State) := by
  have hb := (h6.1 false).1
  have hk := P513.FieldCompanionExtension_of hC h6.1
  have : IsMarkovKernel I01.fieldCompanionKernel := hk.1
  have : IsMarkovKernel P1853.seenKernel := Kernel.IsMarkovKernel.map _ measurable_fst
  have : IsProbabilityMeasure (preliminaryLaw false) := hb.1
  have hu : Measurable fun w : WallSample => unmarked w.2 := hb.2.2.2.1
  let H : (ST2.State × Loop × Bool) × WallSample → ℝ≥0∞ := fun q => f ((q.1.1,q.1.2),(paint q.1.2 q.2).1)
  have mH : Measurable H := hf.comp ((by fun_prop : Measurable fun q : (ST2.State × Loop × Bool) × WallSample => (q.1.1,q.1.2)).prodMk
    (paint_measurable.comp (by fun_prop : Measurable fun q : (ST2.State × Loop × Bool) × WallSample => (q.1.2,q.2))).fst)
  have m0 : Measurable fun y : DecoratedPalmPoint × AuxiliaryField => ((y.1.1,y.1.2.2),y.2) := by fun_prop
  -- the loops are counted after the field is drawn
  let Φ : (ST2.State × LoopCollection) × WallSample → ℝ≥0∞ := fun t => ∫⁻ L, ∫⁻ b, H ((t.1.1,L,b),t.2) ∂fairSide ∂loopCounting t.1.2
  have mb : Measurable fun t : ((ST2.State × LoopCollection) × WallSample) × Loop => ∫⁻ b, H ((t.1.1.1,t.2,b),t.1.2) ∂fairSide :=
    Measurable.lintegral_prod_right' (f := fun t : (((ST2.State × LoopCollection) × WallSample) × Loop) × Bool => H ((t.1.1.1.1,t.1.2,t.2),t.1.1.2))
      (mH.comp (by fun_prop))
  have mΦ : Measurable Φ := Measurable.lintegral_kernel_prod_right'
    (κ := P170.countingKernel.comap (fun t : (ST2.State × LoopCollection) × WallSample => t.1.2) (by fun_prop)) mb
  have e1 : ∫⁻ y, f ((y.1.1,y.1.2.2),y.2) ∂signedPalm = ∫⁻ d, ∫⁻ w, H ((d.1,d.2.2),w) ∂I01.fieldCompanionKernel (d.1,d.2.1) ∂criticalDecoratedPalm := by
    unfold signedPalm
    rw [Measure.lintegral_compProd (f := fun y : DecoratedPalmPoint × AuxiliaryField => f ((y.1.1,y.1.2.2),y.2)) (hf.comp m0)]
    refine lintegral_congr fun d => ?_
    rw [Kernel.comap_apply]
    exact seen_int d (g := fun J => f ((d.1,d.2.2),J)) (hf.comp measurable_prodMk_left)
  have mD : Measurable fun d : DecoratedPalmPoint => ∫⁻ w, H ((d.1,d.2.2),w) ∂I01.fieldCompanionKernel (d.1,d.2.1) :=
    Measurable.lintegral_kernel_prod_right' (κ := I01.fieldCompanionKernel.comap (fun d : DecoratedPalmPoint => (d.1,d.2.1)) (by fun_prop))
      (f := fun t : DecoratedPalmPoint × WallSample => H ((t.1.1,t.1.2.2),t.2)) (mH.comp (by fun_prop))
  have e2 : ∀ (s : ST2.State) (Γ : LoopCollection), ∫⁻ L, ∫⁻ b, ∫⁻ w, H ((s,L,b),w) ∂I01.fieldCompanionKernel (s,Γ) ∂fairSide ∂loopCounting Γ =
      ∫⁻ w, Φ ((s,Γ),w) ∂I01.fieldCompanionKernel (s,Γ) := by
    intro s Γ
    have a1 : ∀ L, ∫⁻ b, ∫⁻ w, H ((s,L,b),w) ∂I01.fieldCompanionKernel (s,Γ) ∂fairSide = ∫⁻ w, ∫⁻ b, H ((s,L,b),w) ∂fairSide ∂I01.fieldCompanionKernel (s,Γ) := fun L =>
      lintegral_lintegral_swap (f := fun b w => H ((s,L,b),w)) (mH.comp (by fun_prop : Measurable fun q : Bool × WallSample => (((s,L,q.1),q.2) : (ST2.State × Loop × Bool) × WallSample))).aemeasurable
    simp_rw [a1]
    exact lintegral_lintegral_swap (f := fun L w => ∫⁻ b, H ((s,L,b),w) ∂fairSide)
      (mb.comp (by fun_prop : Measurable fun q : Loop × WallSample => (((s,Γ),q.2),q.1))).aemeasurable
  have mt : Measurable fun z : ST2.State × WallSample => ((z.1,unmarked z.2.2),z.2) :=
    (measurable_fst.prodMk (hu.comp measurable_snd)).prodMk measurable_snd
  rw [e1, criticalDecoratedPalm, P170.decorated_lintegral _ _ mD]
  simp_rw [e2]
  have mI : Measurable fun t : ST2.State × LoopCollection => ∫⁻ w, Φ (t,w) ∂I01.fieldCompanionKernel t := mΦ.lintegral_kernel_prod_right'
  rw [← lintegral_prod (fun t : ST2.State × LoopCollection => ∫⁻ w, Φ (t,w) ∂I01.fieldCompanionKernel t) mI.aemeasurable, ← Measure.lintegral_compProd mΦ, hk.2,
    lintegral_map mΦ mt, I01.sphereFieldLaw, lintegral_prod (fun z : ST2.State × WallSample => Φ ((z.1,unmarked z.2.2),z.2)) (mΦ.comp mt).aemeasurable]
  refine lintegral_congr fun s => ?_
  have mg : Measurable fun q : WallSample × Loop => ∫⁻ b, H ((s,q.2,b),q.1) ∂fairSide :=
    Measurable.lintegral_prod_right' (f := fun t : (WallSample × Loop) × Bool => H ((s,t.1.2,t.2),t.1.1)) (mH.comp (by fun_prop))
  have e3 := camp_int hb mg
  have mq : Measurable fun q : PalmSample × Bool => f ((s,q.1.2.loop,q.2),(paint (q.1.2.loop,q.2) q.1.1).1) :=
    mH.comp (((measurable_const.prodMk ((P209.measurable_loop.comp measurable_fst.snd).prodMk measurable_snd))).prodMk measurable_fst.fst)
  exact e3.symm.trans (lintegral_prod _ mq.aemeasurable).symm

/-- The point 0 is on no counted wall. -/
theorem zero_off (hC : S02.CLE4SphereLaw) (hb : PreliminaryCoupling false (preliminaryLaw false))
    (h : ∀ᵐ x ∂camp, pole ∉ x.2.loop.trace) : ∀ᵐ x ∂camp, pt 0 ∉ x.2.loop.trace := by
  obtain ⟨ν, n1, n2⟩ := hb.2.2.2.2.1
  have hν := hC.2.1 ν n1
  have hf : ((preliminaryLaw false).map fun x => unmarked x.2).map (ST3.mapCollection P65.inversion) = (preliminaryLaw false).map fun x => unmarked x.2 := by
    rw [n2, hν]; exact hC.2.2.1 _ P65.inversion_mobius
  let S : Set (LoopCollection × Loop) := {q | pole ∈ q.2.trace}
  have mS : MeasurableSet S :=
    (by fun_prop : Measurable fun q : LoopCollection × Loop => ((q.2,pole) : Loop × ST3.Sphere)) P170.measurableSet_trace
  have k := P1166.lintegral_unsigned_map (hb.2.2.1.mono fun _ hx => hx.1) hf (g := S.indicator (1 : LoopCollection × Loop → ℝ≥0∞)) (measurable_one.indicator mS)
  have z : ∫⁻ x, S.indicator (1 : LoopCollection × Loop → ℝ≥0∞) (unmarked x.1.2,x.2.loop) ∂wallCampbell (preliminaryLaw false) = 0 := by
    refine (lintegral_congr_ae (h.mono fun x hx => ?_)).trans lintegral_zero
    exact indicator_of_notMem (show (unmarked x.1.2,x.2.loop) ∉ S from hx) (1 : LoopCollection × Loop → ℝ≥0∞)
  rw [z] at k
  have mu := (ST3.mapCollection_continuous P65.inversion).measurable
  have mloop : Measurable fun x : PalmSample => x.2.loop := P209.measurable_loop.comp measurable_snd
  have ml : Measurable fun x : PalmSample => x.2.loop.map P65.inversion := (P1166.measurable_loop_map P65.inversion).comp mloop
  have mE : MeasurableSet {x : PalmSample | pole ∈ (x.2.loop.map P65.inversion).trace} :=
    (ml.prodMk measurable_const : Measurable fun x : PalmSample => ((x.2.loop.map P65.inversion,pole) : Loop × ST3.Sphere)) P170.measurableSet_trace
  have k2 : camp {x : PalmSample | pole ∈ (x.2.loop.map P65.inversion).trace} = 0 := by
    rw [← lintegral_indicator_one mE]; exact k
  refine (measure_eq_zero_iff_ae_notMem.1 k2).mono fun x hx h0 => hx ?_
  show pole ∈ (x.2.loop.map P65.inversion).trace
  rw [P170.trace_map]
  exact ⟨pt 0, h0, P65.inversion_zero⟩

end CriticalFK.P1963
