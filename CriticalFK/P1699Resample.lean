import CriticalFK.P782
import CriticalFK.P783Loops
import CriticalFK.P783Sides
import CriticalFK.P783Refresh
import CriticalFK.P513Sphere
import CriticalFK.P495Record
import CriticalFK.P705Sides

/-! P1699: three new area marks on the Palm measure of sphere, loops and marked loop give the Palm measure again; so
almost every cut record, seen from three new marks, is again a good record. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical ProbabilityTheory
namespace CriticalFK.P1699
open ST3 S08

abbrev Marks := Fin 3 → ST2.Sphere

/-- A property of sphere and loops survives the marking of a loop. -/
theorem palm_base {P : Measure ST2.State} {ν : Measure LoopCollection} {q : ST2.State × LoopCollection → Prop}
    (h : ∀ᵐ x ∂P.prod ν, q x) : ∀ᵐ r ∂decoratedLoopPalm P ν, q (r.1, r.2.1) := by
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  let f : DecoratedPalmPoint → ST2.State × LoopCollection := fun r => (r.1, r.2.1)
  have mf : Measurable f := by fun_prop
  unfold decoratedLoopPalm
  refine P189.ae_bind P170.decorated_measurable.aemeasurable (N := f ⁻¹' N) (mf hNm) (fun r hr => ?_) ?_
  · by_contra hc
    exact hr (hN hc)
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with x hx
    have mg : Measurable (fun y : Loop × Bool => (x.1, x.2, y.1, y.2)) := by fun_prop
    rw [Measure.map_apply mg (mf hNm)]
    exact measure_eq_zero_iff_ae_notMem.2 (ae_of_all _ fun y hy => hx hy)

/-- What is used of a sphere with loops and a marked loop. -/
structure PalmGood (x : DecoratedPalmPoint) : Prop where
  loops : x.2.1.IsSimpleDisjoint
  simple : x.2.2.1.IsSimple
  planar : (OnePoint.infty : Sphere) ∉ x.2.2.1.trace
  null : (x.1.2 : Measure Sphere) x.2.2.1.trace = 0
  sides : ∀ b, 0 < (x.1.2 : Measure Sphere) (sideDomain x.2.2.1 b)
  distinct : ∀ᵐ p ∂P782.palmMarks x, ST2.DistinctMarks p

theorem palm_good (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) : ∀ᵐ x ∂criticalDecoratedPalm, PalmGood x := by
  have h1 : ∀ᵐ s ∂(ST2.Pcrit : Measure ST2.State), ∀ᵐ p ∂P783.marksK s, ST2.DistinctMarks p :=
    P783.marks_distinct P513.resampling
  have h2 := palm_base (P := (ST2.Pcrit : Measure ST2.State)) (ν := (cle4Law : Measure LoopCollection))
    (q := fun x => (∀ᵐ p ∂P783.marksK x.1, ST2.DistinctMarks p)) (Measure.quasiMeasurePreserving_fst.ae h1)
  filter_upwards [P495.palm_is_loop (P := (ST2.Pcrit : Measure ST2.State)) (ν := (cle4Law : Measure LoopCollection)),
    P495.palm_two_sided h9, P495.decorated_of_loops (P := (ST2.Pcrit : Measure ST2.State)) hC.2.2.2.1, h2]
    with x ⟨i, hi⟩ ht hs hd
  have h3 : P170.TwoSided (x.1, x.2.2.1, false) ∨ P170.TwoSided (x.1, x.2.2.1, true) := by
    obtain ⟨s, Γ, L, b⟩ := x
    cases b
    · exact Or.inl ht
    · exact Or.inr ht
  obtain ⟨a1, a2, a3⟩ := P192.two_sided_facts h3
  exact ⟨hs, hi ▸ hs.1 i, a1, a2, a3, hd⟩

/-- The third mark is off the marked loop. -/
theorem third_off {x : DecoratedPalmPoint} (h : PalmGood x) : ∀ᵐ p ∂P782.palmMarks x, p 2 ∉ x.2.2.1.trace :=
  (P705.marks_avoid (a := x.1) h.null).mono fun _ hp => hp.2

/-- The new flag runs through both values when the old one does. -/
theorem flag_swap {L : Loop} (hs : L.IsSimple) (hi : (OnePoint.infty : Sphere) ∉ L.trace) {z : Sphere} (hz : z ∉ L.trace)
    (F : Bool → ℝ≥0∞) : ∫⁻ b, F (decide (z ∈ sideDomain L b)) ∂fairSide = ∫⁻ b, F b ∂fairSide := by
  have h2 := P495.sideDomains_twoSides hs hi
  have hu : z ∈ sideDomain L false ∪ sideDomain L true := h2.union ▸ hz
  rw [P170.fairSide_lintegral, P170.fairSide_lintegral]
  rcases hu with h | h
  · have h' : z ∉ sideDomain L true := fun k => h2.disj.le_bot ⟨h, k⟩
    simp [h, h', add_comm]
  · have h' : z ∉ sideDomain L false := fun k => h2.disj.le_bot ⟨k, h⟩
    simp [h, h']

/-- The counted loops with a fair flag. -/
def countInt (f : DecoratedPalmPoint → ℝ≥0∞) (y : ST2.State × LoopCollection) : ℝ≥0∞ :=
  ∫⁻ L, ∫⁻ b, f (y.1, y.2, L, b) ∂fairSide ∂loopCounting y.2

theorem countInt_measurable {f : DecoratedPalmPoint → ℝ≥0∞} (hf : Measurable f) : Measurable (countInt f) := by
  have h1 : Measurable fun q : (ST2.State × LoopCollection) × Loop => ∫⁻ b, f (q.1.1, q.1.2, q.2, b) ∂fairSide := by
    simp_rw [P170.fairSide_lintegral]
    fun_prop
  exact h1.lintegral_kernel_prod_right' (κ := P170.countingKernel.comap Prod.snd measurable_snd)

theorem countInt_map {f : DecoratedPalmPoint → ℝ≥0∞} (hf : Measurable f) (s : ST2.State) (Γ : LoopCollection)
    (g : Sphere ≃ₜ Sphere) : countInt f (s, mapCollection g Γ) =
      ∫⁻ L, ∫⁻ b, f (s, mapCollection g Γ, L.map g, b) ∂fairSide ∂loopCounting Γ := by
  have hL' : Continuous (fun L : Loop => L.map g) := (P12.Curve.map_uniformContinuous (X := ST3.LoopCircle) g).continuous
  have hL : Measurable (fun L : Loop => L.map g) := hL'.measurable
  have hG : Measurable fun L : Loop => ∫⁻ b, f (s, mapCollection g Γ, L, b) ∂fairSide := by
    simp_rw [P170.fairSide_lintegral]
    fun_prop
  unfold countInt
  rw [P170.count_sum hG, P170.count_sum (g := fun L : Loop => ∫⁻ b, f (s, mapCollection g Γ, L.map g, b) ∂fairSide) (hG.comp hL)]
  obtain ⟨e, he⟩ := ST3.mapCollection_spec g Γ
  rw [← e.tsum_eq]
  exact tsum_congr fun i => by rw [he]

/-- **New marks preserve the Palm measure.** -/
theorem palm_refresh (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) :
    criticalDecoratedPalm.bind P623.palmRefresh = criticalDecoratedPalm := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hG := countInt_measurable hf
  have hm : Measurable fun q : DecoratedPalmPoint × Marks => f (P623.movedPalm q.1 q.2) := hf.comp P782.measurable_movedPalm
  -- after the exchange of the flag nothing depends on the old flag
  let Q : DecoratedPalmPoint → ℝ≥0∞ := fun x => ∫⁻ p, f (P623.movedPalm x p) ∂P782.palmMarks x
  have hQ : Measurable Q := hm.lintegral_kernel_prod_right'
  have e1 : ∫⁻ x, f x ∂criticalDecoratedPalm.bind P623.palmRefresh = ∫⁻ x, Q x ∂criticalDecoratedPalm := by
    rw [Measure.lintegral_bind P782.measurable_palmRefresh.aemeasurable hf.aemeasurable]
    exact lintegral_congr fun x => lintegral_map hf (P782.measurable_movedPalm.comp measurable_prodMk_left)
  let R : DecoratedPalmPoint × Marks → ℝ≥0∞ := fun q => ∫⁻ b, f (ST2.resampledState q.1.1 q.2,
    mapCollection (ST2.normalizingMap q.2).symm q.1.2.1, q.1.2.2.1.map (ST2.normalizingMap q.2).symm, b) ∂fairSide
  have mv : ∀ b : Bool, Measurable fun q : DecoratedPalmPoint × Marks => ((ST2.resampledState q.1.1 q.2,
      mapCollection (ST2.normalizingMap q.2).symm q.1.2.1, q.1.2.2.1.map (ST2.normalizingMap q.2).symm, b) : DecoratedPalmPoint) := fun b => by
    have h := P782.measurable_movedPalm
    exact h.fst.prodMk (h.snd.fst.prodMk (h.snd.snd.fst.prodMk measurable_const))
  have hR : Measurable R := by
    simp only [R, P170.fairSide_lintegral]
    exact ((hf.comp (mv false)).const_mul _).add ((hf.comp (mv true)).const_mul _)
  have good := palm_good hC h9
  have e2 : ∫⁻ x, Q x ∂criticalDecoratedPalm = ∫⁻ x, ∫⁻ p, R (x, p) ∂P782.palmMarks x ∂criticalDecoratedPalm := by
    have hR' : Measurable fun x => ∫⁻ p, R (x, p) ∂P782.palmMarks x := hR.lintegral_kernel_prod_right'
    let T : ST2.State × LoopCollection → Loop → Prop := fun y L => L.IsSimple ∧ (OnePoint.infty : Sphere) ∉ L.trace ∧
      ∀ᵐ p ∂P783.marksK y.1, ST2.DistinctMarks p ∧ p 2 ∉ L.trace
    have good' : ∀ᵐ y ∂(ST2.Pcrit : Measure ST2.State).prod (cle4Law : Measure LoopCollection), ∀ᵐ L ∂loopCounting y.2, T y L := by
      filter_upwards [Measure.ae_ae_of_ae_bind P170.decorated_measurable.aemeasurable good] with y hy
      have hw : Measurable (fun w : Loop × Bool => ((y.1, y.2, w.1, w.2) : DecoratedPalmPoint)) := by fun_prop
      filter_upwards [Measure.ae_ae_of_ae_prod (ae_of_ae_map hw.aemeasurable hy)] with L hL
      obtain ⟨b, hb⟩ := hL.exists
      exact ⟨hb.simple, hb.planar, hb.distinct.and (third_off hb)⟩
    rw [criticalDecoratedPalm, P170.decorated_lintegral _ _ hQ, P170.decorated_lintegral _ _ hR']
    refine lintegral_congr_ae ((Measure.ae_ae_of_ae_prod good').mono fun s hs => lintegral_congr_ae (hs.mono fun Γ hΓ =>
      lintegral_congr_ae (hΓ.mono fun L hL => ?_)))
    obtain ⟨a1, a2, a3⟩ := hL
    have k1 : Measurable fun q : Bool × Marks => f (P623.movedPalm (s, Γ, L, q.1) q.2) :=
      hm.comp ((by fun_prop : Measurable fun q : Bool × Marks => ((s, Γ, L, q.1) : DecoratedPalmPoint)).prodMk measurable_snd)
    change ∫⁻ b, ∫⁻ p, f (P623.movedPalm (s, Γ, L, b) p) ∂P783.marksK s ∂fairSide =
      ∫⁻ b, ∫⁻ p, R ((s, Γ, L, b), p) ∂P783.marksK s ∂fairSide
    have hp : (fairSide : Measure Bool) univ = 1 := by simpa [fairSide] using ENNReal.add_halves (1 : ℝ≥0∞)
    have k2 : ∀ b, ∫⁻ p, R ((s, Γ, L, b), p) ∂P783.marksK s = ∫⁻ p, R ((s, Γ, L, false), p) ∂P783.marksK s := fun b => rfl
    simp_rw [k2]
    rw [lintegral_const, hp, mul_one, lintegral_lintegral_swap k1.aemeasurable]
    refine lintegral_congr_ae (a3.mono fun p hp => ?_)
    have h2 : ST2.normalizingMap p OnePoint.infty = p 2 := (ST2.normalizingMap_spec hp.1).2 2
    exact flag_swap a1 a2 (z := ST2.normalizingMap p OnePoint.infty) (h2 ▸ hp.2) (fun b => f (ST2.resampledState s p,
      mapCollection (ST2.normalizingMap p).symm Γ, L.map (ST2.normalizingMap p).symm, b))
  have e3 : ∫⁻ x, ∫⁻ p, R (x, p) ∂P782.palmMarks x ∂criticalDecoratedPalm =
      ∫⁻ y, countInt f (P513.normalized y) ∂S09.sphereSamplingLaw := by
    have hR' : Measurable fun x => ∫⁻ p, R (x, p) ∂P782.palmMarks x := hR.lintegral_kernel_prod_right'
    have hN : Measurable fun y => countInt f (P513.normalized y) := hG.comp P513.measurable_normalized
    have k4 : Measurable fun x : ST2.State × LoopCollection => ∫⁻ y, countInt f (P513.normalized y)
        ∂(ST2.threeAreaMarks (x.1.2 : Measure ST3.Sphere)).map (fun p => (x, p)) :=
      (Measure.measurable_lintegral hN).comp P189.sampling_measurable
    rw [criticalDecoratedPalm, P170.decorated_lintegral _ _ hR', S09.sphereSamplingLaw,
      Measure.lintegral_bind P189.sampling_measurable.aemeasurable hN.aemeasurable, lintegral_prod _ k4.aemeasurable]
    refine lintegral_congr fun s => lintegral_congr fun Γ => ?_
    have hp : (fairSide : Measure Bool) univ = 1 := by simpa [fairSide] using ENNReal.add_halves (1 : ℝ≥0∞)
    have k2 : ∀ L b, ∫⁻ p, R ((s, Γ, L, b), p) ∂P782.palmMarks (s, Γ, L, b) = ∫⁻ p, R ((s, Γ, L, false), p) ∂P783.marksK s :=
      fun L b => rfl
    simp_rw [k2, lintegral_const, hp, mul_one]
    have k5 : Measurable fun q : Loop × Marks => R ((s, Γ, q.1, false), q.2) :=
      hR.comp ((by fun_prop : Measurable fun q : Loop × Marks => ((s, Γ, q.1, false) : DecoratedPalmPoint)).prodMk measurable_snd)
    rw [lintegral_map hN measurable_prodMk_left, lintegral_lintegral_swap k5.aemeasurable]
    exact lintegral_congr fun p => (countInt_map hf (ST2.resampledState s p) Γ (ST2.normalizingMap p).symm).symm
  rw [e1, e2, e3, ← lintegral_map hG P513.measurable_normalized, P513.normalized_law hC, lintegral_prod _ hG.aemeasurable,
    criticalDecoratedPalm, P170.decorated_lintegral _ _ hf]
  rfl

end CriticalFK.P1699
#print axioms CriticalFK.P1699.palm_refresh
