import CriticalFK.P1699Resample
import CriticalFK.P1758Count

/-! P1816: the critical sphere with a counted loop, read from three free area marks; the colour is the side of the loop which contains
the first mark. The law does not change. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical ProbabilityTheory
namespace CriticalFK.P1816
open ST3 S08 P1699

/-- The new frame with the colour of the mark i. -/
def frameOf (i : Fin 3) (d : DecoratedPalmPoint) (p : Marks) : DecoratedPalmPoint :=
  ((P623.movedPalm d p).1, (P623.movedPalm d p).2.1, (P623.movedPalm d p).2.2.1, decide (p i ∈ sideDomain d.2.2.1 d.2.2.2))

theorem frameOf_measurable (i : Fin 3) : Measurable fun q : DecoratedPalmPoint × Marks => frameOf i q.1 q.2 := by
  have h := P782.measurable_movedPalm
  refine h.fst.prodMk (h.snd.fst.prodMk (h.snd.snd.fst.prodMk (measurable_to_bool ?_)))
  have k : Measurable fun q : DecoratedPalmPoint × Marks => (((q.1.2.2.1, q.1.2.2.2), q.2 i) : (Loop × Bool) × Sphere) := by fun_prop
  convert k P170.measurableSet_side using 1
  ext p; simp

/-- After the exchange of the flag nothing depends on the old flag. -/
theorem flag_out (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) (i : Fin 3) (hi : i = 0 ∨ i = 2) {f : DecoratedPalmPoint → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ d, ∫⁻ p, f (frameOf i d p) ∂P782.palmMarks d ∂criticalDecoratedPalm =
      ∫⁻ d, ∫⁻ p, ∫⁻ b, f ((P623.movedPalm d p).1, (P623.movedPalm d p).2.1, (P623.movedPalm d p).2.2.1, b) ∂fairSide ∂P782.palmMarks d
        ∂criticalDecoratedPalm := by
  have hm : Measurable fun q : DecoratedPalmPoint × Marks => f (frameOf i q.1 q.2) := hf.comp (frameOf_measurable i)
  let R : DecoratedPalmPoint × Marks → ℝ≥0∞ := fun q =>
    ∫⁻ b, f ((P623.movedPalm q.1 q.2).1, (P623.movedPalm q.1 q.2).2.1, (P623.movedPalm q.1 q.2).2.2.1, b) ∂fairSide
  have mv : ∀ b : Bool, Measurable fun q : DecoratedPalmPoint × Marks =>
      (((P623.movedPalm q.1 q.2).1, (P623.movedPalm q.1 q.2).2.1, (P623.movedPalm q.1 q.2).2.2.1, b) : DecoratedPalmPoint) := fun b => by
    have h := P782.measurable_movedPalm
    exact h.fst.prodMk (h.snd.fst.prodMk (h.snd.snd.fst.prodMk measurable_const))
  have hR : Measurable R := by
    simp only [R, P170.fairSide_lintegral]
    exact ((hf.comp (mv false)).const_mul _).add ((hf.comp (mv true)).const_mul _)
  have hQ : Measurable fun d => ∫⁻ p, f (frameOf i d p) ∂P782.palmMarks d := hm.lintegral_kernel_prod_right'
  have hR' : Measurable fun d => ∫⁻ p, R (d, p) ∂P782.palmMarks d := hR.lintegral_kernel_prod_right'
  have good' : ∀ᵐ y ∂(ST2.Pcrit : Measure ST2.State).prod (cle4Law : Measure LoopCollection), ∀ᵐ L ∂loopCounting y.2,
      L.IsSimple ∧ (OnePoint.infty : Sphere) ∉ L.trace ∧ ∀ᵐ p ∂P783.marksK y.1, p i ∉ L.trace := by
    filter_upwards [Measure.ae_ae_of_ae_bind P170.decorated_measurable.aemeasurable (palm_good hC h9)] with y hy
    have hw : Measurable (fun w : Loop × Bool => ((y.1, y.2, w.1, w.2) : DecoratedPalmPoint)) := by fun_prop
    filter_upwards [Measure.ae_ae_of_ae_prod (ae_of_ae_map hw.aemeasurable hy)] with L hL
    obtain ⟨b, hb⟩ := hL.exists
    refine ⟨hb.simple, hb.planar, (P705.marks_avoid (a := y.1) hb.null).mono fun p hp => ?_⟩
    rcases hi with rfl | rfl
    exacts [hp.1, hp.2]
  change _ = ∫⁻ d, ∫⁻ p, R (d, p) ∂P782.palmMarks d ∂criticalDecoratedPalm
  rw [criticalDecoratedPalm, P170.decorated_lintegral _ _ hQ, P170.decorated_lintegral _ _ hR']
  refine lintegral_congr_ae ((Measure.ae_ae_of_ae_prod good').mono fun s hs => lintegral_congr_ae (hs.mono fun Γ hΓ =>
    lintegral_congr_ae (hΓ.mono fun L hL => ?_)))
  obtain ⟨a1, a2, a3⟩ := hL
  have k1 : Measurable fun q : Bool × Marks => f (frameOf i (s, Γ, L, q.1) q.2) :=
    hm.comp ((by fun_prop : Measurable fun q : Bool × Marks => ((s, Γ, L, q.1) : DecoratedPalmPoint)).prodMk measurable_snd)
  change ∫⁻ b, ∫⁻ p, f (frameOf i (s, Γ, L, b) p) ∂P783.marksK s ∂fairSide =
    ∫⁻ b, ∫⁻ p, R ((s, Γ, L, b), p) ∂P783.marksK s ∂fairSide
  have hp : (fairSide : Measure Bool) univ = 1 := by simpa [fairSide] using ENNReal.add_halves (1 : ℝ≥0∞)
  have k2 : ∀ b, ∫⁻ p, R ((s, Γ, L, b), p) ∂P783.marksK s = ∫⁻ p, R ((s, Γ, L, false), p) ∂P783.marksK s := fun b => rfl
  simp_rw [k2]
  rw [lintegral_const, hp, mul_one, lintegral_lintegral_swap k1.aemeasurable]
  refine lintegral_congr_ae (a3.mono fun p hp => ?_)
  exact flag_swap a1 a2 (z := p i) hp (fun b => f (ST2.resampledState s p,
    mapCollection (ST2.normalizingMap p).symm Γ, L.map (ST2.normalizingMap p).symm, b))

/-- **The colour of the first mark in place of the flag.** -/
theorem colour_law (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) {f : DecoratedPalmPoint → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ d, ∫⁻ p, f (frameOf 0 d p) ∂P782.palmMarks d ∂criticalDecoratedPalm = ∫⁻ d, f d ∂criticalDecoratedPalm := by
  rw [flag_out hC h9 0 (Or.inl rfl) hf, ← flag_out hC h9 2 (Or.inr rfl) hf]
  conv_rhs => rw [← palm_refresh hC h9, Measure.lintegral_bind P782.measurable_palmRefresh.aemeasurable hf.aemeasurable]
  refine lintegral_congr_ae ((palm_good hC h9).mono fun d hd => ?_)
  refine Eq.trans ?_ (lintegral_map hf (P782.measurable_movedPalm.comp measurable_prodMk_left)).symm
  refine lintegral_congr_ae (hd.distinct.mono fun p hp => ?_)
  have h2 : ST2.normalizingMap p OnePoint.infty = p 2 := (ST2.normalizingMap_spec hp).2 2
  change f (frameOf 2 d p) = f (P623.movedPalm d p)
  congr 1
  unfold frameOf P623.movedPalm
  simp only [h2]

end CriticalFK.P1816
#print axioms CriticalFK.P1816.colour_law
