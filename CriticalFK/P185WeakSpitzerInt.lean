import CriticalFK.P185WeakSpitzerReal

/-! The integer form `S09.WeakSpitzer` from the real form. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal MeasureTheory
namespace CriticalFK.P185

/-- The increment law `p` on the real line. -/
def realLaw (p : PMF ℤ) : Measure ℝ := p.toMeasure.map (fun x : ℤ => (x : ℝ))

lemma measurable_castZ : Measurable (fun x : ℤ => (x : ℝ)) := measurable_of_countable _

instance (p : PMF ℤ) : IsProbabilityMeasure (realLaw p) := by
  constructor
  rw [realLaw, Measure.map_apply measurable_castZ .univ, preimage_univ, measure_univ]

lemma pi_realLaw (p : PMF ℤ) (n : ℕ) :
    (Measure.pi fun _ : Fin n => realLaw p) =
      (F05.wordMeasure p n).map (fun w i => (w i : ℝ)) := by
  have (_ : Fin n) : SigmaFinite (p.toMeasure.map (fun x : ℤ => (x : ℝ))) :=
    inferInstanceAs (SigmaFinite (realLaw p))
  exact (Measure.pi_map_pi (μ := fun _ : Fin n => p.toMeasure)
    (f := fun _ (x : ℤ) => (x : ℝ)) fun _ => measurable_castZ.aemeasurable).symm

lemma walkLaw_real (p : PMF ℤ) (n : ℕ) :
    (F05.walkLaw p n).toMeasure.map (fun x : ℤ => (x : ℝ)) = killed (realLaw p) univ n := by
  induction n with
  | zero =>
    rw [F05.walkLaw, PMF.toMeasure_pure, Measure.map_dirac' measurable_castZ]
    simp [killed]
  | succ n ih =>
    ext E hE
    have hA : Measurable fun x : ℝ × ℝ => x.1 + x.2 := by fun_prop
    rw [killed, Measure.restrict_univ, ← ih, Measure.conv, Measure.map_apply hA hE,
      Measure.prod_apply (hA hE),
      lintegral_map (measurable_measure_prodMk_left (hA hE)) measurable_castZ,
      lintegral_countable', Measure.map_apply measurable_castZ hE, F05.walkLaw,
      PMF.toMeasure_bind_apply _ _ _ (measurable_castZ hE)]
    refine tsum_congr fun a => ?_
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a), mul_comm]
    congr 1
    rw [PMF.toMeasure_map_apply _ _ _ (measurable_of_countable _) (measurable_castZ hE),
      realLaw, Measure.map_apply measurable_castZ (measurable_prodMk_left (hA hE))]
    congr 1
    ext y
    simp

/-- The integer weak Spitzer identity, without any hypothesis. -/
theorem WeakSpitzer_of : CriticalFK.S09.WeakSpitzer := by
  intro p z hz hz1
  have h := WeakSpitzerReal_of (realLaw p) z hz hz1
  refine Eq.trans (tsum_congr fun n => ?_) (h.trans (congrArg _ (tsum_congr fun k => ?_)))
  · congr 2
    rw [pi_realLaw]
    refine Eq.trans ?_ (Measure.map_apply (measurable_of_countable _)
      (measurableSet_stay measurableSet_Ici n)).symm
    congr 1
    ext w
    refine forall₂_congr fun k _ => ?_
    have e : psum (fun i => (w i : ℝ)) k = ((F05.wordPrefix w k : ℤ) : ℝ) := by
      unfold psum F05.wordPrefix
      rw [Finset.sum_filter]; push_cast; rfl
    change _ ↔ 0 ≤ psum (fun i => (w i : ℝ)) k
    rw [e]; exact Int.cast_nonneg_iff.symm
  · congr 1
    have h1 := end_mass (realLaw p) (k + 1)
    rw [← walkLaw_real, measureReal_def, measureReal_def,
      Measure.map_apply measurable_castZ measurableSet_Ici] at h1
    refine h1.symm.trans ?_
    congr 2
    ext x
    simp

end CriticalFK.P185
