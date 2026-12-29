import CriticalFK.P1872Near
import CriticalFK.P189Borel
import CriticalFK.P206Coding
import CriticalFK.P1433

/-! P1872: state, height and auxiliary field are a Borel function of the two fields, off a null set of samples. So the reference
measure is sigma-finite, and the law of the two fields has a density which is read from the fields. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1872
open ST2 I01 S10

/-- Lebesgue measure with weight e^{2t}. -/
def heights : Measure ℝ := (volume : Measure ℝ).withDensity fun t => ENNReal.ofReal (Real.exp (2*t))

instance : SigmaFinite heights := by
  unfold heights
  exact SigmaFinite.withDensity_of_ne_top (ae_of_all _ fun _ => ENNReal.ofReal_ne_top)

/-- The samples: critical sphere, height, auxiliary field. -/
def samples : Measure Sample := ((Pcrit : Measure State).prod heights).prod auxiliaryLaw

instance : IsProbabilityMeasure auxiliaryLaw := auxiliaryLaw_spec.1

instance : SigmaFinite samples := by unfold samples; infer_instance

def toFields (x : Sample) : P567.FieldPair := (realField x.1.1 x.1.2,x.2)

theorem measurable_toFields : Measurable toFields :=
  (measurable_realField.comp measurable_fst).prodMk measurable_snd

theorem ref_eq : P567.refFields = samples.map toFields := by
  have h := Measure.map_prod_map ((Pcrit : Measure State).prod heights) auxiliaryLaw measurable_realField measurable_id
  rw [Measure.map_id] at h
  exact h

theorem state_facts (h9 : S01.P2_9) : ∀ᵐ s ∂(Pcrit : Measure State), criticalArea s.1 = (s.2 : Measure Sphere) ∧
    P569.areaOf (localField 2 s.1) univ = 1 ∧ ∀ z, P569.areaOf (localField 2 s.1) {z} = 0 := by
  obtain ⟨-, hA, -, -, hchart, -⟩ := h9
  filter_upwards [hA.equals_nu, hchart, hA.no_atoms, hA.mass_one] with s h0 h1 h2 h3
  have hpt : Measurable (pt : ℂ → ST2.Sphere) := OnePoint.continuous_coe.measurable
  have h1' : (P569.areaOf (localField 2 s.1)).map pt = (criticalArea s.1).restrict punctured := h1
  refine ⟨h0, ?_, fun z => ?_⟩
  · have h4 := congrArg (fun m : Measure ST2.Sphere => m univ) h1'
    simp only [Measure.map_apply hpt MeasurableSet.univ, preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter] at h4
    rw [h4, ← h3]
    have h5 : criticalArea s.1 marks = 0 := by
      have hf : marks.Countable := by unfold marks; exact (Set.toFinite _).countable
      rw [← biUnion_of_singleton marks]
      exact (measure_biUnion_null_iff hf).2 fun x _ => h2 x
    exact measure_congr (by rw [ae_eq_univ, ST2.punctured, compl_compl]; exact h5)
  · have h4 := congrArg (fun m : Measure ST2.Sphere => m {pt z}) h1'
    simp only [Measure.map_apply hpt (measurableSet_singleton _), Measure.restrict_apply (measurableSet_singleton _)] at h4
    have h5 : pt ⁻¹' {pt z} = ({z} : Set ℂ) := by
      ext w; simp only [mem_preimage, mem_singleton_iff]; exact OnePoint.coe_injective.eq_iff
    rw [h5] at h4
    rw [h4]
    exact measure_mono_null inter_subset_left (h2 _)

theorem area_of_state {s : State} (h1 : P569.areaOf (localField 2 s.1) univ = 1)
    (h2 : ∀ z, P569.areaOf (localField 2 s.1) {z} = 0) (t : ℝ) : P569.AreaRead (realField s t) t := by
  have he : P569.areaOf (realField s t) = ENNReal.ofReal (Real.exp (2 * t)) • P569.areaOf (localField 2 s.1) := by
    unfold P569.areaOf realField
    rw [P02.restrictField_shift_general le_top, P52.criticalChaos_shift]
  constructor
  · rw [he, Measure.smul_apply, h1, smul_eq_mul, mul_one]
  · intro z; rw [he, Measure.smul_apply, h2, smul_zero]

/-- Field and total area give state and height. -/
theorem state_injective {s s' : State} {t t' : ℝ} (h : criticalArea s.1 = (s.2 : Measure Sphere))
    (h' : criticalArea s'.1 = (s'.2 : Measure Sphere)) (a : P569.AreaRead (realField s t) t) (a' : P569.AreaRead (realField s' t') t')
    (e : realField s t = realField s' t') : s = s' ∧ t = t' := by
  have ht : t = t' := by
    have h1 := a.mass
    rw [e, a'.mass, ENNReal.ofReal_eq_ofReal_iff (Real.exp_pos _).le (Real.exp_pos _).le, Real.exp_eq_exp] at h1
    linarith
  subst ht
  have h2 : localField 2 s.1 = localField 2 s'.1 :=
    add_right_cancel (b := regular ⊤ fun _ => t) e
  have h4 := P11.localField_injective 2 h2
  have h5 : (s.2 : Measure Sphere) = (s'.2 : Measure Sphere) := h.symm.trans ((congrArg criticalArea h4).trans h')
  exact ⟨Prod.ext h4 (Subtype.ext h5), rfl⟩

theorem exists_read (h9 : S01.P2_9) : ∃ read : P567.FieldPair → Sample, Measurable read ∧ ∀ᵐ x ∂samples, read (toFields x) = x := by
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 (state_facts h9))
  have good {s : State} (hs : s ∉ N) : criticalArea s.1 = (s.2 : Measure Sphere) ∧
      P569.areaOf (localField 2 s.1) univ = 1 ∧ ∀ z, P569.areaOf (localField 2 s.1) {z} = 0 := by
    by_contra hc; exact hs (hN hc)
  let S : Set Sample := {x | x.1.1 ∉ N}
  have hS : MeasurableSet S := (measurable_fst.fst hNm).compl
  let := P189.state_standard
  let := P206.auxiliary_standardBorel
  let : Fact (points (⊤ : Window)).Nonempty := ⟨⟨0, trivial⟩⟩
  let : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn _
  let : StandardBorelSpace S := hS.standardBorel
  let g : S → P567.FieldPair := fun x => toFields x.1
  have hg : Measurable g := measurable_toFields.comp measurable_subtype_coe
  have hi : Function.Injective g := by
    rintro ⟨⟨⟨s, t⟩, J⟩, hs⟩ ⟨⟨⟨s', t'⟩, J'⟩, hs'⟩ e
    have hs : s ∉ N := hs
    have hs' : s' ∉ N := hs'
    have e1 : realField s t = realField s' t' := congrArg Prod.fst e
    have e2 : J = J' := congrArg Prod.snd e
    obtain ⟨a1, a2, a3⟩ := good hs
    obtain ⟨b1, b2, b3⟩ := good hs'
    obtain ⟨rfl, rfl⟩ := state_injective a1 b1 (area_of_state a2 a3 t) (area_of_state b2 b3 t') e1
    subst e2; rfl
  have hne : Nonempty Sample := by
    have : Nonempty State := (Pcrit : Measure State).nonempty_of_neZero
    exact ⟨((Classical.arbitrary State,0),reduceField commonPeriod 0)⟩
  obtain ⟨read, hr, he⟩ := (hg.measurableEmbedding hi).exists_measurable_extend measurable_subtype_coe (fun _ => hne)
  refine ⟨read, hr, ?_⟩
  have h1 : ∀ᵐ x ∂samples, x.1.1 ∉ N :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae (measure_eq_zero_iff_ae_notMem.1 hN0))
  exact h1.mono fun x hx => congrFun he ⟨x, hx⟩

theorem ref_sigmaFinite (h9 : S01.P2_9) : SigmaFinite P567.refFields := by
  obtain ⟨read, hr, he⟩ := exists_read h9
  have h : P567.refFields.map read = samples := by
    rw [ref_eq, Measure.map_map hr measurable_toFields]
    exact (Measure.map_congr he).trans Measure.map_id
  exact SigmaFinite.of_map _ hr.aemeasurable (by rw [h]; infer_instance)

/-- A smooth shift with compact support keeps the null sets of the reference measure. -/
theorem ref_shift {f : ℂ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) :
    P567.refFields.map (S16.changedFields f) ≪ P567.refFields := by
  have hr : Measurable fun p : State × ℝ => shift (localField 2 p.1.1) p.2 := measurable_realField
  have h1 : heights ≪ gaussianReal 0 1 := (withDensity_absolutelyContinuous _ _).trans (gaussianReal_absolutelyContinuous' _ one_ne_zero)
  have h2 : gaussianReal 0 1 ≪ heights := by
    refine (gaussianReal_absolutelyContinuous _ one_ne_zero).trans (withDensity_absolutelyContinuous' (by fun_prop) ?_)
    exact ae_of_all _ fun t => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have a1 := (Measure.AbsolutelyContinuous.rfl (μ := (Pcrit : Measure State))).prod h1 |>.map hr
  have a2 := (Measure.AbsolutelyContinuous.rfl (μ := (Pcrit : Measure State))).prod h2 |>.map hr
  have hadd : Measurable fun h : PlaneField => h + regular ⊤ f := Lib.N25_2.measurable_add_fld _
  have h3 := ((a1.map hadd).trans (P1433.Gap2_of f hf hc)).trans a2
  have h4 := h3.prod (Measure.AbsolutelyContinuous.rfl (μ := auxiliaryLaw))
  have e : P567.refFields.map (S16.changedFields f) =
      ((((Pcrit : Measure State).prod heights).map fun p => shift (localField 2 p.1.1) p.2).map fun h => h + regular ⊤ f).prod auxiliaryLaw := by
    have h5 := Measure.map_prod_map (((Pcrit : Measure State).prod heights).map fun p => shift (localField 2 p.1.1) p.2) auxiliaryLaw
      hadd measurable_id
    rw [Measure.map_id] at h5
    exact h5.symm
  rw [e]
  exact h4

end CriticalFK.P1872
