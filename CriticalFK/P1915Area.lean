import CriticalFK.P1915Pair
import CriticalFK.P1872Read
import CriticalFK.P1627Sphere
import CriticalFK.P54Support

/-! P1915: the kernel of the marks: two independent points of the normalized area of the real field. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1915
open I01 S10 ST2

/-- The normalized area of a field; a point mass if the area is zero or infinite. -/
def nrm (h : PlaneField) : Measure ℂ :=
  if P569.areaOf h univ ≠ 0 ∧ P569.areaOf h univ ≠ ∞ then (P569.areaOf h univ)⁻¹ • P569.areaOf h else Measure.dirac 0

theorem areaOf_measurable : Measurable P569.areaOf :=
  (P52.criticalChaos_measurable P1627.l22 _).comp (Lib.N2_3R.measurable_restrictField le_top)

theorem nrm_measurable : Measurable nrm := by
  have h1 : Measurable fun h => P569.areaOf h univ := (Measure.measurable_coe MeasurableSet.univ).comp areaOf_measurable
  have hs : MeasurableSet {h : PlaneField | P569.areaOf h univ ≠ 0 ∧ P569.areaOf h univ ≠ ∞} :=
    ((h1 (measurableSet_singleton 0)).compl).inter ((h1 (measurableSet_singleton ∞)).compl)
  refine Measurable.ite hs (Measure.measurable_of_measurable_coe _ fun A hA => ?_) measurable_const
  simp only [Measure.smul_apply, smul_eq_mul]
  exact h1.inv.mul ((Measure.measurable_coe hA).comp areaOf_measurable)

theorem nrm_prob (h : PlaneField) : IsProbabilityMeasure (nrm h) := by
  unfold nrm
  split_ifs with hc
  · exact ⟨by rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hc.1 hc.2]⟩
  · infer_instance

def nrmK : Kernel P567.FieldPair ℂ := ⟨fun F => nrm F.1, nrm_measurable.comp measurable_fst⟩
instance : IsMarkovKernel nrmK := ⟨fun F => nrm_prob F.1⟩

/-- Two points of the normalized area. -/
def markKernel : Kernel P567.FieldPair (ℂ × ℂ) := nrmK ×ₖ nrmK
instance : IsMarkovKernel markKernel := by unfold markKernel; infer_instance
theorem markKernel_apply (F : P567.FieldPair) : markKernel F = (nrm F.1).prod (nrm F.1) := Kernel.prod_apply _ _ _

/-- The area of a state in the plane is its area on the sphere; it has no atoms and charges every open set. -/
structure GoodState (s : State) : Prop where
  area : (P569.areaOf (localField 2 s.1)).map pt = (s.2 : Measure Sphere)
  atoms : ∀ z, P569.areaOf (localField 2 s.1) {z} = 0
  full : ∀ U : Set Sphere, IsOpen U → U.Nonempty → 0 < (s.2 : Measure Sphere) U

theorem state_good (h9 : S01.P2_9) : ∀ᵐ s ∂(Pcrit : Measure State), GoodState s := by
  filter_upwards [P1872.state_facts h9, P1627.ar_eq, P54.critical_full_support_of P266.limit_law.1 P1627.l22] with s h1 h2 h3
  exact ⟨h2, h1.2.2, h3⟩

theorem nrm_field {s : State} (h : GoodState s) (t : ℝ) : nrm (P1872.realField s t) = P569.areaOf (localField 2 s.1) := by
  have h1 : P569.areaOf (localField 2 s.1) univ = 1 := by
    have h2 : (P569.areaOf (localField 2 s.1)).map pt univ = 1 := by rw [h.area]; exact s.2.2.measure_univ
    rwa [Measure.map_apply P49.measurable_pt MeasurableSet.univ, preimage_univ] at h2
  have he : P569.areaOf (P1872.realField s t) = ENNReal.ofReal (Real.exp (2 * t)) • P569.areaOf (localField 2 s.1) := by
    unfold P569.areaOf P1872.realField
    rw [P02.restrictField_shift_general le_top, P52.criticalChaos_shift]
  have h0 : ENNReal.ofReal (Real.exp (2 * t)) ≠ 0 := by simpa using Real.exp_pos _
  have hm : P569.areaOf (P1872.realField s t) univ = ENNReal.ofReal (Real.exp (2 * t)) := by
    rw [he, Measure.smul_apply, h1, smul_eq_mul, mul_one]
  rw [nrm, ite_eq_left (by rw [hm]; exact ⟨h0, ENNReal.ofReal_ne_top⟩), hm, he, smul_smul,
    ENNReal.inv_mul_cancel h0 ENNReal.ofReal_ne_top, one_smul]

/-- The kernel charges the outside of every disk. -/
theorem nrm_pos {s : State} (h : GoodState s) (t R : ℝ) :
    0 < (nrm (P1872.realField s t)).prod (nrm (P1872.realField s t)) {y : ℂ × ℂ | y.1 ≠ y.2 ∧ R < ‖y.1‖ ∧ R < ‖y.2‖} := by
  have := nrm_prob (P1872.realField s t)
  set μ := nrm (P1872.realField s t) with hμ
  have e : μ = P569.areaOf (localField 2 s.1) := nrm_field h t
  have hO : IsOpen {y : ℂ | R < ‖y‖} := isOpen_lt continuous_const continuous_norm
  have p1 : 0 < μ {y | R < ‖y‖} := by
    have h1 := h.full (pt '' {y | R < ‖y‖}) (OnePoint.isOpenMap_coe _ hO) (by
      obtain ⟨y, hy⟩ := NormedSpace.exists_lt_norm ℝ ℂ R
      exact ⟨_, y, hy, rfl⟩)
    have hs : MeasurableSet (pt '' {y | R < ‖y‖}) := (OnePoint.isOpenMap_coe _ hO : IsOpen (pt '' {y | R < ‖y‖})).measurableSet
    have h2 : pt ⁻¹' (pt '' {y | R < ‖y‖}) = {y | R < ‖y‖} := preimage_image_eq _ OnePoint.coe_injective
    rwa [← h.area, Measure.map_apply P49.measurable_pt hs, h2, ← e] at h1
  have p2 : μ.prod μ ({y | R < ‖y‖} ×ˢ {y | R < ‖y‖}) ≠ 0 := by
    rw [Measure.prod_prod]; exact (ENNReal.mul_pos p1.ne' p1.ne').ne'
  have hd : MeasurableSet {y : ℂ × ℂ | y.1 = y.2} := measurableSet_eq_fun measurable_fst measurable_snd
  have p3 : μ.prod μ {y : ℂ × ℂ | y.1 = y.2} = 0 := by
    rw [Measure.prod_apply hd, lintegral_eq_zero_iff (measurable_measure_prodMk_left hd)]
    refine Eventually.of_forall fun x => ?_
    have : Prod.mk x ⁻¹' {y : ℂ × ℂ | y.1 = y.2} = {x} := by ext y; simp [eq_comm]
    change μ _ = 0
    rw [this, e]; exact h.atoms x
  refine pos_iff_ne_zero.2 fun h0 => p2 (measure_mono_null (t := {y : ℂ × ℂ | y.1 ≠ y.2 ∧ R < ‖y.1‖ ∧ R < ‖y.2‖} ∪ {y | y.1 = y.2})
    (fun y hy => ?_) (measure_union_null h0 p3))
  by_cases hc : y.1 = y.2
  · exact Or.inr hc
  · exact Or.inl ⟨hc, hy⟩

/-- **Two area points of a state, in the chart of the marks m**: two points of the normalized area of its field in this chart. -/
theorem coords_law {s : State} {m : Mk} (h : GoodState (resampledState s m)) (t : ℝ) :
    (two s).map (coords m) = (nrm (P1872.realField (resampledState s m) t)).prod (nrm (P1872.realField (resampledState s m) t)) := by
  have hf : Measurable fun z => toC (S16.prescribedNormalization m z) :=
    toC_measurable.comp (S16.prescribedNormalization m).continuous.measurable
  have h1 : (s.2 : Measure Sphere).map (fun z => toC (S16.prescribedNormalization m z)) = nrm (P1872.realField (resampledState s m) t) := by
    have h2 : (s.2 : Measure Sphere).map (S16.prescribedNormalization m) = ((resampledState s m).2 : Measure Sphere) := by
      have : IsProbabilityMeasure ((s.2 : Measure Sphere).map (S16.prescribedNormalization m)) :=
        (Measure.isProbabilityMeasure_map_iff (S16.prescribedNormalization m).continuous.measurable.aemeasurable).2 s.2.2
      exact (P48.probabilityVersion_coe _).symm
    have h3 : (fun z => toC (S16.prescribedNormalization m z)) = toC ∘ S16.prescribedNormalization m := rfl
    rw [h3, ← Measure.map_map toC_measurable (S16.prescribedNormalization m).continuous.measurable, h2, ← h.area,
      Measure.map_map toC_measurable P49.measurable_pt, nrm_field h t]
    exact Measure.map_id
  have hp : IsProbabilityMeasure (s.2 : Measure Sphere) := s.2.2
  rw [two_apply, ← h1, Measure.map_prod_map _ _ hf hf]
  rfl

end CriticalFK.P1915
#print axioms CriticalFK.P1915.state_good
#print axioms CriticalFK.P1915.nrm_pos
#print axioms CriticalFK.P1915.coords_law
