import CriticalFK.P1125Moving
import CriticalFK.P1079Plan

/-! P1125: joint measurability of the record of a wall and of the full character. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P1125
open S10 P1079

theorem measurable_layer (hF : S43.U6_1a) (s : Side) (n : ℕ) : Measurable (layer s n) :=
  meas_generation hF.1 ((P206.measurable_sideWindow s).comp measurable_fst)
    ((P202.measurable_datum s).comp measurable_fst) measurable_snd n

/-- Disjointness from an open set is seen on a countable dense part. -/
theorem measurableSet_disjoint (K : Set ℂ) :
    MeasurableSet {V : Window | Disjoint K (points V)} := by
  obtain ⟨D, hDc, hDK, hKD⟩ := TopologicalSpace.exists_countable_dense_subset K
  have e : {V : Window | Disjoint K (points V)} = ⋂ z ∈ D, {V | z ∈ points V}ᶜ := by
    ext V
    simp only [mem_ofPred_eq, mem_iInter, mem_compl_iff]
    constructor
    · exact fun h z hz => disjoint_left.1 h (hDK hz)
    · intro h
      have h1 : D ⊆ (points V)ᶜ := h
      exact disjoint_left.2 fun z hz =>
        (V.isOpen.isClosed_compl.closure_subset_iff.2 h1) (hKD hz)
  rw [e]
  exact MeasurableSet.biInter hDc fun z _ => (P201.meas_mem z).compl

theorem measurable_exterior (s : Side) (φ : PlaneTest) : Measurable (exterior s φ) :=
  Measurable.ite (((P206.measurable_sideWindow s).comp measurable_fst) (measurableSet_disjoint _))
    ((LQGMetric.measurable_distOn_apply φ).comp measurable_snd) measurable_const

theorem jointPast_le (hF : S43.U6_1a) (s : Side) (n : ℕ) :
    jointPast s n ≤ (inferInstance : MeasurableSpace Joint) :=
  sup_le (sup_le measurable_fst.comap_le (iSup_le fun m => (measurable_layer hF s m).comap_le))
    (iSup_le fun φ => (measurable_exterior s φ).comap_le)

theorem measurable_character (hF : S43.U6_1a) (s : Side) (n : ℕ) (φ : PlaneTest) :
    Measurable (character s n φ) := by
  have h1 : Measurable fun y : Joint => (sideWindow y.1 s, layer s n y) :=
    ((P206.measurable_sideWindow s).comp measurable_fst).prodMk (measurable_layer hF s n)
  have h2 : StronglyMeasurable fun q : Joint × ℂ =>
      layerMean (sideWindow q.1.1 s) (layer s n q.1) q.2 * φ q.2 :=
    ((P202.measurable_layerMean.comp ((h1.comp measurable_fst).prodMk measurable_snd)).mul
      (φ.continuous.measurable.comp measurable_snd)).stronglyMeasurable
  have h3 : Measurable fun O : Window => greenCov (points O) φ φ :=
    Lib.N21_2Fin.measurable_greenCov_open (fun D => D.isOpen)
      (fun _ hK => MoT.S05M2.meas_sub hK) _ _
  have h4 : Measurable fun y : Joint =>
      greenCov (points (sideWindow y.1 s) \ (layer s n y).trace) φ φ := by
    simp only [← P202.points_offL]
    exact h3.comp (P202.measurable_offL.comp h1)
  exact P209.cont_char.measurable.comp
    ((h2.integral_prod_right (ν := volume)).measurable.prodMk h4)

theorem Gap1_of : CriticalFK.P1079.Gap1 := fun hF s n =>
  ⟨jointPast_le hF s n, measurable_character hF s n⟩

#print axioms Gap1_of

end CriticalFK.P1125
