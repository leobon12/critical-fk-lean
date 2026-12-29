import CriticalFK.S04Statements6
import CriticalFK.P11PoleCharts
import MoT.Sk03Bridge

/-! P88, part A: the measure in a collar chart is the measure of the image set;
L4.5 on a common boundary collar, below criticality and at criticality. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical

namespace CriticalFK.P88
open S04

variable {U V : Window} {I J : Set ℝ}

theorem collar_inv_edge (c : Collar U V I J) {x : ℝ} (hx : x ∈ I) : (c.inv (c.edge x : ℂ)).re = x := by
  have hm : (x : ℂ) ∈ c.extension := c.extension_contains (Or.inr ⟨x, hx, rfl⟩)
  rw [← c.edge_values x hx, c.inverse _ hm, Complex.ofReal_re]

theorem collar_inv_cont (c : Collar U V I J) : ContinuousOn (fun y : ℝ => (c.inv (y : ℂ)).re) (c.edge '' I) := by
  refine Complex.continuous_re.comp_continuousOn (c.inverse_analytic.continuousOn.comp
    Complex.continuous_ofReal.continuousOn ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, c.extension_contains (Or.inr ⟨x, hx, rfl⟩), c.edge_values x hx⟩

theorem collar_edge_cont (hJ : FlatEdge U J) (c : Collar U V I J) : ContinuousOn c.edge I ∧ InjOn c.edge I :=
  ⟨MoT.S03A4.edge_cont hJ c.edge_chart, MoT.S03A4.edge_inj hJ c.edge_chart⟩

theorem collar_image_meas (hJ : FlatEdge U J) (c : Collar U V I J) {B : Set ℝ} (hB : MeasurableSet B)
    (hBI : B ⊆ I) : MeasurableSet (c.edge '' B) := by
  obtain ⟨h1, h2⟩ := collar_edge_cont hJ c
  exact hB.image_of_continuousOn_injOn (h1.mono hBI) (h2.mono hBI)

/-- The pulled back measure of a set is the measure of its image. -/
theorem boundaryPull_apply (hJ : FlatEdge U J) (c : Collar U V I J) (ν : Measure ℝ) {B : Set ℝ}
    (hB : MeasurableSet B) (hBI : B ⊆ I) : boundaryPull c ν B = ν (c.edge '' B) := by
  have hI : MeasurableSet I := c.edge_chart.2.1.1.measurableSet
  have hE : MeasurableSet (c.edge '' I) := collar_image_meas hJ c hI subset_rfl
  have hm : AEMeasurable (fun y : ℝ => (c.inv (y : ℂ)).re) (ν.restrict (c.edge '' I)) :=
    (collar_inv_cont c).aemeasurable hE
  unfold boundaryPull
  rw [Measure.restrict_apply hB, inter_eq_self_of_subset_left hBI, Measure.map_apply_of_aemeasurable hm hB,
    Measure.restrict_apply' hE]
  congr 1
  ext y
  constructor
  · rintro ⟨h1, x, hx, rfl⟩
    rw [mem_preimage, collar_inv_edge c hx] at h1
    exact ⟨x, h1, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨?_, x, hBI hx, rfl⟩
    rw [mem_preimage, collar_inv_edge c (hBI hx)]
    exact hx

theorem boundaryPull_off (c : Collar U V I J) (ν : Measure ℝ) : boundaryPull c ν Iᶜ = 0 := by
  unfold boundaryPull
  rw [Measure.restrict_apply c.edge_chart.2.1.1.measurableSet.compl]
  simp

theorem boundaryPull_smul (hJ : FlatEdge U J) (c : Collar U V I J) (a : ℝ≥0∞) (ν : Measure ℝ) :
    boundaryPull c (a • ν) = a • boundaryPull c ν := by
  have hI : MeasurableSet I := c.edge_chart.2.1.1.measurableSet
  have hm : AEMeasurable (fun y : ℝ => (c.inv (y : ℂ)).re) (ν.restrict (c.edge '' I)) :=
    (collar_inv_cont c).aemeasurable (collar_image_meas hJ c hI subset_rfl)
  unfold boundaryPull
  rw [Measure.restrict_smul, Measure.map_smul _ hm, Measure.restrict_smul]

/-- Two measures on `I` which agree on the Borel parts of `I` are equal. -/
theorem eq_of_parts {X : Type*} [MeasurableSpace X] {A : Set X} (hA : MeasurableSet A) {μ ν : Measure X}
    (h1 : μ Aᶜ = 0) (h2 : ν Aᶜ = 0) (h : ∀ B ⊆ A, MeasurableSet B → μ B = ν B) : μ = ν := by
  ext B hB
  rw [← measure_inter_conull h1, ← measure_inter_conull h2]
  exact h _ inter_subset_right (hB.inter hA)

/-- **L4.5, the common boundary collar below criticality.** -/
theorem L4_5_boundary_subcritical_of : CriticalFK.S04.L4_5_boundary_subcritical := by
  intro γ hγ Ω _ P hP U V I J H K c hJ hH hK hc hLH hLK hpull
  have hγ' : γ ∈ Ioo (0:ℝ) 2 := ⟨(Real.sqrt_nonneg _).trans_lt hγ.1, hγ.2⟩
  filter_upwards [ae_of_ae_map hH.aemeasurable (MoT.Sk03.A2b_of hγ' hJ hLH), hpull] with ω hg hp
  have he : K ω = chg γ V (c ω).map (H ω) :=
    P11.pullAdd_of_relation (c ω).edge_chart.1 ((c ω).edge_chart.1.corr_cont γ) hp
  obtain ⟨-, -, h3, h4⟩ := MoT.S03A4.edge_chart hγ' hJ hg (c ω).edge_chart
  have hI : MeasurableSet I := (c ω).edge_chart.2.1.1.measurableSet
  have e : edgeLen γ I (K ω) = boundaryPull (c ω) (edgeLen γ J (H ω)) := by
    rw [he]
    refine eq_of_parts hI h3.lim.1 (boundaryPull_off _ _) fun B hB mB => ?_
    rw [h4 B hB mB, boundaryPull_apply hJ (c ω) _ mB hB]
  rw [boundaryPull_smul hJ]
  unfold boundaryInitial boundaryBelow
  rw [ite_eq_right hγ.2.ne, ite_eq_right hγ.2.ne, boundaryPull_smul hJ, e]

/-- **L4.5, the common boundary collar at criticality.** -/
theorem L4_5_boundary_critical_of (h : CriticalFK.S04.U4_3_critical_covariance) :
    CriticalFK.S04.L4_5_boundary_critical := by
  intro Ω _ P hP U V I J H K c hJ hH hK hc hLH hLK hpull
  filter_upwards [(h Ω _ P hP U V I J H K c hJ hH hK hc hLH hLK hpull).1] with ω hω
  rw [boundaryPull_smul hJ, hω]

end CriticalFK.P88
