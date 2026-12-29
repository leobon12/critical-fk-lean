import CriticalFK.P355Local
import CriticalFK.P355Slab
import CriticalFK.P355Shift
import CriticalFK.P355Max

/-! P355: `S16.FullShiftAssembly`, without hypotheses, and the three theorems of the task. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P355

theorem dirichlet_neg {U : Window} {f : ℂ → ℝ} (hf : S16.DirichletShift U f) : S16.DirichletShift U fun z => -f z := by
  obtain ⟨h1, h2, h3, g, hg, hlim, hE, hc⟩ := hf
  refine ⟨h1.neg, h2.neg, fun z hz => h3 fun h => hz (by simp [h]), fun n z => -g n z, fun n => smooth_neg (hg n), ?_, ?_, ?_⟩
  · refine hlim.congr fun n => integral_congr_ae (ae_of_all _ fun z => ?_)
    have e : -g n z - -f z = -(g n z - f z) := by ring
    simp only [e, abs_neg]
  · simpa only [energy_neg] using hE
  · intro ε hε
    filter_upwards [hc ε hε] with n hn
    filter_upwards [hn] with k hk
    have e : (fun z => -g n z - -g k z) = fun z => -(g n z - g k z) := by funext z; ring
    rw [e, energy_neg]; exact hk

theorem add_neg_shift {f : ℂ → ℝ} (hf : MemLp f 2 volume) (h : S01.CylinderField) :
    S16.addCylinder f (S16.addCylinder (fun z => -f z) h) = h := by
  refine MoT.S03S2.fext fun φ => ?_
  rw [add_eval (loc_L2 hf _), add_eval (f := fun z => -f z) (loc_L2 hf.neg _)]
  simp only [neg_mul, integral_neg]; ring

/-- The shift keeps the null sets of the maximum sampler. -/
theorem max_shift {height position : Measure ℝ} [IsProbabilityMeasure height] [IsProbabilityMeasure position]
    (hh : S14.SameFieldClass height volume) (hp : S14.SameFieldClass position volume) {U : Window} {f : ℂ → ℝ}
    (h1 : IsCompact (closure (points U))) (h2 : closure (points U) ⊆ points deletedPlane) (hf : S16.DirichletShift U f) :
    (S16.maximumSampler height position).map (S16.addCylinder f) ≪ S16.maximumSampler height position := by
  obtain ⟨m, hm, hU⟩ := exists_slab h1 h2
  refine max_ac hh hp hm (measurable_shift f) fun K => ?_
  obtain ⟨p1, -⟩ := P35.endpoint_class K
  exact slab_shift_ac hm (ends_below K) (by rw [P354.points_slab]; exact hU) hf

/-- **Full-field stability under Cameron–Martin shifts**, without hypotheses. -/
theorem FullShiftAssembly_of : S16.FullShiftAssembly := by
  intro G _ gauge _ height position _ _ hh hp P U f hP h1 h2 hf
  have pM := prob_max height position
  have one : ∀ {k : ℂ → ℝ}, S16.DirichletShift U k → P.map (fun x => (S16.addCylinder k x.1, x.2)) ≪ P := fun {k} hk => by
    have mk : Measurable fun x : S01.CylinderField × S10.AuxiliaryField × G => (S16.addCylinder k x.1, x.2) :=
      (measurable_shift k).prodMap measurable_id
    refine (hP.1.map mk).trans (Measure.AbsolutelyContinuous.trans ?_ hP.2)
    have e : ((S16.maximumSampler height position).prod (S10.auxiliaryLaw.prod gauge)).map (fun x => (S16.addCylinder k x.1, x.2)) =
        ((S16.maximumSampler height position).map (S16.addCylinder k)).prod (S10.auxiliaryLaw.prod gauge) := by
      have := Measure.map_prod_map (S16.maximumSampler height position) (S10.auxiliaryLaw.prod gauge) (measurable_shift k) measurable_id
      rw [Measure.map_id] at this
      exact this.symm
    rw [e]
    exact (max_shift hh hp h1 h2 hk).prod Measure.AbsolutelyContinuous.rfl
  refine ⟨one hf, ?_⟩
  have m1 : Measurable fun x : S01.CylinderField × S10.AuxiliaryField × G => (S16.addCylinder f x.1, x.2) :=
    (measurable_shift f).prodMap measurable_id
  have m2 : Measurable fun x : S01.CylinderField × S10.AuxiliaryField × G => (S16.addCylinder (fun z => -f z) x.1, x.2) :=
    (measurable_shift _).prodMap measurable_id
  have h3 := (one (dirichlet_neg hf)).map m1
  rw [Measure.map_map m1 m2] at h3
  have e : ((fun x : S01.CylinderField × S10.AuxiliaryField × G => (S16.addCylinder f x.1, x.2)) ∘
      fun x => (S16.addCylinder (fun z => -f z) x.1, x.2)) = id := by
    funext x
    exact Prod.ext (add_neg_shift hf.2.1 x.1) rfl
  rwa [e, Measure.map_id] at h3

end CriticalFK.P355

#print axioms CriticalFK.P355.U8_9c_of
#print axioms CriticalFK.P355.FullShiftAssembly_of
#print axioms CriticalFK.P355.U8_8a_of
