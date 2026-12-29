import CriticalFK.P495RoundCharts
import CriticalFK.P495ColoredArea
import GMCTilings.Limit.Levy

/-! P495: the measurable observations of a pair of round placements through the actual cut charts. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace CriticalFK.P495
open S48 S09 S08 ST3

theorem sourceClosedSide_other (x : FiniteMarked) {z : Source x.1}
    (hz : z ∉ sourceClosedSide x false) : z ∈ sourceClosedSide x true := by
  simp only [sourceClosedSide, Bool.false_eq_true, ↓reduceIte, Bool.true_eq,
    mem_union, mem_compl_iff, not_or] at *
  exact hz.1

theorem RoundPlacement.central_mem {x : FiniteMarked} {side : Bool}
    (p : RoundPlacement x side) {z : Source x.1}
    (hz : z ∈ P191.sourceTrace x.1 x.2.1) : z ∈ sourceClosedSide x side := by
  apply (p.closed_iff z).1
  have hr : p.place z ∈ OnePoint.some '' Metric.sphere (0 : ℂ) 1 :=
    p.rim ▸ mem_image_of_mem p.place hz
  obtain ⟨w, hw, he⟩ := hr
  exact ⟨w, Metric.sphere_subset_closedBall hw, he⟩

def roundPatch {x : FiniteMarked} (p₀ : RoundPlacement x false) (p₁ : RoundPlacement x true)
    (e : Bool → SphereClosureMap) (z : Source x.1) : Sphere :=
  if hz : z ∈ sourceClosedSide x false then p₀.chart (e false) ⟨z, hz⟩
  else p₁.chart (e true) ⟨z, sourceClosedSide_other x hz⟩

def roundColored {x : FiniteMarked} (p₀ : RoundPlacement x false) (p₁ : RoundPlacement x true)
    (e : Bool → SphereClosureMap) (z : Source x.1) : Sphere × ℝ :=
  (roundPatch p₀ p₁ e z, if z ∈ sourceClosedSide x false then 0 else 1)

theorem roundPatch_measurable {x : FiniteMarked}
    (p₀ : RoundPlacement x false) (p₁ : RoundPlacement x true) :
    Measurable (fun q : (Bool → SphereClosureMap) × Source x.1 => roundPatch p₀ p₁ q.1 q.2) := by
  let S : Set ((Bool → SphereClosureMap) × Source x.1) :=
    {q | q.2 ∈ sourceClosedSide x false}
  have hS : MeasurableSet S := p₀.sourceSide_closed.measurableSet.preimage measurable_snd
  have hm₀ : Measurable (fun q : S =>
      (q.val.1 false, (⟨q.val.2, q.property⟩ : sourceClosedSide x false))) :=
    ((measurable_pi_apply false).comp measurable_subtype_coe.fst).prodMk
      measurable_subtype_coe.snd.subtype_mk
  have h₀ : Measurable (fun q : S => p₀.chart (q.val.1 false) ⟨q.val.2, q.property⟩) :=
    p₀.chart_joint_continuous.measurable.comp hm₀
  have hm₁ : Measurable (fun q : ↥(Sᶜ) =>
      (q.val.1 true, (⟨q.val.2, sourceClosedSide_other x q.property⟩ : sourceClosedSide x true))) :=
    ((measurable_pi_apply true).comp measurable_subtype_coe.fst).prodMk
      measurable_subtype_coe.snd.subtype_mk
  have h₁ : Measurable (fun q : ↥(Sᶜ) =>
      p₁.chart (q.val.1 true) ⟨q.val.2, sourceClosedSide_other x q.property⟩) :=
    p₁.chart_joint_continuous.measurable.comp hm₁
  exact h₀.dite h₁ hS

theorem roundColored_measurable {x : FiniteMarked}
    (p₀ : RoundPlacement x false) (p₁ : RoundPlacement x true) :
    Measurable (fun q : (Bool → SphereClosureMap) × Source x.1 => roundColored p₀ p₁ q.1 q.2) :=
  (roundPatch_measurable p₀ p₁).prodMk
    (Measurable.ite (p₀.sourceSide_closed.measurableSet.preimage measurable_snd)
      measurable_const measurable_const)

def roundFlagsBound {x : FiniteMarked} {side : Bool} (p : RoundPlacement x side)
    (ε : ℝ) (e : SphereClosureMap) : Prop :=
  ∀ (t : ST1.Flag x.1.1)
    (u v : {w : ST1.Triangle | ST1.flagInclusion _ t w ∈ sourceClosedSide x side}),
    dist (p.chart e ⟨ST1.flagInclusion _ t u.val, u.property⟩)
      (p.chart e ⟨ST1.flagInclusion _ t v.val, v.property⟩) ≤ ε

theorem roundFlagsBound_closed {x : FiniteMarked} {side : Bool}
    (p : RoundPlacement x side) (ε : ℝ) : IsClosed {e | roundFlagsBound p ε e} := by
  simp only [roundFlagsBound, ofPred_forall]
  apply isClosed_iInter
  intro t
  apply isClosed_iInter
  intro u
  apply isClosed_iInter
  intro v
  apply isClosed_le _ continuous_const
  exact (p.chart_joint_continuous.comp (continuous_id.prodMk continuous_const)).dist
    (p.chart_joint_continuous.comp (continuous_id.prodMk continuous_const))

def roundSeamBound {x : FiniteMarked} (p₀ : RoundPlacement x false) (p₁ : RoundPlacement x true)
    (ε : ℝ) (e : Bool → SphereClosureMap) : Prop :=
  ∀ z : P191.sourceTrace x.1 x.2.1,
    dist (p₀.chart (e false) ⟨z.val, p₀.central_mem z.property⟩)
      (p₁.chart (e true) ⟨z.val, p₁.central_mem z.property⟩) ≤ ε

theorem RoundPlacement.chart_eval_continuous {x : FiniteMarked} {side : Bool}
    (p : RoundPlacement x side) (z : sourceClosedSide x side) :
    Continuous (fun e => p.chart e z) :=
  p.chart_joint_continuous.comp (continuous_id.prodMk continuous_const)

theorem roundSeamBound_closed {x : FiniteMarked}
    (p₀ : RoundPlacement x false) (p₁ : RoundPlacement x true) (ε : ℝ) :
    IsClosed {e | roundSeamBound p₀ p₁ ε e} := by
  simp only [roundSeamBound, ofPred_forall]
  apply isClosed_iInter
  intro z
  apply isClosed_le _ continuous_const
  exact ((p₀.chart_eval_continuous _).comp (continuous_apply false)).dist
    ((p₁.chart_eval_continuous _).comp (continuous_apply true))

def readableClosedSide (r : CutRecord) : Set Sphere :=
  sideDomain r.1.2.2.1 r.1.2.2.2 ∪ r.1.2.2.1.trace

theorem readableClosedSide_measurable :
    MeasurableSet {p : CutRecord × Sphere | p.2 ∈ readableClosedSide p.1} := by
  have hs : MeasurableSet {p : CutRecord × Sphere | p.2 ∈ sideDomain p.1.1.2.2.1 p.1.1.2.2.2} :=
    P170.measurableSet_side.preimage
    (measurable_fst.fst.snd.snd.prodMk measurable_snd)
  have ht : MeasurableSet {p : CutRecord × Sphere | p.2 ∈ p.1.1.2.2.1.trace} :=
    P170.measurableSet_trace.preimage
    (measurable_fst.fst.snd.snd.fst.prodMk measurable_snd)
  exact hs.union ht

theorem recordColoredTarget_measurable :
    Measurable (fun p : CutRecord × Sphere => coloredTarget (readableClosedSide p.1) p.2) :=
  measurable_snd.prodMk (Measurable.ite readableClosedSide_measurable measurable_const measurable_const)

#print axioms roundColored_measurable
#print axioms roundFlagsBound_closed
#print axioms roundSeamBound_closed
#print axioms GMCTilings.Limit.measurable_levyProkhorovEDist
#print axioms GMCTilings.Limit.levyProkhorovEDist_map_le_of_coupling_max
end CriticalFK.P495
