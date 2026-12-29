import CriticalFK.P1833Neutral

/-! P1833: the clauses of `P704.IsFresh` on readings, marks and neutrality; X is a measurable form of the old embedded input. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1833
open I01 P1704 P1637

/-- The reading of X, colour number and profiles. -/
abbrev Reading := (SurfaceInput × ℝ) × SurfaceProfiles

def readingState (v : Reading) : ST2.State := v.1.1.2.1.1.1.1.1

theorem readingState_measurable : Measurable readingState := by unfold readingState; fun_prop

theorem draw_pair (μ : Measure Reading) [SFinite μ] : μ.bind (draw readingState readingState_measurable id) =
    μ ⊗ₘ P704.marksKernel.comap (fun v => P704.inputLabel .sphere v.1) ((P704.inputLabel_measurable .sphere).comp measurable_fst) := by
  rw [Measure.compProd_eq_comp_prod]
  refine congrArg (fun K : Kernel Reading (Reading × Triple) => μ.bind K) ?_
  unfold draw
  rw [Kernel.map_id]
  refine congrArg (fun K : Kernel Reading Triple => (Kernel.id : Kernel Reading Reading) ×ₖ K) (Kernel.ext fun v => ?_)
  change ST2.threeAreaMarks (v.1.1.2.1.1.1.1.1.2 : Measure ST1.Sphere) =
    ST2.threeAreaMarks ((gaugeTarget .sphere v.1.1.2.1.1.1).1.2 : Measure ST1.Sphere)
  simp [gaugeTarget]

section clauses
variable {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω} {T : Measure ST1.Sphere → ℝ → ST1.Sphere}
  {U : CostUnits} {X : Ω → SurfaceInput} (hx : IsSurface κ x)
  (hT : ∀ (A : Type) [MeasurableSpace A] (ρ : A → Measure ST1.Sphere), Measurable ρ →
    (∀ a, IsProbabilityMeasure (ρ a)) → Measurable fun p : A × ℝ => T (ρ p.1) p.2)
  (hl : ∀ ρ : Measure ST1.Sphere, IsProbabilityMeasure ρ → unif.map (T ρ) = ρ)
  (hU : U.Positive) (hX : Measurable X) (hXe : ∀ᵐ ω ∂x.primary.law, surfaceInput x ω = X ω)
include hx

/-- X, colour number and profiles of a surface. -/
def reading (x : RawSurfaceData Ω) (U : CostUnits) (X : Ω → SurfaceInput) (ω : Ω) : Reading :=
  ((X ω,P704.mainLimit x ω),surfaceProfiles .sphere x U ω)

omit hx in
include hU in
theorem reading_fresh (s : Ω × (Fin 3 → ℝ)) : reading (fresh x T) U (fun s => X s.1) s = reading x U X s.1 :=
  Prod.ext rfl (fresh_profiles hU s)

include hX in
theorem reading_measurable' (hmp : Measurable (surfaceProfiles .sphere x U)) : Measurable (reading x U X) :=
  (hX.prodMk (P704.mainLimit_measurable hx)).prodMk hmp

include hU hX in
theorem reading_law (hmp : Measurable (surfaceProfiles .sphere x U)) :
    (x.primary.law.prod cube).map (reading (fresh x T) U (fun s => X s.1)) = x.primary.law.map (reading x U X) := by
  have hp := (P589.surface_core κ x hx).1
  rw [show reading (fresh x T) U (fun s => X s.1) = fun s => reading x U X s.1 from funext (reading_fresh hU)]
  exact P599.map_pull measurePreserving_fst (reading_measurable' hx hX hmp).aemeasurable

include hT in
theorem marks_values (hU : U.Positive) (j : ℕ) : Measurable (surfaceValues .marks (fresh x T) U j) := by
  have hc := (P703.surface_basic hx).2.2.1
  have hf := P704.finite_measurable hx
  have hr : Measurable (rawStage (fresh x T) j) := raw_measurable (finite_measurable hT hf hc) (charts_measurable hT hf hc)
    (fresh_sphere hx hT) ((P704.height_measurable hx).comp measurable_fst) j
  exact values_measurable hU .marks j hr

include hT hl hU hX hXe in
/-- The new marks are drawn from the area, after the reading. -/
theorem marks_law (hmp : Measurable (surfaceProfiles .sphere x U)) :
    (x.primary.law.prod cube).map (fun s => (reading (fresh x T) U (fun s => X s.1) s,((fresh x T).sphere s).1.2)) =
      ((x.primary.law.prod cube).map (reading (fresh x T) U (fun s => X s.1))) ⊗ₘ
        P704.marksKernel.comap (fun v => P704.inputLabel .sphere v.1) ((P704.inputLabel_measurable .sphere).comp measurable_fst) := by
  have hp := (P589.surface_core κ x hx).1
  have hR := reading_measurable' hx hX hmp
  have h1 := redrawn hT hl x.primary.law hR.aemeasurable readingState_measurable (j := id) measurable_id
  have : IsProbabilityMeasure (x.primary.law.map (reading x U X)) := (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).2 hp
  rw [draw_pair, ← reading_law (T := T) hx hU hX hmp] at h1
  refine Eq.trans (Measure.map_congr ?_) h1
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := x.primary.law) (ν := cube)).ae hXe] with s h
  refine Prod.ext (reading_fresh hU s) (funext fun i => ?_)
  exact congrArg (fun v : SurfaceInput => T (v.2.1.1.1.1.1.2 : Measure ST1.Sphere) (s.2 i)) h

include hT hl in
/-- The chance of a set of bare maps with new marks reads the map without marks. -/
theorem bare_chance (j : ℕ) (B : Set P704.Bare) (hB : MeasurableSet B) : ∃ β : UnmarkedSample → ℝ≥0∞, Measurable β ∧
    ∀ ω, cube {u | P704.bare (fresh x T) j (ω,u) ∈ B} = β (forgetMarks (x.primary.finite j ω)) := by
  have hc := (P703.surface_basic hx).2.2.1
  have hf := P704.finite_measurable hx
  have hB' : MeasurableSet (P704.bareOf ⁻¹' B) := P704.bareOf_measurable hB
  have hg : Measurable ((P704.bareOf ⁻¹' B).indicator (1 : PalmSample → ℝ≥0∞)) := measurable_one.indicator hB'
  refine ⟨_,unmarkedMean_measurable hg,fun ω => ?_⟩
  refine Eq.trans ?_ ((stage_mean hT hl hf hc j ω hg).trans (unmarked_mean _ _))
  have hm1 : MeasurableSet {u : Fin 3 → ℝ | (fresh x T).primary.finite j (ω,u) ∈ P704.bareOf ⁻¹' B} :=
    ((finite_measurable hT hf hc j).comp measurable_prodMk_left) hB'
  exact (lintegral_indicator_one hm1).symm

include hT hl hX hXe in
theorem bare_neutral : ∃ q : Kernel S12.PrimaryInput EmbeddedPart, IsMarkovKernel q ∧ ∀ j,
    (x.primary.law.prod cube).map (fun s => (((x.primary.limit s.1).tree,P704.bare (fresh x T) j s),(X s.1).2)) =
      ((x.primary.law.prod cube).map fun s => ((x.primary.limit s.1).tree,P704.bare (fresh x T) j s)) ⊗ₘ
        q.comap Prod.fst measurable_fst := by
  obtain ⟨hp, hm, _, q, hq, he⟩ := P589.surface_core κ x hx
  have hc := (P703.surface_basic hx).2.2.1
  have hf := P704.finite_measurable hx
  refine ⟨q,hq,fun j => ?_⟩
  have he' : x.primary.law.map (fun ω => (neutralPast x ω,(X ω).2)) =
      x.primary.law.map (neutralPast x) ⊗ₘ q.comap Prod.fst measurable_fst := by
    refine Eq.trans (Measure.map_congr ?_) he
    filter_upwards [hXe] with ω h
    exact congrArg (fun v : SurfaceInput => (neutralPast x ω,v.2)) h.symm
  have hr : Measurable (P704.bare (fresh x T) j) := P704.bareOf_measurable.comp (finite_measurable hT hf hc j)
  refine neutral_fresh x.primary.law cube hm hX.snd measurable_fst q he' hr fun B hB => ?_
  obtain ⟨β,hβ,h⟩ := bare_chance hx hT hl j B hB
  exact ⟨fun n => β (n.2 j),hβ.comp ((measurable_pi_apply j).comp measurable_snd),h⟩

end clauses
end CriticalFK.P1833
#print axioms CriticalFK.P1833.marks_law
#print axioms CriticalFK.P1833.bare_neutral
#print axioms CriticalFK.P1833.marks_values
