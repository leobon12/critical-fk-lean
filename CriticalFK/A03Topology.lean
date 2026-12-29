import CriticalFK.ST3Topology

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.A03
open ST3

-- The raw infimum has candidates and a lower bound; it is not sInf empty.
theorem raw_candidates_nonempty (η ζ : ParametrizedLoop) :
    (Set.range fun h : LoopCircle ≃ₜ LoopCircle =>
      dist η (ζ.comp ⟨h, h.continuous⟩)).Nonempty :=
  ⟨_, ⟨Homeomorph.refl _, rfl⟩⟩

theorem raw_nonneg (η ζ : ParametrizedLoop) : 0 ≤ rawLoopDist η ζ := by
  apply le_csInf (raw_candidates_nonempty η ζ)
  rintro _ ⟨h, rfl⟩
  exact dist_nonneg

-- Quotient equality is proved directly, not using dLoop_loopOf.
theorem reparametrization_eq (η : ParametrizedLoop) (h : LoopCircle ≃ₜ LoopCircle) :
    loopOf (η.comp ⟨h, h.continuous⟩) = loopOf η := by
  apply Quot.sound
  apply le_antisymm _ (raw_nonneg _ _)
  exact csInf_le ⟨0, by rintro _ ⟨k, rfl⟩; exact dist_nonneg⟩
    ⟨h, dist_self _⟩

-- Simple representatives of the same geometric boundary give one quotient loop.
theorem simple_same_trace_eq (η ζ : ParametrizedLoop)
    (hη : Function.Injective η) (hζ : Function.Injective ζ)
    (hr : Set.range η = Set.range ζ) : loopOf η = loopOf ζ := by
  let eη := (η.continuous.isClosedEmbedding hη).isEmbedding
  let eζ := (ζ.continuous.isClosedEmbedding hζ).isEmbedding
  let h : LoopCircle ≃ₜ LoopCircle :=
    eη.toHomeomorph.trans ((Homeomorph.setCongr hr).trans eζ.toHomeomorph.symm)
  have heq : η = ζ.comp ⟨h, h.continuous⟩ := by
    ext x
    have hh : (eζ.toHomeomorph (h x)).val = η x := by
      simp only [h, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
      rfl
    exact hh.symm
  rw [heq]
  exact reparametrization_eq ζ h

theorem diameter_bound (a : Loop) : a.diameter ≤ Real.pi := by
  apply Metric.diam_le_of_forall_dist_le Real.pi_pos.le
  intro x hx y hy
  exact IGBlueprint.Lib.CurveBorel.sdist_le_pi x y

-- Empty partial matchings exist even for infinitely many small loops.
def deleteAll (Γ Δ : LoopCollection) : PartialMatching Γ Δ where
  source := ∅
  target := ∅
  equiv := Equiv.equivOfIsEmpty _ _

theorem deleteAll_tolerance (Γ Δ : LoopCollection) (ε : ℝ)
    (hΓ : ∀ i : Occurrence Γ, (occurrenceLoop i).diameter ≤ ε)
    (hΔ : ∀ i : Occurrence Δ, (occurrenceLoop i).diameter ≤ ε) :
    EpsilonMatching ε Γ Δ := by
  refine ⟨deleteAll Γ Δ, ?_, fun i _ => hΓ i, fun j _ => hΔ j⟩
  intro i
  exact False.elim i.property

theorem bottleneck_candidates_nonempty (Γ Δ : LoopCollection) :
    {ε : ℝ | 0 ≤ ε ∧ BottleneckMatching ε Γ Δ}.Nonempty := by
  refine ⟨Real.pi, Real.pi_pos.le, deleteAll Γ Δ, ?_, ?_, ?_⟩
  · intro i
    exact False.elim i.property
  · intro i _
    have hd := diameter_bound (occurrenceLoop i)
    linarith [Real.pi_pos]
  · intro i _
    have hd := diameter_bound (occurrenceLoop i)
    linarith [Real.pi_pos]

theorem collectionDist_nonneg (Γ Δ : LoopCollection) : 0 ≤ collectionDist Γ Δ := by
  apply le_csInf (bottleneck_candidates_nonempty Γ Δ)
  intro ε hε
  exact hε.1

theorem empty_occurrence_impossible (i : Occurrence emptyCollection) : False :=
  Nat.not_lt_zero _ i.property

theorem empty_can_match_negative : EpsilonMatching (-1) emptyCollection emptyCollection := by
  apply deleteAll_tolerance <;> intro i <;> exact (empty_occurrence_impossible i).elim

theorem zero_constants_discarded (z : Sphere) :
    (loopOf (ContinuousMap.const LoopCircle z)).diameter = 0 := by
  rw [Loop.diameter, ST3.trace_loopOf]
  change Metric.diam (Set.range (fun _ : LoopCircle => z)) = 0
  rw [Set.range_const, Metric.diam_singleton]

theorem finite_duplicate_count (a : NonconstantLoop) :
    (finiteCollection {a, a}).multiplicity a = 2 := by
  simp [finiteCollection]

theorem singleton_nonempty (a : NonconstantLoop) :
    Nonempty (Occurrence (finiteCollection {a})) := by
  refine ⟨⟨(a, 0), ?_⟩⟩
  simp [finiteCollection]

#print axioms reparametrization_eq
#print axioms simple_same_trace_eq
#print axioms bottleneck_candidates_nonempty
#print axioms finite_duplicate_count
end CriticalFK.A03
