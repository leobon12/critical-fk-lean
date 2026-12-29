import CriticalFK.P1652Clauses
import CriticalFK.P1652Area

/-! P1652: `P1382.Gap4`: cells, placements, flag mesh, areas, marks and area unit pass to a recoupling. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1652
open I01 P1382

/-! Areas. -/

abbrev Basic (X : Type) [TopologicalSpace X] [SecondCountableTopology X] :=
  ↥(TopologicalSpace.countableBasis X)

instance basic_countable (X : Type) [TopologicalSpace X] [SecondCountableTopology X] : Countable (Basic X) :=
  (TopologicalSpace.countable_countableBasis X).to_subtype

theorem basic_nonempty (X : Type) [TopologicalSpace X] [SecondCountableTopology X] [Nonempty X] :
    Nonempty (Basic X) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨U, hU, -⟩ := (TopologicalSpace.isBasis_countableBasis X).exists_subset_of_mem_open
    (mem_univ x) isOpen_univ
  exact ⟨⟨U, hU⟩⟩

instance basic_real : Nonempty (Basic ℝ) := basic_nonempty ℝ
instance basic_sphere : Nonempty (Basic ST1.Sphere) := basic_nonempty ST1.Sphere

/-- Tails of all basis sets carry a limit from u to v along r. -/
theorem carry {X : Type} [TopologicalSpace X] [SecondCountableTopology X] {u v : ℕ → X} {l : X}
    (hu : Tendsto u atTop (𝓝 l))
    (h : ∀ U : Basic X, (∀ᶠ j in atTop, u j ∈ U.1) → ∀ᶠ j in atTop, v j ∈ U.1) : Tendsto v atTop (𝓝 l) :=
  tendsto_transfer (TopologicalSpace.isBasis_countableBasis X) hu fun U hU => h ⟨U, hU⟩

theorem basic_open {X : Type} [TopologicalSpace X] [SecondCountableTopology X] (U : Basic X) : IsOpen U.1 :=
  TopologicalSpace.isOpen_of_mem_countableBasis U.2

theorem area_transfers : Transfers fun _ _ y => ∀ᵐ ω ∂y.primary.law,
    S09.FiniteWeakly (fun j => S09.placedArea (y.finiteMarked j ω).1
      (y.primary.placement ω j)) ((y.sphere ω).1.1.1.2 : Measure ST1.Sphere) := by
  refine transfers_of (ι := ℕ × Basic ℝ)
    (fun _ c _ => {s : StagePart | placeRead s ∈ areaInt (testFn c.1) s.1.2.1.1.1 ⁻¹' c.2.1})
    (fun _ c _ => shape_measurable (T := fun _ M => areaInt (testFn c.1) M ⁻¹' c.2.1) fun k M =>
      ((basic_open c.2).preimage (areaInt_continuous _ M)).measurableSet)
    (fun Ω _ y ω => S09.FiniteWeakly (fun j => S09.placedArea (y.finiteMarked j ω).1
      (y.primary.placement ω j)) ((y.sphere ω).1.1.1.2 : Measure ST1.Sphere))
    (fun _ _ _ h => h) (fun κ Ω _ x hx => (P703.surface_basic hx).2.2.2.2.mono fun ω h => h.2.2.1) ?_
  intro Ω Ω' _ _ x y r ω ω' _ _ _ hs _ h1 h2
  have : ∀ j, IsProbabilityMeasure (S09.placedArea (y.finiteMarked j ω').1 (y.primary.placement ω' j)) :=
    fun j => P192.placedArea_prob _ _
  refine weakly_of_tests fun n => ?_
  rw [hs]
  refine carry (h2.2.2 (testFn n) (testFn n).continuous (isCompact_range (testFn n).continuous).isBounded)
    fun U hU => ?_
  refine (h1 (n, U) (hU.mono fun j hj => ?_)).mono fun j hj => ?_
  · change areaInt (testFn n) _ (placeRead (partOf (rawStage x j ω))) ∈ U.1
    rw [placed_integral]; exact hj
  · change areaInt (testFn n) _ (placeRead (partOf (rawStage y j ω'))) ∈ U.1 at hj
    rw [placed_integral] at hj; exact hj

/-! Marks. -/

theorem mark_read {Ω : Type} [MeasurableSpace Ω] (y : RawSurfaceData Ω) (j : ℕ) (ω : Ω) (i : Fin 3) :
    (partOf (rawStage y j ω)).2.2 (ST2.standardMarks i) =
      y.primary.placement ω j ((y.primary.finite j ω).2.1.1.2.val i) := by
  change (primaryCoordinate y.primary ω j).symm _ = _
  rw [Homeomorph.symm_apply_eq, P703.primary_marks]

theorem marks_transfer : Transfers fun _ _ y => ∀ᵐ ω ∂y.primary.law,
    ∀ i : Fin 3, Tendsto (fun j =>
      y.primary.placement ω j ((y.primary.finite j ω).2.1.1.2.val i)) atTop (𝓝 ((y.sphere ω).1.2 i)) := by
  refine transfers_of (ι := Fin 3 × Basic ST1.Sphere)
    (fun _ c _ => {s : StagePart | s.2.2 (ST2.standardMarks c.1) ∈ c.2.1}) (fun _ c _ => ?_)
    (fun Ω _ y ω => ∀ i : Fin 3, Tendsto (fun j =>
      y.primary.placement ω j ((y.primary.finite j ω).2.1.1.2.val i)) atTop (𝓝 ((y.sphere ω).1.2 i)))
    (fun _ _ _ h => h) (fun κ Ω _ x hx => (P703.surface_basic hx).2.2.2.2.mono fun ω h => h.2.2.2.2.1) ?_
  · have h : Measurable fun s : StagePart => s.2.2 (ST2.standardMarks c.1) :=
      (ContinuousMap.measurable_eval _).comp measurable_snd.snd
    exact h (basic_open c.2).measurableSet
  intro Ω Ω' _ _ x y r ω ω' _ _ _ hs _ h1 h2 i
  rw [hs]
  refine carry (h2 i) fun U hU => ?_
  refine (h1 (i, U) (hU.mono fun j hj => ?_)).mono fun j hj => ?_
  · change (partOf (rawStage x j ω)).2.2 (ST2.standardMarks i) ∈ U.1
    rwa [mark_read]
  · change (partOf (rawStage y j ω')).2.2 (ST2.standardMarks i) ∈ U.1 at hj
    rwa [mark_read] at hj

/-! Area unit. -/

theorem unit_transfers : Transfers fun _ _ y => ∀ᵐ ω ∂y.primary.law,
    Tendsto (fun j => pairAreaUnit (y.primary.scale j) *
      (2 * ((y.primary.finite j ω).1 + 1) : ℝ)) atTop (𝓝 (Real.exp (2 * y.height ω))) := by
  refine transfers_of (ι := Basic ℝ)
    (fun u c i => {s : StagePart | pairAreaUnit (u i) * (2 * ((s.1.1 : ℝ) + 1)) ∈ c.1}) (fun u c i => ?_)
    (fun Ω _ y ω => Tendsto (fun j => pairAreaUnit (y.primary.scale j) *
      (2 * ((y.primary.finite j ω).1 + 1) : ℝ)) atTop (𝓝 (Real.exp (2 * y.height ω))))
    (fun _ _ _ h => h)
    (fun κ Ω _ x hx => (P703.surface_basic hx).2.2.2.2.mono fun ω h => h.2.2.2.2.2.2.2) ?_
  · have h0 : Measurable fun z : PalmSample => pairAreaUnit (u i) * (2 * ((z.1 : ℝ) + 1)) :=
      P191.measurable_sigma_out _ fun k =>
        (measurable_const : Measurable fun _ => pairAreaUnit (u i) * (2 * ((k : ℝ) + 1)))
    exact (h0.comp measurable_fst) (basic_open c).measurableSet
  intro Ω Ω' _ _ x y r ω ω' _ hsc _ _ hh h1 h2
  rw [hh]
  refine carry h2 fun U hU => (h1 U hU).mono fun j hj => ?_
  rw [hsc]
  exact hj

/-- **Gap 4 of the plan of P1382.** -/
theorem Gap4_of : P1382.Gap4 := by
  intro κ Ω _ x hx hs
  obtain ⟨e, he, h⟩ := (cell_transfers.and (mesh_transfers.and (positive_transfers.and
    (area_transfers.and (marks_transfer.and unit_transfers))))) κ Ω x hx hs
  refine ⟨e, he, fun Ω' _ y r hf => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h Ω' y r hf
  refine ⟨?_, ?_⟩
  · filter_upwards [h1, h2] with ω a1 a2 using ⟨a1, a2⟩
  · filter_upwards [h2, h3, h4, h5, h6] with ω a2 a3 a4 a5 a6 using ⟨a3, a2, a4, a5, a6⟩

#print axioms Gap4_of
end CriticalFK.P1652
