import CriticalFK.P1179Observations

/-! P1179: the one-sided cell comparison already contained in Seen. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1179
open S48 I01

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z]
  {T : TreeSpace Ω} {Φ : FanSpace T Z} {P : ℕ → ℝ}
  {x : ℕ → PalmSample} {q : ℝ × (Bool → Z)}
  {e : Bool → S08.SphereClosureMap}
  {H : ∀ j, ST1.FlagSphere (ST1.representative (x j).2.1.1.1).1.val ≃ₜ ST1.Sphere}
  {L : PrimaryLimit}

/-- Every primary caller is eventually present, and its cell lies near the
prescribed fan cell. This does not assert the reverse inclusion. -/
theorem seen_cell_near (hs : P660.Seen Φ P x q e H L)
    (A : S12.Address) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j in atTop, (finiteCaller (x j) A).isSome ∧
      ∀ z ∈ finitePrimaryCell (P660.oneData P x H L) () j A,
        ∃ w ∈ L.cell A, dist z w < ε := by
  obtain ⟨_, _, _, _, hp, _, hcell⟩ := hs
  filter_upwards [(hp ε hε).2 (P661.sideOf A).1 (P661.sideOf A).2]
    with j ⟨c, hc, hn⟩
  rw [P661.sideAddress_sideOf] at hc
  refine ⟨by simp [hc], ?_⟩
  intro z hz
  simp only [finitePrimaryCell, P660.oneData, hc] at hz
  obtain ⟨u, hu, rfl⟩ := hz
  obtain ⟨w, hw, hd⟩ := hn.2.2.1 u hu
  have he := hcell (P661.sideOf A).1 (P661.sideOf A).2
  rw [P661.sideAddress_sideOf] at he
  refine ⟨_, ?_, hd⟩
  rw [he]
  exact ⟨_, ⟨w, hw, rfl⟩, rfl⟩

/-- Both clauses of PrimaryCellComparison follow from Seen without any
regularity or measurability assumption on the unused fields of L. -/
theorem seen_cellComparison (hs : P660.Seen Φ P x q e H L) :
    PrimaryCellComparison (P660.oneData P x H L) := by
  apply Eventually.of_forall
  intro u
  cases u
  refine ⟨fun A ε hε => (seen_cell_near hs A ε hε).mono fun j h => h.2, ?_⟩
  exact fun ε hε => (hs.2.2.2.2.1 ε hε).1

/-- No probability argument is hidden in the single-sample mesh premise. -/
theorem one_mesh_iff : ExplorationMesh (P660.oneData P x H L) ↔
    SweepMesh (P660.oneData P x H L) () ∧
    EndMesh (P660.oneData P x H L) () ∧
    RingMesh (P660.oneData P x H L) () ∧
    RingBalance (P660.oneData P x H L) () ∧
    SliceBalance (P660.oneData P x H L) () := by
  unfold ExplorationMesh
  change (∀ᵐ u ∂(Measure.dirac () : Measure Unit), _) ↔ _
  rw [ae_dirac_eq, eventually_pure]

end CriticalFK.P1179
#print axioms CriticalFK.P1179.seen_cellComparison
#print axioms CriticalFK.P1179.one_mesh_iff
