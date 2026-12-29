import CriticalFK.P661Joint
import CriticalFK.P661Source
import CriticalFK.P661Marks
import CriticalFK.P654Tree

/-! P661: at one good sample: the finite nodes converge, the cells are small, cells and labels are compared. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P661
open S48 S08 I01

variable {Ω Z Y : Type} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace Y] {T : TreeSpace Ω}

/-- What a placement gives at one sample (`R.q = (sign, length, fans)`). -/
structure Placed (Φ : FanSpace T Z) (R : Raw Z Y) (y : Y) : Prop where
  sign : ∀ᶠ j in atTop, physicalDirection (R.x j y).2.1 (R.x j y).2.2 = (R.q y).1
  flags : ∀ ε > 0, ∀ᶠ j in atTop, ∀ t p p', dist (R.H y j (ST1.flagInclusion _ t p)) (R.H y j (ST1.flagInclusion _ t p')) < ε
  callers : ∀ ε > 0, ∀ (side : Bool) (a : List ℕ), ∀ᶠ j in atTop, ∃ c, finiteCaller (R.x j y) (sideAddress side a) = some c ∧
    CallerNear Φ ε (R.scale j) (pairAreaUnit (R.scale j)) (R.q y).2.1 (R.x j y).2.1 (R.H y j) (closureExtension (R.e y side)) c
      ((R.q y).2.2 side) a True

section one
variable {Φ : FanSpace T Z} {R : Raw Z Y} {y : Y}

/-- The finite caller at `A`; some caller if there is none. -/
def Raw.caller (R : Raw Z Y) (y : Y) (A : S12.Address) (j : ℕ) : FanCaller (ST1.representative (R.x j y).2.1.1.1) :=
  (finiteCaller (R.x j y) A).getD (Classical.choice inferInstance)

theorem caller_near (h : Placed Φ R y) (A : S12.Address) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop,
    finiteCaller (R.x j y) A = some (R.caller y A j) ∧
    CallerNear Φ ε (R.scale j) (pairAreaUnit (R.scale j)) (R.q y).2.1 (R.x j y).2.1 (R.H y j) (closureExtension (R.e y (sideOf A).1))
      (R.caller y A j) ((R.q y).2.2 (sideOf A).1) (sideOf A).2 True := by
  filter_upwards [h.callers ε hε (sideOf A).1 (sideOf A).2] with j ⟨c, h1, h2⟩
  rw [sideAddress_sideOf] at h1
  have e : R.caller y A j = c := by unfold Raw.caller; rw [h1]; rfl
  rw [e]; exact ⟨h1, h2⟩

theorem sizeFrom_nonneg (Φ : FanSpace T Z) (z : Z) : ∀ a b, 0 ≤ Φ.sizeFrom z b a
  | [], _ => zero_le_one
  | i :: a, b => by
    refine mul_nonneg ?_ (sizeFrom_nonneg Φ z a _)
    unfold S07.jumpSize; split
    · exact le_rfl
    · exact abs_nonneg _

theorem conv_of (h0 : Φ.start = none) (hP : Tendsto R.scale atTop atTop) (h : Placed Φ R y) (hr : 0 < (R.q y).2.1)
    (hg : ∀ s, GoodSide Φ ((R.q y).2.2 s)) : R.Conv Φ y := by
  intro A
  have hd : ∀ᶠ j in atTop, callerDirection (R.x j y).2.1 (R.caller y A j) =
      dirOf Φ (R.q y).1 ((R.q y).2.2 (sideOf A).1) (sideOf A).2 := by
    filter_upwards [caller_near h A one_pos, h.sign] with j ⟨h1, h2⟩ h3
    unfold dirOf
    split_ifs with ha
    · rw [← h3]
      refine root_direction (s := (sideOf A).1) ?_
      rw [← ha, sideAddress_sideOf]; exact h1
    · exact h2.2.2.2.2.2.1 ha
  have h1 := callerNode_tendsto (Φ := Φ) (x := fun j => (R.x j y).2.1) (c := fun j => R.caller y A j) h0 hP
    (mul_nonneg hr.le (sizeFrom_nonneg Φ _ _ _)) ((hg _).regular (sideOf A).2) (hg _).marks (Encodable.encode A) hd
    fun ε hε => (caller_near h A hε).mono fun j h => h.2
  refine ((continuous_inr.tendsto _).comp h1).congr' ?_
  filter_upwards [caller_near h A one_pos] with j ⟨h2, _⟩
  unfold finitePrimary
  rw [h2]; rfl

theorem labels_of (h0 : Φ.start = none) (h : Placed Φ R y) (hg : GoodAt Φ R y) (hc : R.Conv Φ y) (A : S12.Address) :
    Tendsto (fun j => finitePrimarySource (R.x j y) A) atTop (𝓝 ((R.limit Φ y).sources (Encodable.encode A))) ∧
    (∀ i, Tendsto (fun j => finitePrimaryTarget (R.x j y) A i) atTop (𝓝 ((R.limit Φ y).targets A i))) ∧
    (∀ v, (R.limit Φ y).tree A = .inr v → v.1 = Encodable.encode A ∧
      ((R.limit Φ y).fresh A → 0 < (R.limit Φ y).perimeter A → v.2.2.2.1 = (R.limit Φ y).sources (Encodable.encode A))) ∧
    Tendsto (fun j => finitePrimary (R.x j y) (R.scale j) (pairAreaUnit (R.scale j)) A) atTop (𝓝 ((R.limit Φ y).tree A)) := by
  rw [R.sources_encode]
  refine ⟨Metric.tendsto_nhds.2 fun ε hε => ?_, fun i => Metric.tendsto_nhds.2 fun ε hε => ?_, fun v hv => ?_, ?_⟩
  · filter_upwards [caller_near h A hε] with j ⟨h1, h2⟩
    unfold finitePrimarySource
    rw [h1, Real.dist_eq]
    exact h2.2.2.2.2.2.2.1
  · have hε' : 0 < min ε (1 / (i + 1)) := by positivity
    filter_upwards [caller_near h A hε'] with j ⟨h1, h2⟩
    unfold finitePrimaryTarget
    rw [h1, Real.dist_eq]
    refine (h2.2.2.2.2.2.2.2.1 i ?_).trans_le (min_le_left _ _)
    refine lt_of_lt_of_le ?_ (one_div_le_one_div_of_le hε' (min_le_right _ _))
    rw [one_div_one_div]; linarith
  · have h1 : (Sum.inr v : Unit ⊕ S12.PrimaryNode) = R.node Φ A y := (Eq.symm hv).trans (hg.version A)
    rw [Sum.inr.inj h1]
    refine ⟨rfl, fun h2 _ => ?_⟩
    exact ite_eq_left ((limit_facts hg.version h0 hg.side A).2.2.2.1 h2)
  · have e : (R.limit Φ y).tree A = R.node Φ A y := hg.version A
    rw [e]; exact hc A

theorem cells_of (h : Placed Φ R y) : (∀ A ε, 0 < ε → ∀ᶠ j in atTop, ∀ p ∈ finitePrimaryCell (R.data Φ) y j A,
      ∃ w ∈ (R.limit Φ y).cell A, dist p w < ε) ∧
    S09.placedFlagMesh (fun j => ⟨ST4.size (R.x j y).1, (R.x j y).2.1.1⟩) (R.H y) := by
  refine ⟨fun A ε hε => ?_, fun ε hε => h.flags ε hε⟩
  filter_upwards [caller_near h A hε] with j ⟨h1, h2⟩ p hp
  have hp' : p ∈ R.H y j '' (R.caller y A j).disk.cell := by
    unfold finitePrimaryCell at hp
    have h1' : finiteCaller ((R.data Φ).finite j y) A = some (R.caller y A j) := h1
    rw [h1'] at hp; exact hp
  obtain ⟨p', hp1, rfl⟩ := hp'
  obtain ⟨w, hw, h3⟩ := h2.2.2.1 p' hp1
  exact ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, h3⟩

/-- **Mesh**, from the mesh of the two fans. -/
theorem mesh_of (hg : ∀ s a, P660.GoodStep T (Φ.node ((R.q y).2.2 s) a))
    (hm : ∀ s, ∀ ε > 0, {a | ε ≤ Metric.diam (Φ.view ((R.q y).2.2 s) a '' Metric.closedBall 0 1)}.Finite) (rem : Finset S12.Address → Set S12.Address)
    (hrem : ∀ A, ∀ a ∈ rem A, a ∉ A) : S12.UniformCellMeshExact (R.limit Φ y).cell rem := by
  intro ε hε
  have hu : ∀ s, ∃ δ > 0, ∀ a b : S07.ClosedDisk, dist a b < δ → dist (R.e y s a) (R.e y s b) < ε := fun s =>
    Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous (R.e y s).continuous) ε hε
  choose δ hδ hu using hu
  have hf : (⋃ s, sideAddress s '' {a | δ s ≤ Metric.diam (Φ.view ((R.q y).2.2 s) a '' Metric.closedBall 0 1)}).Finite :=
    finite_iUnion fun s => (hm s _ (hδ s)).image _
  refine ⟨hf.toFinset, fun A hA => ?_⟩
  have hA := hrem _ A hA
  rw [Finite.mem_toFinset, mem_iUnion] at hA
  have h1 : Metric.diam (Φ.view ((R.q y).2.2 (sideOf A).1) (sideOf A).2 '' Metric.closedBall 0 1) < δ (sideOf A).1 := by
    by_contra hn
    exact hA ⟨(sideOf A).1, (sideOf A).2, not_lt.1 hn, sideAddress_sideOf A⟩
  have hch : P485.Chart (Φ.view ((R.q y).2.2 (sideOf A).1) (sideOf A).2) := P654.viewFrom_chart Φ _ (fun a i => by
    refine P485.map_chart (hg _ a).1 ?_
    exact (hg _ a).1.2.2.2.2.2.2.2.2.1 _ ((hg _ a).2.2 i)) [] _
  have hb : Bornology.IsBounded (Φ.view ((R.q y).2.2 (sideOf A).1) (sideOf A).2 '' Metric.closedBall 0 1) :=
    Metric.isBounded_closedBall.subset hch.closed.image_subset
  rintro _ ⟨u, hu1, rfl⟩ _ ⟨w, hw1, rfl⟩
  have hu2 := hch.closed.image_subset hu1
  have hw2 := hch.closed.image_subset hw1
  unfold closureExtension
  rw [dite_eq_left hu2, dite_eq_left hw2]
  exact hu _ _ _ ((Metric.dist_le_diam_of_mem hb hu1 hw1).trans_lt h1)

end one

/-- **Encoding clause.** -/
theorem encoding_of {Φ : FanSpace T Z} {R : Raw Z Y} (hg : ∀ᵐ y ∂(R.law), ∀ s, GoodSide Φ ((R.q y).2.2 s)) :
    S12.L7_2_encoding_repaired (primaryExperiment (R.data Φ)) := by
  refine ⟨?_, fun _ _ _ _ => GMCTilings.stepPath 1 fun _ => 0, measurable_const, Eventually.of_forall fun _ _ _ _ _ => rfl⟩
  filter_upwards [hg] with y hy
  refine ⟨⟨fun A _ n => ⟨mem_univ _, (hy _).marks.1 _ _⟩, fun A _ u v h1 h2 h3 => (hy _).dense _ u v h1 h2 h3⟩, fun A _ => ?_⟩
  change volume (Ioo (0 : ℝ) 1 \ univ) = 0
  simp

end CriticalFK.P661
