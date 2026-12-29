import CriticalFK.P1652Read
import CriticalFK.P703Surface
import CriticalFK.P192Intrinsic

/-! P1652: positivity at every stage, flag mesh, cells, marks and area unit pass to a recoupling. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1652
open I01 P1382

/-- A clause passes if it follows from countably many tails, with the same limit sample. -/
theorem transfers_of {C : Clause} {ι : Type} [Countable ι] [Nonempty ι]
    (S : (ℕ → ℝ) → ι → ℕ → Set StagePart)
    (hS : ∀ u c i, @MeasurableSet _ (@Prod.instMeasurableSpace _ _ _ pairMeasurable) (S u c i))
    (p : ∀ (Ω : Type) [MeasurableSpace Ω], RawSurfaceData Ω → Ω → Prop)
    (hC : ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), (∀ᵐ ω ∂x.primary.law, p Ω x ω) → C Ω x)
    (hp : ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x →
      ∀ᵐ ω ∂x.primary.law, p Ω x ω)
    (h : ∀ (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω'] (x : RawSurfaceData Ω) (y : RawSurfaceData Ω')
      (r : ℕ → ℕ) (ω : Ω) (ω' : Ω'), StrictMono r → y.primary.scale = x.primary.scale ∘ r →
      y.primary.limit ω' = x.primary.limit ω → y.sphere ω' = x.sphere ω → y.height ω' = x.height ω →
      (∀ c, (∀ᶠ j in atTop, partOf (rawStage x j ω) ∈ S x.primary.scale c j) →
        ∀ᶠ j in atTop, partOf (rawStage y j ω') ∈ S x.primary.scale c (r j)) →
      p Ω x ω → p Ω' y ω') : Transfers C := by
  intro κ Ω _ x hx _
  obtain ⟨φ, hφ⟩ := exists_surjective_nat ι
  refine ⟨tailEvents x fun c => S x.primary.scale (φ c),
    tailEvents_valid (stage_measurable hx) fun c i => hS _ _ i, fun Ω' _ y r hf => ?_⟩
  obtain ⟨π, a1, a2, a3, a4⟩ := tail_transfer hf
  apply hC
  filter_upwards [a4, ae_limit a1 a2 (hp κ Ω x hx)] with ω h1 h2
  refine h Ω Ω' x y r (π ω) ω hf.1 hf.2.2.1 (a3 ω).1 (a3 ω).2.1 (a3 ω).2.2 (fun c => ?_) h2
  obtain ⟨n, rfl⟩ := hφ c
  exact h1 n

/-! Positivity. -/

def posSet (k : ℕ) (M : ST1.F (ST4.size k)) : Set C(Src M, ST1.Sphere) :=
  {H | ∃ f : Src M ≃ₜ ST3.Sphere, ST1.IsConformalUniformization (ST1.representative M).1.val f ∧
    ContinuousMap.Homotopic ⟨f, f.continuous⟩ H}

theorem posSet_open (k : ℕ) (M : ST1.F (ST4.size k)) : IsOpen (posSet k M) := by
  obtain ⟨δ, hδ, h⟩ := P262.homotopic_of_near
  refine Metric.isOpen_iff.2 fun H ⟨f, h1, h2⟩ => ⟨δ, hδ, fun G hG => ⟨f, h1, h2.trans ?_⟩⟩
  exact h _ H G fun u => (ContinuousMap.dist_apply_le_dist u).trans_lt (by
    rw [dist_comm]; exact hG)

theorem positive_iff {Ω : Type} [MeasurableSpace Ω] (y : RawSurfaceData Ω) (j : ℕ) (ω : Ω) :
    partOf (rawStage y j ω) ∈ {s : StagePart | placeRead s ∈ posSet s.1.1 s.1.2.1.1.1} ↔
      S09.PositivePlacement (y.finiteMarked j ω).1 (y.primary.placement ω j) := by
  change placeRead (partOf (rawStage y j ω)) ∈ posSet _ _ ↔ _
  rw [placeRead_eq]
  rfl

theorem positive_transfers : Transfers fun _ _ y => ∀ᵐ ω ∂y.primary.law,
    ∀ j, S09.PositivePlacement (y.finiteMarked j ω).1 (y.primary.placement ω j) := by
  intro κ Ω _ x hx _
  have hm : ∀ _ : ℕ, @MeasurableSet _ (@Prod.instMeasurableSpace _ _ _ pairMeasurable)
      {s : StagePart | placeRead s ∈ posSet s.1.1 s.1.2.1.1.1} := fun _ =>
    shape_measurable fun k M => (posSet_open k M).measurableSet
  refine ⟨tailEvents x fun _ _ => univ, tailEvents_valid (stage_measurable hx) fun _ _ => MeasurableSet.univ,
    fun Ω' _ y r hf => ?_⟩
  refine (every_stage hf hm fun i => ?_).mono fun ω h j => (positive_iff y j ω).1 (h j)
  exact (P703.surface_basic hx).2.2.2.2.mono fun ω h => (positive_iff x i ω).2 (h.1 i)

/-! Flag mesh. -/

def meshSet (n k : ℕ) (M : ST1.F (ST4.size k)) : Set C(Src M, ST1.Sphere) :=
  {H | ∀ (t : ST1.Flag (ST4.size k)) (p q : ST1.Triangle),
    dist (H (ST1.flagInclusion _ t p)) (H (ST1.flagInclusion _ t q)) ≤ 1 / ((n : ℝ) + 1)}

theorem meshSet_closed (n k : ℕ) (M : ST1.F (ST4.size k)) : IsClosed (meshSet n k M) := by
  simp only [meshSet, ofPred_forall]
  exact isClosed_iInter fun t => isClosed_iInter fun p => isClosed_iInter fun q =>
    isClosed_le ((continuous_eval_const _).dist (continuous_eval_const _)) continuous_const

theorem mesh_iff {Ω : Type} [MeasurableSpace Ω] (y : RawSurfaceData Ω) (n j : ℕ) (ω : Ω) :
    partOf (rawStage y j ω) ∈ {s : StagePart | placeRead s ∈ meshSet n s.1.1 s.1.2.1.1.1} ↔
      ∀ (t : ST1.Flag (y.finiteMarked j ω).1.1) (p q : ST1.Triangle),
        ST3.rho (y.primary.placement ω j (ST1.flagInclusion _ t p))
          (y.primary.placement ω j (ST1.flagInclusion _ t q)) ≤ 1 / ((n : ℝ) + 1) := by
  change placeRead (partOf (rawStage y j ω)) ∈ meshSet n _ _ ↔ _
  rw [placeRead_eq]
  rfl

theorem mesh_transfers : Transfers fun _ _ y => ∀ᵐ ω ∂y.primary.law,
    S09.placedFlagMesh (fun j => (y.finiteMarked j ω).1) (y.primary.placement ω) := by
  refine transfers_of (ι := ℕ) (fun _ n _ => {s : StagePart | placeRead s ∈ meshSet n s.1.1 s.1.2.1.1.1})
    (fun _ n _ => shape_measurable fun k M => (meshSet_closed n k M).measurableSet)
    (fun Ω _ y ω => S09.placedFlagMesh (fun j => (y.finiteMarked j ω).1) (y.primary.placement ω))
    (fun _ _ _ h => h) (fun κ Ω _ x hx => (P703.surface_basic hx).2.2.2.2.mono fun ω h => h.2.1) ?_
  intro Ω Ω' _ _ x y r ω ω' _ _ _ _ _ h1 h2 ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine (h1 n ?_).mono fun j hj t p q => ((mesh_iff y n j ω').1 hj t p q).trans_lt hn
  exact (h2 (1 / ((n : ℝ) + 1)) (by positivity)).mono fun j hj =>
    (mesh_iff x n j ω).2 fun t p q => (hj t p q).le

/-! Cells. -/

def callerCell {k : ℕ} {M : ST1.F (ST4.size k)} : Option (FanCaller (ST1.representative M)) → Set (Src M)
  | none => ∅
  | some c => c.disk.cell

def netPoint (i : ℕ) : ST1.Sphere := TopologicalSpace.denseSeq ST1.Sphere i

def cellSet (F : Finset ℕ) (n k : ℕ) (M : ST1.F (ST4.size k)) (o : Option (FanCaller (ST1.representative M))) :
    Set C(Src M, ST1.Sphere) :=
  {H | ∀ p ∈ callerCell o, ∃ i ∈ F, dist (H p) (netPoint i) ≤ 1 / ((n : ℝ) + 1)}

theorem cellSet_closed (F : Finset ℕ) (n k : ℕ) (M : ST1.F (ST4.size k)) (o) : IsClosed (cellSet F n k M o) := by
  have : cellSet F n k M o = ⋂ p ∈ callerCell o, ⋃ i ∈ F,
      {H : C(Src M, ST1.Sphere) | dist (H p) (netPoint i) ≤ 1 / ((n : ℝ) + 1)} := by
    ext H; simp [cellSet]
  rw [this]
  exact isClosed_biInter fun p _ => F.finite_toSet.isClosed_biUnion fun i _ =>
    isClosed_le ((continuous_eval_const p).dist continuous_const) continuous_const

theorem cell_iff {Ω : Type} [MeasurableSpace Ω] (y : RawSurfaceData Ω) (a : S12.Address) (F : Finset ℕ)
    (n j : ℕ) (ω : Ω) : partOf (rawStage y j ω) ∈
      {s : StagePart | placeRead s ∈ cellSet F n s.1.1 s.1.2.1.1.1 (finiteCaller s.1 a)} ↔
      ∀ z ∈ finitePrimaryCell y.primary ω j a, ∃ i ∈ F, dist z (netPoint i) ≤ 1 / ((n : ℝ) + 1) := by
  have h : finitePrimaryCell y.primary ω j a =
      y.primary.placement ω j '' callerCell (finiteCaller (y.primary.finite j ω) a) := by
    unfold finitePrimaryCell
    cases finiteCaller (y.primary.finite j ω) a with
    | none => exact (image_empty _).symm
    | some c => rfl
  change placeRead (partOf (rawStage y j ω)) ∈ cellSet F n _ _ _ ↔ _
  rw [placeRead_eq, h, forall_mem_image]
  rfl

theorem cell_transfers : Transfers fun _ _ y => ∀ᵐ ω ∂y.primary.law, ∀ a ε, 0 < ε → ∀ᶠ j in atTop,
    ∀ z ∈ finitePrimaryCell y.primary ω j a, ∃ w ∈ (y.primary.limit ω).cell a, dist z w < ε := by
  refine transfers_of (ι := S12.Address × Finset ℕ × ℕ)
    (fun _ c _ => {s : StagePart | placeRead s ∈ cellSet c.2.1 c.2.2 s.1.1 s.1.2.1.1.1 (finiteCaller s.1 c.1)})
    (fun _ c _ => caller_measurable c.1 fun k M o => (cellSet_closed c.2.1 c.2.2 k M o).measurableSet)
    (fun Ω _ y ω => ∀ a ε, 0 < ε → ∀ᶠ j in atTop,
      ∀ z ∈ finitePrimaryCell y.primary ω j a, ∃ w ∈ (y.primary.limit ω).cell a, dist z w < ε)
    (fun _ _ _ h => h) ?_ ?_
  · intro κ Ω _ x hx
    have h : PrimaryCellComparison x.primary := by
      cases κ with
      | free => exact hx.1.1.1.2.2.2.2.2.2.1
      | unit n => exact hx.1.2.2.2.2.2.2.2.1
    exact h.mono fun ω h => h.1
  intro Ω Ω' _ _ x y r ω ω' _ _ hl _ _ h1 h2 a ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < ε / 3 by positivity)
  have hq : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  -- a finite net
  obtain ⟨N, hN⟩ : ∃ N : Finset ℕ, ∀ z : ST1.Sphere, ∃ i ∈ N, dist z (netPoint i) < 1 / ((n : ℝ) + 1) := by
    obtain ⟨N, hN⟩ := isCompact_univ.elim_finite_subcover
      (fun i : ℕ => Metric.ball (netPoint i) (1 / ((n : ℝ) + 1))) (fun _ => Metric.isOpen_ball) fun z _ => by
        obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq ST1.Sphere).exists_dist_lt z hq
        exact mem_iUnion.2 ⟨i, hi⟩
    exact ⟨N, fun z => by simpa using hN (mem_univ z)⟩
  let F := N.filter fun i => ∃ w ∈ (x.primary.limit ω).cell a, dist (netPoint i) w < 2 * (1 / ((n : ℝ) + 1))
  refine (h1 (a, F, n) ?_).mono fun j hj z hz => ?_
  · refine (h2 a _ hq).mono fun j hj => (cell_iff x a F n j ω).2 fun z hz => ?_
    obtain ⟨w, hw, hd⟩ := hj z hz
    obtain ⟨i, hi, hd'⟩ := hN z
    refine ⟨i, Finset.mem_filter.2 ⟨hi, w, hw, ?_⟩, hd'.le⟩
    have := dist_triangle_left (netPoint i) w z
    linarith
  · obtain ⟨i, hi, hd⟩ := (cell_iff y a F n j ω').1 hj z hz
    obtain ⟨w, hw, hd'⟩ := (Finset.mem_filter.1 hi).2
    refine ⟨w, by rwa [hl], ?_⟩
    have := dist_triangle z (netPoint i) w
    linarith

end CriticalFK.P1652
