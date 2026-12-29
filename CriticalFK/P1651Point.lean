import CriticalFK.P1651Key
import CriticalFK.P1651Dense
import CriticalFK.P1382Plan

/-! P1651: a clause which is read, sample by sample, from tails of countably many Borel events of the stages passes to
every recoupling (`transfers_point`); events of the two kinds "small" and "reader of the key". -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1651
open I01 P1641

/-- All sets of the family `A (key)` have diameter at most δ in the placement. -/
def smallEvent (a b : S12.Address) (A : (v : Key) → Set (Set (ST1.FlagSphere v.1.map.1.val))) (δ : ℝ) : Set Stage :=
  {s | ∀ C ∈ A (key a b s.1), ∀ p ∈ C, ∀ q ∈ C, dist (move (cls s.1) s p) (move (cls s.1) s q) ≤ δ}

theorem smallEvent_measurable (a b : S12.Address)
    (A : (v : Key) → Set (Set (ST1.FlagSphere v.1.map.1.val))) (δ : ℝ) : MeasurableSet (smallEvent a b A δ) := by
  have e : smallEvent a b A δ = ⋃ v : Key, {s | key a b s.1 = v} ∩
      {s | ∀ C ∈ A v, ∀ p ∈ C, ∀ q ∈ C, dist (move v.1 s p) (move v.1 s q) ≤ δ} := by
    ext s
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro h
      exact ⟨key a b s.1,rfl,h⟩
    · rintro ⟨v,h1,h2⟩
      subst h1
      exact h2
  rw [e]
  exact MeasurableSet.iUnion fun v => (measurable_fst
    (measurableSet_setOfPred.2 (key_reader a b fun w => w = v))).inter (class_family_measurable v.1 (A v) δ)

/-- A property of the key. -/
def readEvent (a b : S12.Address) (W : Key → Prop) : Set Stage := {s | W (key a b s.1)}

theorem readEvent_measurable (a b : S12.Address) (W : Key → Prop) : MeasurableSet (readEvent a b W) :=
  measurable_fst (measurableSet_setOfPred.2 (key_reader a b W))

section
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {j : ℕ} {a b : S12.Address}
    {A : (v : Key) → Set (Set (ST1.FlagSphere v.1.map.1.val))} {δ ε : ℝ}

theorem mem_of_small (h : ∀ C ∈ A (key a b (p.finite j ω)), Small δ (p.placement ω j '' C)) :
    part p ω j ∈ smallEvent a b A δ := by
  intro C hC x hx y hy
  exact (congrArg₂ dist (move_part p ω j x) (move_part p ω j y)).trans_le
    (h C hC _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy)).le

theorem small_of_mem (hδ : δ < ε) (h : part p ω j ∈ smallEvent a b A δ)
    {C : Set (ST1.FlagSphere (ST1.representative (p.finite j ω).2.1.1.1).1.val)}
    (hC : C ∈ A (key a b (p.finite j ω))) : Small ε (p.placement ω j '' C) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact ((congrArg₂ dist (move_part p ω j x) (move_part p ω j y)).symm.trans_le (h C hC x hx y hy)).trans_lt hδ
end

/-! Rational constants. -/

def unitFrac (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem unitFrac_pos (n : ℕ) : 0 < unitFrac n := Nat.one_div_pos_of_nat

theorem exists_unitFrac {ε : ℝ} (h : 0 < ε) : ∃ n, unitFrac n < ε := exists_nat_one_div_lt h

theorem time_nonneg {P : ℝ} (h : 1 ≤ P) : 0 ≤ F05.peelingTime P :=
  div_nonneg (mul_nonneg (by positivity) (by linarith)) (Real.log_nonneg h)

theorem scale_large {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x) :
    ∀ᶠ j in atTop, 1 ≤ x.primary.scale j := by
  cases κ with
  | free => exact hx.1.1.1.1.eventually_ge_atTop 1
  | unit n =>
    refine Eventually.of_forall fun j => ?_
    rw [hx.1.2.1]
    exact one_le_two.trans (le_max_left _ _)

theorem mesh_of_surface {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω}
    (hx : IsSurface κ x) : ExplorationMesh x.primary := by
  cases κ with
  | free => exact hx.1.1.1.2.2.2.2.2.2.2.2.1
  | unit n => exact hx.1.2.2.2.2.2.2.2.2.2.1

theorem requests_of_surface {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω}
    (hx : IsSurface κ x) : PrimaryRequests x.primary := by
  cases κ with
  | free => exact hx.1.1.1.2.2.2.2.2.2.2.2.2.2.1
  | unit n => exact hx.1.2.2.2.2.2.2.2.2.2.2.2.1

/-- What a recoupling keeps of one sample: the limit, and all tails of the events S. -/
def Keeps {I : Type} (S : I → ℝ → Set Stage) {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (p : PrimaryData Ω) (ω : Ω) (q : PrimaryData Ω') (ω' : Ω') : Prop :=
  (∀ᶠ j in atTop, 1 ≤ p.scale j) ∧ (∀ᶠ j in atTop, 1 ≤ q.scale j) ∧ q.limit ω' = p.limit ω ∧
  ∀ i, (∀ᶠ j in atTop, part p ω j ∈ S i (p.scale j)) → ∀ᶠ j in atTop, part q ω' j ∈ S i (q.scale j)

theorem transfers_point (c : ∀ (Ω : Type) [MeasurableSpace Ω], PrimaryData Ω → Ω → Prop) {I : Type} [Encodable I]
    (S : I → ℝ → Set Stage) (hS : ∀ i P, MeasurableSet (S i P))
    (hc : ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x →
      ∀ᵐ ω ∂x.primary.law, c Ω x.primary ω)
    (step : ∀ (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω'] (p : PrimaryData Ω) (ω : Ω)
      (q : PrimaryData Ω') (ω' : Ω'), Keeps S p ω q ω' → c Ω p ω → c Ω' q ω') :
    P1382.Transfers fun Ω _ y => ∀ᵐ ω ∂y.primary.law, c Ω y.primary ω := by
  intro κ Ω _ x hx _
  let T : ℕ → ℕ → Set P1382.StagePart := fun n i =>
    match (Encodable.decode n : Option I) with
    | some a => S a (x.primary.scale i)
    | none => univ
  have hT : ∀ n i, @MeasurableSet _ (@Prod.instMeasurableSpace _ _ _ P1382.pairMeasurable) (T n i) := by
    intro n i
    simp only [T]
    cases (Encodable.decode n : Option I) with
    | none => exact @MeasurableSet.univ _ (@Prod.instMeasurableSpace _ _ _ P1382.pairMeasurable)
    | some a => exact hS a _
  refine ⟨P1382.tailEvents x T,P1382.tailEvents_valid (P1382.stage_measurable hx) hT,fun Ω' _ y r hf => ?_⟩
  have hsc : ∀ j, y.primary.scale j = x.primary.scale (r j) := fun j => congrFun hf.2.2.1 j
  obtain ⟨π,h1,h2,h3,h4⟩ := P1382.tail_transfer hf
  filter_upwards [h4, P1382.ae_limit h1 h2 (hc κ Ω x hx)] with ω h5 h6
  refine step Ω Ω' x.primary (π ω) y.primary ω ⟨scale_large hx,?_,(h3 ω).1,fun i hi => ?_⟩ h6
  · simp only [hsc]
    exact hf.1.tendsto_atTop.eventually (scale_large hx)
  · have h7 := h5 (Encodable.encode i)
    simp only [T, Encodable.encodek] at h7
    refine (h7 hi).mono fun j hj => ?_
    rw [hsc]
    exact hj

end CriticalFK.P1651
