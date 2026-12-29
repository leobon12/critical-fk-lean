import CriticalFK.P537Geometry
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P537
open I01

def regions {B : ℕ} (r : S12.Retention B ST1.Sphere) (i : ℕ) : Set ST1.Sphere :=
  r.pieces i ∪ r.star i

def noBuffers : S12.PrivateBuffers 0 ST1.Sphere := ⟨Fin.elim0, Fin.elim0, Fin.elim0⟩

/-- Mesh is imposed only on pieces which touch the specified region. -/
def MeshNear (R : ℕ → Set ST1.Sphere) (V : Set ST1.Sphere) (δ : ℝ) : Prop :=
  ∀ i, (R i ∩ V).Nonempty → ∀ x ∈ R i, ∀ y ∈ R i, dist x y < δ

def SmallNear {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (ω : Ω) (h : ℕ) (m : MosaicMarks) (V : Set ST1.Sphere) (δ : ℝ) : Prop :=
  MeshNear (regions (limitRetention p noBuffers ω h m)) V δ ∧
    ∀ᶠ j in atTop, MeshNear (regions (finiteRetention p noBuffers j ω h m)) V δ

/-- The full star is inside the reserve; consequently its assignment to any
protected set outside that reserve is `none`, including at the finite level. -/
def StrongReserve {B : ℕ} (r : S12.Retention B ST1.Sphere)
    (U : Set ST1.Sphere) : Prop :=
  ∃ i, r.terminal i = true ∧ regions r i ⊆ U ∧
    0 < r.perimeter i ∧ 0 < r.area i ∧ r.area i < ⊤

def Reserve {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (ω : Ω) (h : ℕ) (m : MosaicMarks) (U : Set ST1.Sphere) : Prop :=
  StrongReserve (limitRetention p noBuffers ω h m) U ∧
    ∀ᶠ j in atTop, StrongReserve (finiteRetention p noBuffers j ω h m) U

def OptionalReserve {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (ω : Ω) (h : ℕ) (m : MosaicMarks) : Option (Set ST1.Sphere) → Prop
  | none => True
  | some U => Reserve p ω h m U

/-- Positive finite mark support, always with the actual eventual validity. -/
def Supported {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (ω : Ω)
    (P : ℕ → MosaicMarks → Prop) : Prop :=
  ∃ h : ℕ, ∃ A : Set MosaicMarks,
    MeasurableSet A ∧ S12.positiveChartSupport mosaicMarkLaw A ∧
      ∀ m ∈ A, eventuallyAdmissible p ω h m ∧ P h m

theorem Supported.mono {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}
    {P Q : ℕ → MosaicMarks → Prop} (h : Supported p ω P)
    (hpq : ∀ h m, P h m → Q h m) : Supported p ω Q := by
  obtain ⟨h, A, hm, hp, hh⟩ := h
  exact ⟨h, A, hm, hp, fun m hm => ⟨(hh m hm).1, hpq h m (hh m hm).2⟩⟩

theorem SmallNear.mono {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}
    {ω : Ω} {h : ℕ} {m : MosaicMarks} {U V : Set ST1.Sphere} {δ : ℝ}
    (hs : SmallNear p ω h m V δ) (hUV : U ⊆ V) : SmallNear p ω h m U δ := by
  have mono : ∀ R, MeshNear R V δ → MeshNear R U δ := by
    intro R hR i hi
    exact hR i (hi.mono (inter_subset_inter_right _ hUV))
  exact ⟨mono _ hs.1, hs.2.mono fun _ hj => mono _ hj⟩

def protectedUnion {B : ℕ} (b : S12.PrivateBuffers B ST1.Sphere) : Set ST1.Sphere :=
  ⋃ a, b.protection a

def Margin {B : ℕ} (b : S12.PrivateBuffers B ST1.Sphere) (δ : ℝ) : Prop :=
  ∀ a x, x ∈ b.protection a → ∀ y, dist y x < δ → y ∈ b.buffer a

theorem protected_compact {B : ℕ} {b : S12.PrivateBuffers B ST1.Sphere}
    (hb : b.Separated) : IsCompact (protectedUnion b) :=
  isCompact_iUnion fun a => (hb.1 a).2.1

theorem exists_margin {B : ℕ} {b : S12.PrivateBuffers B ST1.Sphere}
    (hb : b.Separated) : ∃ δ > 0, Margin b δ := by
  have H : ∀ a, ∃ δ > 0, Metric.thickening δ (b.protection a) ⊆ b.buffer a := by
    intro a
    exact (hb.1 a).2.1.exists_thickening_subset_open (hb.1 a).2.2.1
      (hb.1 a).2.2.2.2
  choose d hd hsub using H
  have hex : ∀ s : Finset (Fin B), ∃ δ > 0, ∀ a ∈ s, δ ≤ d a := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert a s ha ih =>
        obtain ⟨e, he, hle⟩ := ih
        refine ⟨min (d a) e, lt_min (hd a) he, ?_⟩
        intro c hc
        rcases Finset.mem_insert.mp hc with rfl | hc
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (hle c hc)
  obtain ⟨δ, hδ, hδd⟩ := hex Finset.univ
  refine ⟨δ, hδ, ?_⟩
  intro a x hx y hy
  exact hsub a (Metric.mem_thickening_iff.mpr
    ⟨x, hx, hy.trans_le (hδd a (Finset.mem_univ a))⟩)

theorem patchAssignment_some {B : ℕ} (b : S12.PrivateBuffers B ST1.Sphere)
    (R : Set ST1.Sphere) (a : Fin B)
    (h : patchAssignment b R = some a) : (R ∩ b.protection a).Nonempty := by
  simpa [patchAssignment] using List.find?_some h

theorem patchAssignment_none {B : ℕ} (b : S12.PrivateBuffers B ST1.Sphere)
    (R : Set ST1.Sphere) (h : ∀ a, ¬ (R ∩ b.protection a).Nonempty) :
    patchAssignment b R = none := by
  simp [patchAssignment, List.find?_eq_none, h]

theorem complete_of_mesh {B : ℕ} (b : S12.PrivateBuffers B ST1.Sphere)
    (r : S12.Retention B ST1.Sphere) (hb : b.Separated) {δ : ℝ}
    (hm : Margin b δ) (hmesh : MeshNear (regions r) (protectedUnion b) δ)
    (ha : ∀ i, r.assignment i = patchAssignment b (regions r i)) : r.Complete b := by
  have inside : ∀ i a, (regions r i ∩ b.protection a).Nonempty →
      regions r i ⊆ b.buffer a := by
    intro i a hi y hy
    obtain ⟨x, hx, hxa⟩ := hi
    exact hm a x hxa y (hmesh i ⟨x, hx, mem_iUnion.mpr ⟨a, hxa⟩⟩ y hy x hx)
  have unique : ∀ i a c, (regions r i ∩ b.protection a).Nonempty →
      (regions r i ∩ b.protection c).Nonempty → a = c := by
    intro i a c ha hc
    by_contra hne
    obtain ⟨x, hx, hxa⟩ := ha
    exact Set.disjoint_left.mp (hb.2 a c hne) (inside i a ⟨x, hx, hxa⟩ hx)
      (inside i c hc hx)
  constructor
  · intro i a hi
    rw [ha]
    have hs : (patchAssignment b (regions r i)).isSome := by
      rw [patchAssignment, List.find?_isSome]
      refine ⟨a, List.mem_finRange a, ?_⟩
      exact decide_eq_true (show (regions r i ∩ b.protection a).Nonempty from hi)
    cases he : patchAssignment b (regions r i) with
    | none => simp [he] at hs
    | some c =>
        have hac := unique i a c hi (patchAssignment_some b _ c he)
        simpa [hac]
  · intro i a hi
    exact inside i a (patchAssignment_some b _ a ((ha i).symm.trans hi))

theorem strongReserve_of_disjoint {B : ℕ} (b : S12.PrivateBuffers B ST1.Sphere)
    (r : S12.Retention B ST1.Sphere) (U : Set ST1.Sphere)
    (hu : Disjoint U (protectedUnion b)) (hr : StrongReserve r U)
    (ha : ∀ i, r.assignment i = patchAssignment b (regions r i)) : r.Reservoir U := by
  obtain ⟨i, ht, hU, hp, hA, hfin⟩ := hr
  refine ⟨i, ht, ?_, fun x hx => hU (Or.inl hx), hp, hA, hfin⟩
  rw [ha]
  apply patchAssignment_none
  intro a ⟨x, hx, hxa⟩
  exact Set.disjoint_left.mp hu (hU hx) (mem_iUnion.mpr ⟨a, hxa⟩)

theorem SmallNear.complete {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}
    {ω : Ω} {h : ℕ} {m : MosaicMarks} {B : ℕ}
    {b : S12.PrivateBuffers B ST1.Sphere} (hb : b.Separated) {δ : ℝ}
    (hm : Margin b δ) (hs : SmallNear p ω h m (protectedUnion b) δ) :
    (limitRetention p b ω h m).Complete b ∧
      ∀ᶠ j in atTop, (finiteRetention p b j ω h m).Complete b := by
  constructor
  · exact complete_of_mesh b _ hb hm hs.1 (fun _ => rfl)
  · exact hs.2.mono fun j hj => complete_of_mesh b _ hb hm hj (fun _ => rfl)

theorem Reserve.reservoir {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}
    {ω : Ω} {h : ℕ} {m : MosaicMarks} {B : ℕ}
    (b : S12.PrivateBuffers B ST1.Sphere) {U : Set ST1.Sphere}
    (hu : Disjoint U (protectedUnion b)) (hr : Reserve p ω h m U) :
    (limitRetention p b ω h m).Reservoir U ∧
      ∀ᶠ j in atTop, (finiteRetention p b j ω h m).Reservoir U := by
  constructor
  · exact strongReserve_of_disjoint b _ U hu hr.1 (fun _ => rfl)
  · exact hr.2.mono fun j hj => strongReserve_of_disjoint b _ U hu hj (fun _ => rfl)

end CriticalFK.P537
