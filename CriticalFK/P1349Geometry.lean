import CriticalFK.P1247Core
import CriticalFK.P1247Defs
import CriticalFK.P1206Walls
import CriticalFK.P209Sphere
import CriticalFK.P209Half
import IGBlueprint.Lib.N27_3FinRead

/-! P1349: a compact set lies in one child of a cell exactly if a connected finite union of rational
discs around it lies in the open set of all children. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory TopologicalSpace IGBlueprint
open IGBlueprint.Lib.N27_3Fin (Rat3 Bq rb mem_Bq exists_rb)
open scoped Classical
namespace CriticalFK.P1349
open S10 P801 P1018 P1065

theorem rb_conn (c : ℚ × ℚ × ℚ) : IsPreconnected (rb c) := (convex_ball _ _).isPreconnected

theorem Bq_union (F F' : Rat3) : points (Bq (F ∪ F')) = points (Bq F) ∪ points (Bq F') := by
  ext z
  simp only [mem_union, mem_Bq, Finset.mem_union, or_and_right, exists_or]

theorem Bq_single (c : ℚ × ℚ × ℚ) : points (Bq {c}) = rb c := by
  ext z; simp [mem_Bq]

theorem isOpen_rb (c : ℚ × ℚ × ℚ) : IsOpen (rb c) := by
  rw [← Bq_single]; exact (Bq {c}).isOpen

/-- A compact set in an open connected set lies in a connected finite union of rational discs. -/
theorem exists_conn {O K : Set ℂ} (hO : IsOpen O) (hc : IsPreconnected O) (hne : O.Nonempty)
    (hK : IsCompact K) (hKO : K ⊆ O) :
    ∃ F : Rat3, IsConnected (points (Bq F)) ∧ K ⊆ points (Bq F) ∧ points (Bq F) ⊆ O := by
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨c₀, h1, h2⟩ := exists_rb hO hz₀
  let I := {F : Rat3 // z₀ ∈ points (Bq F) ∧ IsPreconnected (points (Bq F)) ∧ points (Bq F) ⊆ O}
  let i₀ : I := ⟨{c₀}, by rw [Bq_single]; exact ⟨h1, rb_conn _, subset_closure.trans h2⟩⟩
  have : Nonempty I := ⟨i₀⟩
  let A : Set ℂ := ⋃ i : I, points (Bq i.1)
  have hA : IsOpen A := isOpen_iUnion fun i => (Bq i.1).isOpen
  have hOA : O ⊆ A := by
    refine hc.subset_of_closure_inter_subset hA ⟨z₀, hz₀, mem_iUnion.2 ⟨i₀, i₀.2.1⟩⟩ ?_
    rintro z ⟨hz, hzO⟩
    obtain ⟨c, h3, h4⟩ := exists_rb hO hzO
    obtain ⟨w, hw, hwA⟩ := mem_closure_iff.1 hz _ (isOpen_rb c) h3
    obtain ⟨i, hi⟩ := mem_iUnion.1 hwA
    refine mem_iUnion.2 ⟨⟨i.1 ∪ {c}, ?_⟩, ?_⟩
    · rw [Bq_union, Bq_single]
      exact ⟨Or.inl i.2.1, i.2.2.1.union w hi hw (rb_conn c),
        union_subset i.2.2.2 (subset_closure.trans h4)⟩
    · show z ∈ points (Bq (i.1 ∪ {c}))
      rw [Bq_union, Bq_single]; exact Or.inr h3
  obtain ⟨i, hi⟩ := hK.elim_directed_cover (fun i : I => points (Bq i.1))
    (fun i => (Bq i.1).isOpen) (hKO.trans hOA) (fun i j => by
      refine ⟨⟨i.1 ∪ j.1, ?_⟩, ?_, ?_⟩
      · rw [Bq_union]
        exact ⟨Or.inl i.2.1, i.2.2.1.union z₀ i.2.1 j.2.1 j.2.2.1, union_subset i.2.2.2 j.2.2.2⟩
      · show points (Bq i.1) ⊆ points (Bq (i.1 ∪ j.1)); rw [Bq_union]; exact subset_union_left
      · show points (Bq j.1) ⊆ points (Bq (i.1 ∪ j.1)); rw [Bq_union]; exact subset_union_right)
  exact ⟨i.1, ⟨⟨z₀, i.2.1⟩, i.2.2.1⟩, hi, i.2.2.2⟩

theorem side_conn {V : S10.Wall} (hV : V.Valid) (u : Side) :
    (pt ⁻¹' V.side u).Nonempty ∧ IsPreconnected (pt ⁻¹' V.side u) := by
  have hc := (P209.sides hV u).connA
  have ho := P209.side_open hV u
  obtain ⟨n, hn⟩ := P209.exists_rp ho hc.nonempty
  exact ⟨⟨_, hn⟩, P209.preconnected_plane ho hc.isPreconnected⟩

/-- The countable description of `Holds` for a child. -/
def Inner (O D : Window) : Prop :=
  ∃ F : Rat3, (IsConnected (points (Bq F)) ∧ closure (points D) ⊆ points (Bq F)) ∧ Bq F ≤ O

section
variable {S : WallSystem} (hS : ValidSystem false S) {b : ST3.Sphere} {R : S10.Wall} {r : Side}
  (hR : Occurs S R) (hb : b ∉ R.side r) {D : Window}
include hS hR hb

omit hR hb in
theorem childAt_of {Z : S10.Wall} {u : Side} (hZ : DirectChild S R r Z) (hu : Z.side u ⊆ R.side r) :
    pt ⁻¹' Z.side u ⊆ points (childWindow S R r) := by
  intro z hz
  obtain ⟨n, hn⟩ := hZ.1
  exact (P1206.points_child hS R r).superset ⟨n, Z, u, ⟨hn, hZ, hu⟩, hz⟩

/-- A connected set of the first layer lies in one child. -/
theorem conn_in_child {C : Set ℂ} (hC : IsConnected C) (h : C ⊆ points (childWindow S R r)) :
    ∃ Z u, DirectChild S R r Z ∧ Z.side u ⊆ R.side r ∧ pt '' C ⊆ Z.side u := by
  obtain ⟨z₀, hz₀⟩ := hC.nonempty
  obtain ⟨n, Z, u, hZ, hz⟩ := (P1206.points_child hS R r).subset (h hz₀)
  refine ⟨Z, u, hZ.2.1, hZ.2.2, image_subset_iff.2 ?_⟩
  let B : Set ℂ := ⋃ (X : S10.Wall) (o : Side) (_ : DirectChild S R r X ∧ X.side o ⊆ R.side r ∧
    Disjoint (X.side o) (Z.side u)), pt ⁻¹' X.side o
  have hop : ∀ {X : S10.Wall} (o : Side), DirectChild S R r X → IsOpen (pt ⁻¹' X.side o) :=
    fun o hX => (P209.side_open (hS.1 _ hX.1).1 o).preimage OnePoint.continuous_coe
  have hB : IsOpen B := isOpen_iUnion fun X => isOpen_iUnion fun o => isOpen_iUnion fun hX => hop o hX.1
  refine hC.isPreconnected.subset_left_of_subset_union (hop u hZ.2.1) hB ?_ ?_ ⟨z₀, hz₀, hz⟩
  · refine disjoint_left.2 fun z h1 h2 => ?_
    simp only [B, mem_iUnion] at h2
    obtain ⟨X, o, hX, h3⟩ := h2
    exact disjoint_left.1 hX.2.2 h3 h1
  · intro z hzC
    obtain ⟨m, X, o, hX, hzX⟩ := (P1206.points_child hS R r).subset (h hzC)
    by_cases hd : Disjoint (X.side o) (Z.side u)
    · exact Or.inr (mem_iUnion.2 ⟨X, mem_iUnion.2 ⟨o, mem_iUnion.2 ⟨⟨hX.2.1, hX.2.2, hd⟩, hzX⟩⟩⟩)
    · left
      show pt z ∈ Z.side u
      rw [← P1247.child_unique hS hR hb hX.2.1 hX.2.2 hZ.2.1 hZ.2.2 (not_disjoint_iff_nonempty_inter.1 hd)]
      exact hzX

theorem inner_iff (hD : Bornology.IsBounded (points D)) :
    Inner (childWindow S R r) D ↔ P1247.Holds S R r D true := by
  unfold P1247.Holds
  rw [ite_eq_left rfl]
  constructor
  · rintro ⟨F, ⟨h1, h2⟩, h3⟩
    obtain ⟨Z, u, a1, a2, a3⟩ := conn_in_child hS hR hb h1 h3
    exact ⟨Z, u, a1, a2, (image_mono h2).trans a3⟩
  · rintro ⟨Z, u, a1, a2, a3⟩
    have hv := (hS.1 _ a1.1).1
    obtain ⟨h1, h2⟩ := side_conn hv u
    obtain ⟨F, f1, f2, f3⟩ := exists_conn
      ((P209.side_open hv u).preimage OnePoint.continuous_coe) h2 h1 hD.isCompact_closure
      (image_subset_iff.1 a3)
    exact ⟨F, ⟨f1, f2⟩, f3.trans (childAt_of hS a1 a2)⟩

/-- The height is constant on a child. -/
theorem childValue_const (κ : ℕ → ℝ) (c : ℝ) {Z : S10.Wall} {u : Side}
    (hZ : DirectChild S R r Z) (hu : Z.side u ⊆ R.side r) {z z' : ℂ} (hz : pt z ∈ Z.side u)
    (hz' : pt z' ∈ Z.side u) : childValue S R r κ c z = childValue S R r κ c z' := by
  have key : ∀ {y y' : ℂ}, pt y ∈ Z.side u → pt y' ∈ Z.side u → ∀ n,
      (∃ X o, ChildAt S R r n X o ∧ pt y ∈ X.side o) → ∃ X o, ChildAt S R r n X o ∧ pt y' ∈ X.side o := by
    rintro y y' hy hy' n ⟨X, o, hX, hyX⟩
    refine ⟨X, o, hX, ?_⟩
    rw [P1247.child_unique hS hR hb hX.2.1 hX.2.2 hZ hu ⟨_, hyX, hy⟩]
    exact hy'
  have e : (fun n => ∃ X o, ChildAt S R r n X o ∧ pt z ∈ X.side o) =
      fun n => ∃ X o, ChildAt S R r n X o ∧ pt z' ∈ X.side o :=
    funext fun n => propext ⟨key hz hz' n, key hz' hz n⟩
  unfold childValue
  simp only [e]
end
end CriticalFK.P1349
