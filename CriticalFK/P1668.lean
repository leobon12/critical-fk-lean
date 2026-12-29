import CriticalFK.P1641Plan
import CriticalFK.P1651Mesh
import CriticalFK.P1651Balance

/-! P1668: `P1641.Gap2`. Moduli and balances of the rings hold at almost every point of the record space. The events
`P1651.smallEvent` and `P1651.readEvent` are Borel in the stage; the real numbers ε and s are replaced by fractions
1/(n+1), so no projection is needed: the clauses are countable combinations of Borel sets. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1668
open I01 P1641 P1651

/-- All late stages of a record lie in the events S. -/
def Late (S : ℕ → Set Stage) (e : Rec) : Prop := ∀ᶠ j in atTop, e.1 j ∈ S j

theorem late_measurable {S : ℕ → Set Stage} (hS : ∀ j, MeasurableSet (S j)) : Measurable (Late S) := by
  change Measurable fun e : Rec => ∀ᶠ j in atTop, e.1 j ∈ S j
  simp only [eventually_atTop]
  exact Measurable.exists fun N => Measurable.forall fun j => measurable_const.imp
    (measurableSet_setOfPred.1 (stage_measurable j (hS j)))

/-- A set of the family has a small image under the placement of the copy. -/
theorem copy_small {P : ℕ → ℝ} {ν : Measure Rec} {e : Rec} {j : ℕ} {a : S12.Address} {A : Family} {δ ε : ℝ} (hδ : δ < ε)
    (h : e.1 j ∈ smallEvent a [] A δ) {C : Set (ST1.FlagSphere (ST1.representative (e.1 j).1.2.1.1.1).1.val)}
    (hC : C ∈ A (key a [] (e.1 j).1)) : Small ε ((copy P ν).primary.placement e j '' C) := by
  rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
  exact ((congrArg₂ dist (move_cls (e.1 j) p) (move_cls (e.1 j) q)).symm.trans_le (h C hC p hp q hq)).trans_lt hδ

/-- The countable form of `RingMesh`. -/
def MeshB (P : ℕ → ℝ) (e : Rec) : Prop := ∀ n : ℕ,
  (∃ m : ℕ, Late (fun j => smallEvent [] [] (centralSlices (unitFrac m) (P j)) (unitFrac n)) e) ∧
  ∀ a : S12.Address, ∃ m : ℕ, Late (fun j => smallEvent a [] (ringSlices (unitFrac m) (P j)) (unitFrac n)) e

/-- The countable form of `RingBalance` and `SliceBalance`. -/
def BalanceB (P : ℕ → ℝ) (e : Rec) : Prop := ∀ n : ℕ,
  Late (fun j => readEvent [] [] (centralBalanced (unitFrac n) (P j))) e ∧
  ∀ a : S12.Address, Late (fun j => readEvent a [] (ringBalanced (unitFrac n) (P j))) e ∧
    Late (fun j => readEvent a [] (slicesBalanced (unitFrac n) (P j))) e

theorem meshB_measurable (P : ℕ → ℝ) : Measurable (MeshB P) :=
  Measurable.forall fun _ => (Measurable.exists fun _ => late_measurable fun _ => smallEvent_measurable _ _ _ _).and
    (Measurable.forall fun _ => Measurable.exists fun _ => late_measurable fun _ => smallEvent_measurable _ _ _ _)

theorem balanceB_measurable (P : ℕ → ℝ) : Measurable (BalanceB P) :=
  Measurable.forall fun _ => (late_measurable fun _ => readEvent_measurable _ _ _).and
    (Measurable.forall fun _ => (late_measurable fun _ => readEvent_measurable _ _ _).and
      (late_measurable fun _ => readEvent_measurable _ _ _))

section
variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}

theorem scale_ge (hx : IsRawChartExtraction x) : ∀ᶠ j in atTop, 1 ≤ x.primary.scale j :=
  hx.1.1.1.1.eventually_ge_atTop 1

theorem mesh_record (hP : ∀ᶠ j in atTop, 1 ≤ x.primary.scale j) {ω : Ω} (h : RingMesh x.primary ω) :
    MeshB x.primary.scale (record x ω) := by
  intro n
  obtain ⟨⟨s,hs,hev⟩,h2⟩ := h (unitFrac n) (unitFrac_pos n)
  refine ⟨?_,fun a => ?_⟩
  · obtain ⟨m,hm⟩ := exists_unitFrac hs
    refine ⟨m,?_⟩
    filter_upwards [hev, hP] with j hj h1
    refine mem_of_small (p := x.primary) (ω := ω) ?_
    rintro C ⟨lo,hi,h4,rfl⟩
    exact hj lo hi (h4.trans (mul_le_mul_of_nonneg_right hm.le (by linarith)))
  · obtain ⟨s,hs,hev⟩ := h2 a
    obtain ⟨m,hm⟩ := exists_unitFrac hs
    refine ⟨m,?_⟩
    filter_upwards [hev, hP] with j hj h1
    refine mem_of_small (p := x.primary) (ω := ω) ?_
    rintro C ⟨l,z,e,h5,h6,lo,hi,h4,rfl⟩
    exact hj l z e ((state_key a [] _ l).symm.trans h5) h6 lo hi
      (h4.trans (mul_le_mul_of_nonneg_right hm.le (by linarith)))

theorem balance_record {ω : Ω} (h1 : RingBalance x.primary ω) (h2 : SliceBalance x.primary ω) :
    BalanceB x.primary.scale (record x ω) := by
  intro n
  obtain ⟨h3,h4⟩ := h2 (unitFrac n) (unitFrac_pos n)
  exact ⟨h3.mono fun j hj => (centralBalanced_key _ _ (x.primary.finite j ω)).mpr hj,
    fun a => ⟨h1 a (unitFrac n) (unitFrac_pos n),h4 a⟩⟩

theorem mesh_copy {e : Rec} (h : MeshB x.primary.scale e) : RingMesh (rebuilt x).primary e := by
  intro ε hε
  obtain ⟨n,hn⟩ := exists_unitFrac hε
  obtain ⟨⟨m,hm⟩,h2⟩ := h n
  refine ⟨⟨unitFrac m,unitFrac_pos m,?_⟩,fun a => ?_⟩
  · filter_upwards [hm] with j hj lo hi h4
    exact copy_small hn hj ⟨lo,hi,h4,rfl⟩
  · obtain ⟨m,hm⟩ := h2 a
    refine ⟨unitFrac m,unitFrac_pos m,?_⟩
    filter_upwards [hm] with j hj l z w h5 h6 lo hi h4
    exact copy_small hn hj ⟨l,z,w,(state_key a [] _ l).trans h5,h6,lo,hi,h4,rfl⟩

theorem ringBalance_copy (hP : ∀ᶠ j in atTop, 1 ≤ x.primary.scale j) {e : Rec} (h : BalanceB x.primary.scale e) :
    RingBalance (rebuilt x).primary e := by
  intro a ε hε
  obtain ⟨n,hn⟩ := exists_unitFrac hε
  filter_upwards [((h n).2 a).1, hP] with j hj h1 w hw side runs hs
  exact (hj w hw side runs hs).trans_le (frac_mul_le hn h1)

theorem sliceBalance_copy (hP : ∀ᶠ j in atTop, 1 ≤ x.primary.scale j) {e : Rec} (h : BalanceB x.primary.scale e) :
    SliceBalance (rebuilt x).primary e := by
  intro ε hε
  obtain ⟨n,hn⟩ := exists_unitFrac hε
  refine ⟨?_,fun a => ?_⟩
  · filter_upwards [(h n).1, hP] with j hj h1 lo hi h5 h6
    have h7 : panelBalanced _ _ _ := (centralBalanced_key (unitFrac n) (x.primary.scale j) (e.1 j).1).mp hj
    exact (h7 lo hi h5 h6).trans_le (frac_mul_le hn h1)
  · filter_upwards [((h n).2 a).2, hP] with j hj h1 w hw side runs hs lo hi h5 h6
    exact (hj w hw side runs hs lo hi h5 h6).trans_le (frac_mul_le hn h1)
end

/-- **`P1641.Gap2`**: moduli and balances of the rings of the copy. -/
theorem Gap2_of : CriticalFK.P1641.Gap2 := by
  intro Ω _ x hx
  have hP := scale_ge hx
  have hM : ExplorationMesh x.primary := mesh_of_surface (κ := .free) hx
  filter_upwards [ae_rebuilt' hx ((meshB_measurable _).and (balanceB_measurable _))
    (hM.mono fun ω h => ⟨mesh_record hP h.2.2.1,balance_record h.2.2.2.1 h.2.2.2.2⟩)] with e h
  exact ⟨mesh_copy h.1,ringBalance_copy hP h.2,sliceBalance_copy hP h.2⟩

end CriticalFK.P1668
