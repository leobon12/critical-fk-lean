import CriticalFK.P1278Piece
import CriticalFK.P1205Plan

/-! P1278: `P1205.Gap2`, every slot of the signed disk system is fresh given the outside record. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1278
open S10 P38 P203 P1205 P1167 P1165 P1084

variable {χ : ℕ → Window → PlaneTest}

/-- The field raised to the datum of the slot. -/
abbrev slotLift (U : Window) (c : ℝ) (n : ℕ) (h : Fld U) : Fld U :=
  P1205.normal U (slotWall U c n h) h

theorem measurable_slotWall (hF : S43.U6_1a) {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) (n : ℕ) :
    Measurable (slotWall U c n) :=
  (P208.measurable_selectedWall n).comp
    ((measurable_signedDiskSystem hF.1 hU.2).comp measurable_prodMk_left)

theorem measurable_slotLift (hF : S43.U6_1a) {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) (n : ℕ) :
    Measurable (slotLift U c n) := by
  have hp : Measurable fun h : Fld U => (slotWall U c n h, h) :=
    (measurable_slotWall hF hU c n).prodMk measurable_id
  intro E hE
  have h1 : MeasurableSet {p : S10.Wall × Fld U | P1205.normal U p.1 p.2 ∈ E} :=
    measurable_normal U hE
  exact hp h1

/-- The statement for one slot. -/
def SlotFresh (χ : ℕ → Window → PlaneTest) (U : Window) (c : ℝ) (n : ℕ) (M : Measure (Fld U)) :
    Prop := IsFresh χ (slotWall U c n) (slotLift U c n) (count U c) M

/-- An empty slot. -/
theorem fresh_zero (hF : S43.U6_1a) (hχ : IsCut χ) {U : Window} (hU : S43.BoundedDisk U) (c : ℝ)
    (n : ℕ) : SlotFresh χ U c n 0 := by
  have h0 : (0 : Measure (Fld U)) = Measure.sum fun _ : Empty => (0 : Measure (Fld U)) := by simp
  have : IsFiniteMeasure (Measure.sum fun _ : Empty => (0 : Measure (Fld U))) := by
    rw [← h0]; infer_instance
  rw [h0]
  exact isFresh_sum hF hχ hU.2 (measurable_slotWall hF hU c n) (measurable_slotLift hF hU c n)
    (by rw [← h0]; simp) fun j => j.elim

/-- The slot of a non-empty address. -/
theorem fresh_node (hF : S43.U6_1a) (hχ : IsCut χ) (hN : NodeFresh χ) {U : Window}
    (hU : S43.BoundedDisk U) (m : ℤ) (i : ℕ) (t : List ℕ) :
    SlotFresh χ U (integerHeight m) (Encodable.encode (i :: t))
      ((gffLaw U fun _ => integerHeight m).restrict
        {h | (signedDiskSystem U (integerHeight m) h (Encodable.encode (i :: t))).isSome}) := by
  have := P201.gff_prob hU.2 (integerHeight m)
  have hsum := slot_sum hF hU m i t
  have hfin : IsFiniteMeasure (Measure.sum fun j : ℤ =>
      (gffLaw U fun _ => integerHeight m).restrict (part U (integerHeight m) (i :: t) j)) := by
    rw [← hsum]; infer_instance
  rw [hsum]
  refine isFresh_sum hF hχ hU.2 (measurable_slotWall hF hU _ _) (measurable_slotLift hF hU _ _)
    (Measure.ae_sum_iff.2 fun j => ?_) (piece hF hχ hN hU m i t)
  have ha : ∀ᵐ h ∂(gffLaw U fun _ => integerHeight m).restrict
      (part U (integerHeight m) (i :: t) j), ActiveNode U (integerHeight m) h (i :: t) :=
    (ae_restrict_mem (measurableSet_part hF U _ i t j)).mono fun h hh => hh.1
  filter_upwards [inner_slot (ae_restrict_of_ae (ae_facts hF hU _)) ha hU] with h hi
  rw [hi]
  exact node_domain_subset_root U _ h (i :: t)

theorem fresh_empty (hF : S43.U6_1a) (hχ : IsCut χ) {U : Window} (hU : S43.BoundedDisk U) (c : ℝ)
    (n : ℕ) (h : ∀ h : Fld U, signedDiskSystem U c h n = none) :
    SlotFresh χ U c n ((gffLaw U fun _ => c).restrict {h | (signedDiskSystem U c h n).isSome}) := by
  have he : {h : Fld U | (signedDiskSystem U c h n).isSome} = ∅ :=
    eq_empty_of_forall_notMem fun k hk => by
      have hk' : (signedDiskSystem U c k n).isSome := hk
      rw [h k] at hk'
      exact absurd hk' (by simp)
  rw [he, Measure.restrict_empty]
  exact fresh_zero hF hχ hU c n

theorem fresh_slot (hF : S43.U6_1a) (hχ : IsCut χ) (hN : NodeFresh χ) {U : Window}
    (hU : S43.BoundedDisk U) (m : ℤ) (n : ℕ) :
    SlotFresh χ U (integerHeight m) n ((gffLaw U fun _ => integerHeight m).restrict
      {h | (signedDiskSystem U (integerHeight m) h n).isSome}) := by
  cases hd : Encodable.decode₂ (List ℕ) n with
  | none => exact fresh_empty hF hχ hU _ n fun h => by simp only [signedDiskSystem, hd]
  | some s =>
    have hs := Encodable.decode₂_eq_some.1 hd
    clear hd
    subst hs
    cases s with
    | nil =>
      refine fresh_empty hF hχ hU _ _ fun h => ?_
      rw [signedDiskSystem_encode]
      exact ite_eq_right fun h => h.1 rfl
    | cons i t => exact fresh_node hF hχ hN hU m i t

theorem Gap2_of : CriticalFK.P1205.Gap2 :=
  fun hF _ hχ hN _ hU m n => fresh_slot hF hχ hN hU m n

end CriticalFK.P1278
