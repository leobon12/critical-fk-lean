import CriticalFK.P1278Base
import CriticalFK.P1205Lift

/-! P1278: the slot is cut by the number of periods in its shift; raising the field by
these periods gives the event without shift, at another boundary height. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1278
open S10 P38 P203 P1205 P1167 P1165 P1084

/-- The number of periods is the only one which reads the datum. -/
theorem turns_eq {U : Window} {W : S10.Wall} {h : Fld U} (hB : S43.BoundedDisk (inner W)) {k : ℤ}
    (hk : ReadsAt U W h k) : turns U W h = k := by
  have h0 : ReadsAt U W h (turns U W h) :=
    (Nat.find_spec (turns_ex U W h)).resolve_right fun h' =>
      h' (Encodable.encode k) (by rw [dec_encode]; exact hk)
  have h1 := h0.2.1.unique hB hk.2.1
  have h2 : ((turns U W h : ℤ) : ℝ) * commonPeriod = k * commonPeriod := by linarith
  exact_mod_cast mul_right_cancel₀ commonPeriod_pos.ne' h2

theorem integerHeight_period (m j : ℤ) :
    integerHeight (m + 4 * j) = integerHeight m + (j : ℝ) * commonPeriod := by
  unfold integerHeight commonPeriod
  push_cast
  ring

/-- The part of the slot whose shift is `j` periods. -/
def part (U : Window) (c : ℝ) (s : List ℕ) (j : ℤ) : Set (Fld U) :=
  {h | ActiveNode U c h s ∧ nodeShift U c h s = (j : ℝ) * commonPeriod}

theorem measurable_nodeShift (hF : S43.U6_1a) (U : Window) (c : ℝ) (i : ℕ) (t : List ℕ) :
    Measurable fun h : Fld U => nodeShift U c h (i :: t) := by
  have hst (s : List ℕ) : Measurable fun h : Fld U => nodeState U c h s :=
    (measurable_nodeState hF.1 U s).comp measurable_prodMk_left
  have ha := (hst t).snd
  have hb := (hst (i :: t)).snd
  exact ((measurable_of_countable fun n : ℤ => integerHeight (n % 4)).comp
    ((ha.add hb).div_const (2 * heightGap)).floor).sub ((ha.add hb).div_const 2)

theorem measurableSet_part (hF : S43.U6_1a) (U : Window) (c : ℝ) (i : ℕ) (t : List ℕ) (j : ℤ) :
    MeasurableSet (part U c (i :: t) j) :=
  MeasurableSet.inter (measurable_prodMk_left (measurableSet_activeNode hF.1 U (i :: t)))
    (measurable_nodeShift hF U c i t (measurableSet_singleton _))

/-- Raising by `j` periods removes the shift. -/
theorem part_shift {U : Window} {c : ℝ} {h : Fld U} (j : ℤ)
    (hh : ∀ s, ActiveNode U c h s →
      HeightCompatible ((j : ℝ) * commonPeriod) (nodeState U c h s).1 (nodeState U c h s).2
        (restrictField (nodeState U c h s).1 h)) (i : ℕ) (t : List ℕ) :
    (ActiveNode U (c + (j : ℝ) * commonPeriod) (fieldHeightEquiv U ((j : ℝ) * commonPeriod) h)
        (i :: t) ∧ nodeShift U (c + (j : ℝ) * commonPeriod)
          (fieldHeightEquiv U ((j : ℝ) * commonPeriod) h) (i :: t) = 0) ↔
      h ∈ part U c (i :: t) j := by
  have h1 := heightCompatible_tree hh (i :: t)
  have h2 := heightCompatible_tree hh t
  have key (ha : ActiveNode U c h (i :: t)) : nodeShift U (c + (j : ℝ) * commonPeriod)
      (fieldHeightEquiv U ((j : ℝ) * commonPeriod) h) (i :: t) =
        nodeShift U c h (i :: t) - (j : ℝ) * commonPeriod := by
    show integerHeight (nodeWall U (c + (j : ℝ) * commonPeriod) _ (i :: t)).level - _ / 2 =
      integerHeight (nodeWall U c h (i :: t)).level - _ / 2 - _
    rw [nodeWall_period j hh (i :: t) ha, h1.2 ha, h2.2 ha.1]
    ring
  constructor
  · rintro ⟨ha, hs⟩
    have ha' := h1.1.1 ha
    rw [key ha'] at hs
    exact ⟨ha', sub_eq_zero.1 hs⟩
  · rintro ⟨ha, hs⟩
    exact ⟨h1.1.2 ha, by rw [key ha, hs, sub_self]⟩

variable {χ : ℕ → Window → PlaneTest}

/-- The slot on one part. -/
theorem piece (hF : S43.U6_1a) (hχ : IsCut χ) (hN : NodeFresh χ) {U : Window}
    (hU : S43.BoundedDisk U) (m : ℤ) (i : ℕ) (t : List ℕ) (j : ℤ) :
    Piece χ (slotWall U (integerHeight m) (Encodable.encode (i :: t)))
      (fun h => normal U (slotWall U (integerHeight m) (Encodable.encode (i :: t)) h) h)
      (count U (integerHeight m))
      ((gffLaw U fun _ => integerHeight m).restrict (part U (integerHeight m) (i :: t) j)) := by
  have hb := base hF hχ hN hU (m + 4 * j) i t
  rw [integerHeight_period] at hb
  set c := integerHeight m with hc
  set d := (j : ℝ) * commonPeriod with hd
  have hmap := gff_map_fieldHeightEquiv (LQGMetric.zbAdmissible_of_isBounded hU.2) c d
  have hcomp := s43_ae_node_heightCompatible hF hU c d
  have hZ : (fieldHeightEquiv U d) ⁻¹' {h | ActiveNode U (c + d) h (i :: t) ∧
      nodeShift U (c + d) h (i :: t) = 0} =ᵐ[gffLaw U fun _ => c] part U c (i :: t) j := by
    filter_upwards [hcomp] with h hh
    exact propext (part_shift j hh i t)
  rw [← hmap, (fieldHeightEquiv U d).restrict_map, Measure.restrict_congr_set hZ] at hb
  have hper : ∀ᵐ h ∂(gffLaw U fun _ => c).restrict (part U c (i :: t) j),
      signedDiskSystem U (c + d) (fieldHeightEquiv U d h) = signedDiskSystem U c h :=
    ae_restrict_of_ae ((ae_signedDiskSystem_periods hF hU c).mono fun h hh => hh j)
  refine hb.pull (fieldHeightEquiv U d) ?_ ?_ ?_
  · filter_upwards [hper] with h hh
    unfold slotWall
    rw [hh]
  · filter_upwards [ae_restrict_mem (measurableSet_part hF U c i t j),
      ae_restrict_of_ae (ae_facts hF hU c),
      ae_restrict_of_ae (ae_all_node_properties hF.1 (measurableLocal_level P1223.measurable_good)
        (fun V hV c => ae_level P1223.ae_good hV c) hU c)] with h hp hf hl
    have hn := List.cons_ne_nil i t
    have hj := hf.jordan ⟨_, hn, hp.1⟩
    have hB := hf.disk _ hp.1
    have hi := (inner_nodeWall hU hn hp.1 hB hj).2.2
    have hdt := (innerDatum_nodeWall hU hf.good.steps hp.1 hB hj).1
    have ht : turns U (slotWall U c (Encodable.encode (i :: t)) h) h = j := by
      rw [slot_node hn hp.1]
      refine turns_eq (by rw [hi]; exact hB) ⟨?_, ?_⟩
      · rw [hi]; exact node_domain_subset_root U c h (i :: t)
      · rw [hi, hdt, hp.2, add_sub_cancel_right]
        exact hl _ hp.1
    unfold P1205.normal
    rw [ht]
  · filter_upwards [hper] with h hh
    unfold count
    rw [hh]

/-- The slot is the union of its parts. -/
theorem slot_sum (hF : S43.U6_1a) {U : Window} (hU : S43.BoundedDisk U) (m : ℤ) (i : ℕ)
    (t : List ℕ) :
    (gffLaw U fun _ => integerHeight m).restrict
      {h | (signedDiskSystem U (integerHeight m) h (Encodable.encode (i :: t))).isSome} =
    Measure.sum fun j : ℤ => (gffLaw U fun _ => integerHeight m).restrict
      (part U (integerHeight m) (i :: t) j) := by
  set c := integerHeight m with hc
  rw [← Measure.restrict_iUnion (fun j k hjk => disjoint_left.2 fun h h1 h2 => hjk ?_)
    (measurableSet_part hF U c i t)]
  · refine Measure.restrict_congr_set ?_
    filter_upwards [ae_facts hF hU c] with h hf
    have hn := List.cons_ne_nil i t
    refine propext ⟨fun h1 => ?_, fun h1 => ?_⟩
    · have ha : ActiveNode U c h (i :: t) := by
        by_contra ha
        have h2 : (signedDiskSystem U c h (Encodable.encode (i :: t))).isSome := h1
        rw [signedDiskSystem_encode, signedNode, ite_eq_right fun h => ha h.2] at h2
        exact absurd h2 (by simp)
      obtain ⟨j, hj⟩ := (innerDatum_nodeWall hU hf.good.steps ha (hf.disk _ ha)
        (hf.jordan ⟨_, hn, ha⟩)).2
      exact mem_iUnion.2 ⟨j, ha, hj⟩
    · obtain ⟨j, ha, -⟩ := mem_iUnion.1 h1
      show (signedDiskSystem U c h (Encodable.encode (i :: t))).isSome
      rw [signedDiskSystem_encode, signedNode, ite_eq_left ⟨hn, ha⟩]
      rfl
  · have h3 : (j : ℝ) * commonPeriod = k * commonPeriod := h1.2.symm.trans h2.2
    exact_mod_cast mul_right_cancel₀ commonPeriod_pos.ne' h3

end CriticalFK.P1278
