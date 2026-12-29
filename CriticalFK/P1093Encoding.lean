import CriticalFK.P1093Outline
import CriticalFK.P38NestedContainment
import CriticalFK.P203SignedLabels
import CriticalFK.P38PointRadius

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1093
open S10 P38 P1022

theorem measurable_point_state (hF : TwoValuedFamilySpec twoValuedFamily)
    (U : Window) (c : ℝ) (n : ℕ) :
    Measurable (fun k : Fld U => pointState U c k 0 n) :=
  (measurable_pointState hF U n).comp
    ((measurable_const.prodMk measurable_id).prodMk measurable_const)

theorem measurable_first_le {α : Type*} [MeasurableSpace α]
    (f : ℕ → α → ℝ) (hf : ∀ n, Measurable (f n)) (a : ℝ) :
    Measurable (fun k => if H : ∃ j, f j k ≤ a then Nat.find H else 0) := by
  let E : Set α := {k | ∃ j, f j k ≤ a}
  have hj (j : ℕ) : MeasurableSet {k | f j k ≤ a} :=
    measurableSet_le (hf j) measurable_const
  have hE : MeasurableSet E := by
    simp only [E, ofPred_exists]
    exact MeasurableSet.iUnion hj
  have hm : Measurable (fun k : E => Nat.find k.property) :=
    measurable_find (fun k : E => k.property) (fun j => measurable_subtype_coe (hj j))
  exact hm.dite measurable_const hE

theorem measurable_stop (hF : TwoValuedFamilySpec twoValuedFamily)
    (a : ℝ) (U : Window) (c : ℝ) : Measurable (radiusStop a U c) := by
  exact measurable_first_le (pointRadius U c 0) (measurable_pointRadius hF U c 0) a

theorem measurable_stoppedState (hF : TwoValuedFamilySpec twoValuedFamily)
    (a : ℝ) (U : Window) (c : ℝ) (j : ℕ) : Measurable (fun k => stoppedState a U c k j) := by
  have hm : Measurable (fun p : Fld U × ℕ => pointState U c p.1 0 p.2) :=
    measurable_from_prod_countable_left (measurable_point_state hF U c)
  exact hm.comp (measurable_id.prodMk (((measurable_stop hF a U c).add_const 1).add_const j))

theorem ae_regularStopped (hF : S43.U6_1a) (a : ℝ)
    {U : Window} (hU : P25.BoundedDisk U) (c : ℝ) (hz : (0 : ℂ) ∈ points U) :
    ∀ᵐ k ∂gffLaw U (fun _ => c), RegularStopped a U c k := by
  filter_upwards [ae_pointAddress_valid hF.1 hU c hz, ae_childClosureInside hF.1 hU c]
    with k hk hc
  have hs (n : ℕ) : points (pointState U c k 0 (n + 1)).1 ⊂
      points (pointState U c k 0 n).1 := by
    have hsub := pointState_antitone U c k 0 (Nat.le_succ n)
    refine ⟨hsub, ?_⟩
    intro hback
    have he : (pointState U c k 0 (n + 1)).1 = (pointState U c k 0 n).1 :=
      SetLike.coe_injective (Subset.antisymm hsub hback)
    have hin := hc (pointAddress U c k 0 n)
      (cellIndexAt (pointState U c k 0 n).1
        (nodeLayer U c k (pointAddress U c k 0 n)) 0) (hk (n + 1)).1
    change closure (onSphere (pointState U c k 0 (n + 1)).1) ⊆
      onSphere (pointState U c k 0 n).1 at hin
    rw [he] at hin
    have hcl : IsClopen (onSphere (pointState U c k 0 n).1) :=
      ⟨isClosed_of_closure_subset hin, sphereWindow_isOpen _⟩
    rcases isClopen_iff.1 hcl with hempty | hfull
    · have hh : IGBlueprint.pt (0 : ℂ) ∈ onSphere (pointState U c k 0 n).1 :=
        ⟨0, (hk n).2, rfl⟩
      simpa only [hempty, notMem_empty] using hh
    · have hh : pole ∈ onSphere (pointState U c k 0 n).1 := hfull ▸ mem_univ _
      obtain ⟨z, _, hez⟩ := hh
      exact OnePoint.coe_ne_infty z hez
  refine ⟨fun j => hk (radiusStop a U c k + 1 + j), fun j => ?_⟩
  simpa only [stoppedDomain, stoppedState, stoppedAddress, pointState, Nat.add_assoc]
    using hs (radiusStop a U c k + 1 + j)

theorem ae_point_lattice_steps (hF : TwoValuedFamilySpec twoValuedFamily)
    {U : Window} (hU : P25.BoundedDisk U) (c : ℝ) (hz : (0 : ℂ) ∈ points U) :
    ∀ᵐ k ∂gffLaw U (fun _ => c),
      (∀ n, ∃ z : ℤ, (pointState U c k 0 n).2 = c + (z : ℝ) * (2 * heightGap)) ∧
      ∀ n, (pointState U c k 0 (n + 1)).2 = (pointState U c k 0 n).2 - 2 * heightGap ∨
        (pointState U c k 0 (n + 1)).2 = (pointState U c k 0 n).2 + 2 * heightGap := by
  filter_upwards [ae_pointAddress_valid hF hU c hz, P203.ae_node_labelSteps hF hU c]
    with k hk hl
  have hs (n : ℕ) : (pointState U c k 0 (n + 1)).2 =
      (pointState U c k 0 n).2 - 2 * heightGap ∨
      (pointState U c k 0 (n + 1)).2 = (pointState U c k 0 n).2 + 2 * heightGap :=
    hl _ (hk n).1 _ (hk (n + 1)).1.2
  refine ⟨?_, hs⟩
  intro n
  induction n with
  | zero => exact ⟨0, by simp [pointState, pointAddress, nodeState]⟩
  | succ n ih =>
    obtain ⟨z, hz⟩ := ih
    rcases hs n with hm | hp
    · refine ⟨z - 1, ?_⟩
      rw [hm, hz]
      push_cast
      ring
    · refine ⟨z + 1, ?_⟩
      rw [hp, hz]
      push_cast
      ring

theorem walkEncoding_of : WalkEncoding := by
  intro hF a _ R _ c
  let U := P203.fieldBall R
  have hU := P203.fieldBall_boundedDisk R
  have hz : (0 : ℂ) ∈ points U := by
    rw [P203.points_fieldBall]
    exact Metric.mem_ball_self (by positivity)
  let w : ℕ → Fld U → ℤ := fun j k =>
    ⌊((stoppedState a U c k j).2 - c) / (2 * heightGap)⌋
  have hg : 2 * heightGap ≠ 0 := mul_ne_zero (by norm_num) heightGap_pos.ne'
  have hgood : ∀ᵐ k ∂gffLaw U (fun _ => c),
      RegularStopped a U c k ∧
      (∀ j, (stoppedState a U c k j).2 = c + (w j k : ℝ) * (2 * heightGap)) ∧
      ∀ j, w (j + 1) k = w j k + 1 ∨ w (j + 1) k = w j k - 1 := by
    filter_upwards [ae_regularStopped hF a hU c hz, ae_point_lattice_steps hF.1 hU c hz]
      with k hr hk
    have he (j : ℕ) : (stoppedState a U c k j).2 = c + (w j k : ℝ) * (2 * heightGap) := by
      obtain ⟨z, hz⟩ := hk.1 (radiusStop a U c k + 1 + j)
      change (stoppedState a U c k j).2 = c + (z : ℝ) * (2 * heightGap) at hz
      have hw : w j k = z := by
        dsimp only [w]
        rw [hz, add_sub_cancel_left, mul_div_cancel_right₀ _ hg, Int.floor_intCast]
      rw [hw]
      exact hz
    refine ⟨hr, he, ?_⟩
    intro j
    have hs := hk.2 (radiusStop a U c k + 1 + j)
    have hs' : (stoppedState a U c k (j + 1)).2 = (stoppedState a U c k j).2 - 2 * heightGap ∨
        (stoppedState a U c k (j + 1)).2 = (stoppedState a U c k j).2 + 2 * heightGap := by
      simpa only [stoppedState, stoppedAddress, pointState, Nat.add_assoc] using hs
    rw [he (j + 1), he j] at hs'
    rcases hs' with hm | hp
    · right
      apply Int.cast_injective (α := ℝ)
      rw [Int.cast_sub, Int.cast_one]
      apply (mul_left_inj' hg).1
      nlinarith only [hm]
    · left
      apply Int.cast_injective (α := ℝ)
      rw [Int.cast_add, Int.cast_one]
      apply (mul_left_inj' hg).1
      nlinarith only [hp]
  refine ⟨w, fun j => Int.measurable_floor.comp
    (((measurable_stoppedState hF.1 a U c j).snd.sub_const c).div_const _), ?_, ?_⟩
  · exact hgood.mono fun _ h => h.2.2
  · exact hgood.mono fun _ h => ⟨h.1, h.2.1⟩

#print axioms walkEncoding_of
end CriticalFK.P1093
