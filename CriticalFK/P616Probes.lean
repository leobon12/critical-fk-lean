import CriticalFK.P616Defs
import IGBlueprint.Lib.N4_7
import IGBlueprint.Lib.N2_3Restrict

/-! P616: continuous tests of finitely many values of the field and of the loops determine a finite law of the outside. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P616
open S49
open ST3 (LoopCollection)

local instance : PolishSpace LoopCollection := ST3.collection_polish

/-- Index of a value of the field. -/
abbrev Idx := Σ n : {n : ℕ // 0 < radius n}, Test (ringWin (radius n.1))

/-- All values which the probes see. -/
def look (O : Rim) : LoopCollection × (Idx → ℝ) := (O.2.2, fun i => O.2.1 i.1.1 i.2)

/-- Outsides on the sphere: no hole, and the fields on the rings are restrictions of the one on the disk. -/
def Whole (O : Rim) : Prop := O.1 = 0 ∧ ∀ n m, radius n ≤ radius m → restrictField (ringWin (radius m)) (O.2.1 n) = O.2.1 m

theorem ringWin_le {r s : ℝ} (h : r ≤ s) : ringWin s ≤ ringWin r := by
  exact fun u hu => interior_mono (fun v hv => ⟨h.trans_lt hv.1, hv.2⟩ : ring s ⊆ ring r) hu

theorem measurable_look : Measurable look :=
  (measurable_snd.comp measurable_snd).prodMk (measurable_pi_iff.2 fun i =>
    ((measurable_pi_apply i.2).comp (comap_measurable _)).comp ((measurable_pi_apply i.1.1).comp (measurable_fst.comp measurable_snd)))

/-- Sets which are read by `look` on the good outsides. -/
@[instance_reducible] def seenBy : MeasurableSpace Rim where
  MeasurableSet' A := ∃ B, MeasurableSet B ∧ ∀ O, Whole O → (O ∈ A ↔ look O ∈ B)
  measurableSet_empty := ⟨∅, MeasurableSet.empty, fun _ _ => Iff.rfl⟩
  measurableSet_compl := fun A ⟨B, hB, h⟩ => ⟨Bᶜ, hB.compl, fun O hO => not_congr (h O hO)⟩
  measurableSet_iUnion := fun A h => by
    choose B hB h' using h
    exact ⟨⋃ i, B i, MeasurableSet.iUnion hB, fun O hO => by simp only [mem_iUnion]; exact exists_congr fun i => h' i O hO⟩

/-- A function which agrees with a reading. -/
theorem seen_fun {Y : Type*} [MeasurableSpace Y] {f : Rim → Y} {g : LoopCollection × (Idx → ℝ) → Y} (hg : Measurable g)
    (h : ∀ O, Whole O → f O = g (look O)) : Measurable[seenBy] f :=
  fun A hA => ⟨g ⁻¹' A, hg hA, fun O hO => by rw [mem_preimage, mem_preimage, h O hO]⟩

/-- There are radii below every positive number. -/
theorem radius_small {e : ℝ} (he : 0 < e) : ∃ n, 0 < radius n ∧ radius n < e := by
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (lt_min he one_pos)
  obtain ⟨n, hn⟩ := radius_surj q (by exact_mod_cast h1.le) (by exact_mod_cast h2.trans_le (min_le_right _ _))
  exact ⟨n, by rw [hn]; exact h1, by rw [hn]; exact h2.trans_le (min_le_left _ _)⟩

/-- A test of the punctured disk is a test of a ring with a positive inner radius. -/
theorem test_ring {r : ℝ} (hr : r = 0) (φ : Test (ringWin r)) :
    ∃ m, 0 < radius m ∧ ∃ ψ : Test (ringWin (radius m)), ∀ z, ψ z = φ z := by
  subst hr
  have ho : ∀ r, points (ringWin r) = ring r := fun r => interior_eq_iff_isOpen.2
    ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
  have h0 : ∀ z ∈ tsupport φ, 0 < ‖z‖ := fun z hz => ((ho 0) ▸ φ.tsupport_subset hz : z ∈ ring 0).1
  obtain ⟨e, he, hle⟩ : ∃ e > 0, ∀ z ∈ tsupport φ, e ≤ ‖z‖ := by
    rcases (tsupport φ).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun z hz => absurd hz (h ▸ notMem_empty z)⟩
    · obtain ⟨z, hz, hm⟩ := φ.hasCompactSupport.isCompact.exists_isMinOn h continuous_norm.continuousOn
      exact ⟨‖z‖, h0 z hz, fun w hw => hm hw⟩
  obtain ⟨m, hm, hme⟩ := radius_small he
  refine ⟨m, hm, ⟨φ, φ.contDiff, φ.hasCompactSupport, fun z hz => ?_⟩, fun z => rfl⟩
  show z ∈ points (ringWin (radius m))
  rw [ho]
  exact ⟨hme.trans_le (hle z hz), ((ho 0) ▸ φ.tsupport_subset hz : z ∈ ring 0).2⟩

/-- The outsides with the sigma-algebra `seenBy`. -/
def Rim' := Rim
instance : MeasurableSpace Rim' := seenBy
def toRim (O : Rim') : Rim := O

theorem seen_id : Measurable toRim := by
  have h1 : Measurable (fun O : Rim' => (toRim O).1) := seen_fun (g := fun _ => 0) measurable_const fun O hO => hO.1
  have h3 : Measurable (fun O : Rim' => (toRim O).2.2) := seen_fun measurable_fst fun O _ => rfl
  have h2 : Measurable (fun O : Rim' => (toRim O).2.1) := by
    refine measurable_pi_iff.2 fun n => ?_
    refine measurable_comap_iff.2 (measurable_pi_iff.2 fun φ => ?_)
    rcases (radius_mem n).1.eq_or_lt with h | h
    · obtain ⟨m, hm, ψ, hψ⟩ := test_ring h.symm φ
      refine seen_fun (g := fun x => x.2 ⟨⟨m, hm⟩, ψ⟩) ((measurable_pi_apply _).comp measurable_snd) fun O hO => ?_
      show O.2.1 n φ = O.2.1 m ψ
      have hle : radius n ≤ radius m := h.symm.le.trans hm.le
      rw [← hO.2 n m hle, Lib.N4_7.restrictField_apply (ringWin_le hle)]
      exact congrArg _ (DFunLike.ext _ _ fun z => ((Lib.N4_7.asTest_apply (ringWin_le hle) ψ z).trans (hψ z)).symm)
    · exact seen_fun (g := fun x => x.2 ⟨⟨n, h⟩, φ⟩) ((measurable_pi_apply _).comp measurable_snd) fun O _ => rfl
  exact h1.prodMk (h2.prodMk h3)

theorem seen_all {A : Set Rim} (hA : MeasurableSet A) : ∃ B, MeasurableSet B ∧ ∀ O, Whole O → (O ∈ A ↔ look O ∈ B) := seen_id hA

theorem measurableSet_whole : MeasurableSet {O : Rim | Whole O} := by
  have h : {O : Rim | Whole O} = {O | O.1 = 0} ∩ ⋂ n, ⋂ m, {O | radius n ≤ radius m → restrictField (ringWin (radius m)) (O.2.1 n) = O.2.1 m} := by
    ext O; simp [Whole]
  rw [h]
  have hv : ∀ n, Measurable fun O : Rim => O.2.1 n := fun n => (measurable_pi_apply n).comp (measurable_fst.comp measurable_snd)
  refine (measurable_fst (measurableSet_singleton 0)).inter (.iInter fun n => .iInter fun m => ?_)
  by_cases hnm : radius n ≤ radius m
  · simp only [hnm, true_imp_iff]
    have := LQGMetric.standardBorelSpace_distOn (ringWin (radius m))
    exact measurableSet_eq_fun ((IGBlueprint.Lib.N2_3R.measurable_restrictField (ringWin_le hnm)).comp (hv n)) (hv m)
  · simp [hnm]

end CriticalFK.P616
