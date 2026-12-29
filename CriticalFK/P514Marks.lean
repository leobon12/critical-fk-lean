import CriticalFK.P659Law
import CriticalFK.P84Repair
import CriticalFK.P266Measure

/-! P514. The end marks are measurable readouts, and one explicit glued map with
ring perimeters (1,1) has positive area on both sides of its marked loop. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace CriticalFK.P514
open I01 S03

theorem oppositeEnds_measurableSet : MeasurableSet {x : PalmSample | OppositeEnds x} := by
  apply measurableSet_setOfPred.mpr
  apply P191.measurable_sigma_out
  intro k
  apply measurable_from_prod_countable_left
  intro t
  let g : ST1.Sample (ST4.size k) → Prop := fun y => OppositeEnds ⟨k, (y, fun _ => 0), t⟩
  have hg : Measurable g := by
    apply P191.measurable_sigma_out
    intro c
    let B := blueSide (ST1.representative c)
      ((ST1.interfaceGraph (ST1.representative c).1.val
        (ST1.representative c).2).connectedComponentMk t)
    have hB : MeasurableSet B := (P84.area_clause _ _).1
    have hm : ∀ i : Fin 3, MeasurableSet
        {m : ST1.MarkTriple (ST1.representative c).1.val | m.val i ∈ B} := fun i =>
      hB.preimage ((measurable_pi_apply i).comp measurable_subtype_coe)
    exact measurableSet_setOfPred.mp
      (((hm 0).inter (hm 2).compl).union ((hm 2).inter (hm 0).compl))
  exact hg.comp measurable_fst

theorem ordinaryWeight_measurable (P : ℝ) : Measurable (ordinaryWeight P) :=
  Measurable.ite oppositeEnds_measurableSet (P659.palmWeight_measurable P) measurable_const

/-- The disk of perimeter one exists: its critical partition function is positive. -/
theorem disk_one : Nonempty (Disk 1) := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := P74.F_pos P73.E3_3_of 1
  simp [F, diskPartition] at this

/-- A marked loop with perimeters (1,1) and blue area strictly between 0 and 1. -/
theorem balanced_loop (ht : U3_tutte) : ∃ (k : ℕ) (M : ST1.F (ST4.size k))
    (t : ST1.Flag (ST4.size k)), t.2 = false ∧
    let N := ST1.representative M
    let L := (ST1.interfaceGraph N.1.val N.2).connectedComponentMk t
    bluePerimeter N L = 1 ∧ redPerimeter N L = 1 ∧
      0 < blueArea N L ∧ blueArea N L < 1 := by
  obtain ⟨D⟩ := disk_one
  obtain ⟨a, ha⟩ := P83.disk_parity D
  obtain ⟨w⟩ : Nonempty (RingWord 1 1) := ⟨⟨fun i => decide (i.val = 0), by decide⟩⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, diskVolume D + diskVolume D + (1 + 1) = 2 * (n + 1) :=
    ⟨diskVolume D, by omega⟩
  have hv : 0 < diskVolume D := by omega
  have hpos : 0 < Nat.card {x : ST1.F (ST4.size n) × ST1.Flag (ST4.size n) //
      x.2.2 = false ∧ P84.CutAt x.1 x.2 w D D} := by
    rw [P84.fiber_card ht (ST4.size n) (by omega) w D D hn]
    exact Nat.mul_pos (by norm_num) (ST4.size n).pos
  obtain ⟨⟨⟨M, t⟩, hb, hc⟩⟩ := (Nat.card_pos_iff.mp hpos).1
  have hr := (P84.ringCut_iff' ht M t hb _ _ _).mpr hc
  obtain ⟨h1, h2⟩ := P84.cut_area ht _ _ _ _ hb hr
  have hs : ((ST4.size n : ℕ) : ℝ) = n + 1 := by simp [ST4.size]
  have hn' : (diskVolume D : ℝ) + diskVolume D + 2 = 2 * (n + 1) := by exact_mod_cast hn
  have hv' : (0 : ℝ) < diskVolume D := by exact_mod_cast hv
  have hp : (0 : ℝ) < 2 * (n + 1) := by positivity
  refine ⟨n, M, t, hb, hr.1.symm, hr.2.1.symm, ?_, ?_⟩
  · have := div_pos hv' hp
    rw [hs] at h1
    linarith
  · rw [hs] at h2
    have h3 : (diskVolume D : ℝ) / (2 * (n + 1)) + ((1 + 1 : ℕ) : ℝ) / (2 * (n + 1)) < 1 := by
      rw [← add_div, div_lt_one hp]
      push_cast
      linarith
    linarith

/-- Two of the three marks separate a set of area strictly between 0 and 1 with
positive probability. -/
theorem marks_separate {n : ℕ+} (M : ST1.Decorated n) {B : Set (ST1.FlagSphere M.1.val)}
    (hB : MeasurableSet B) (h0 : 0 < (ST1.area M.1.val B).toReal)
    (h1 : (ST1.area M.1.val B).toReal < 1) :
    0 < ST1.markMeasure M.1.val {m | m.val 0 ∈ B ∧ m.val 2 ∉ B} := by
  have hP : IsProbabilityMeasure (ST1.area M.1.val) := inferInstance
  have hS : MeasurableSet {p : Fin 3 → ST1.FlagSphere M.1.val | p 0 ∈ B ∧ p 2 ∉ B} :=
    (hB.preimage (measurable_pi_apply 0)).inter (hB.preimage (measurable_pi_apply 2)).compl
  have e : ST1.markMeasure M.1.val {m | m.val 0 ∈ B ∧ m.val 2 ∉ B} =
      ST1.markProduct M.1.val {p | p 0 ∈ B ∧ p 2 ∉ B} := by
    rw [← P266.markMeasure_map, Measure.map_apply measurable_subtype_coe hS]
    rfl
  have hb : {p : Fin 3 → ST1.FlagSphere M.1.val | p 0 ∈ B ∧ p 2 ∉ B} =
      Set.pi univ ![B, univ, Bᶜ] := by
    ext p
    simp [Set.mem_pi, Fin.forall_fin_succ]
  have hB0 : ST1.area M.1.val B ≠ 0 := fun h => by simp [h] at h0
  have hB1 : ST1.area M.1.val Bᶜ ≠ 0 := by
    intro h
    rw [prob_compl_eq_zero_iff hB] at h
    simp [h] at h1
  rw [e, hb, ST1.markProduct, Measure.pi_pi]
  simp [Fin.prod_univ_succ, pos_iff_ne_zero, hB0, hB1]

end CriticalFK.P514
