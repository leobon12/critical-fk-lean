import CriticalFK.P214Reach
import CriticalFK.S10StatementsEnergy

/-! The summability and deterministic finite-nesting parts of L6.8.
The conditional geometric estimate and the half-layer null-family input are
explicit premises of helper lemmas, not claimed consequences of D6.6 here. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P214
open S10

def badActiveMesh (U : Window) (c r : ℝ) (n : ℕ) : Set (Fld U) :=
  {h | ∃ a : List ℕ, a.length = n ∧ (sweepNode U c h a).present = true ∧
    (sweepNode U c h a).active = true ∧
    r ≤ Metric.diam (closure (points (sweepNode U c h a).domain))}

theorem tsum_half_power : (∑' n : ℕ, (1 / 2 : ℝ≥0∞) ^ (n / 2)) = 4 := by
  rw [← tsum_even_add_odd ENNReal.summable ENNReal.summable]
  have he : ∀ k : ℕ, 2 * k / 2 = k := fun k => by omega
  have ho : ∀ k : ℕ, (2 * k + 1) / 2 = k := fun k => by omega
  simp only [he, ho, one_div, ENNReal.tsum_geometric_two]
  norm_num

theorem tsum_expected_area_le (h : U6_2f) (U : Window)
    (hU : IsJordanWindow U) (c : ℝ) :
    (∑' n : ℕ, ∫⁻ h, volume (activeAreaSet U c h n)
      ∂gffLaw U (fun _ => c * heightGap)) ≤ 4 * volume (points U) := by
  calc
    _ ≤ ∑' n : ℕ, (1 / 2 : ℝ≥0∞) ^ (n / 2) * volume (points U) :=
      ENNReal.tsum_le_tsum (h U hU c).2.2.1
    _ = _ := by rw [ENNReal.tsum_mul_right, tsum_half_power]

/-- First Borel--Cantelli needs no measurability of the bad-mesh events:
their outer measures are enough. Only countably many radii are tested. -/
theorem ae_uniformActiveMesh_of_summable (U : Window) (c : ℝ) (μ : Measure (Fld U))
    (hs : ∀ j : ℕ, (∑' n : ℕ, μ (badActiveMesh U c (1 / (j + 1 : ℝ)) n)) ≠ ∞) :
    ∀ᵐ h ∂μ, UniformActiveMesh U c h := by
  have hall : ∀ᵐ h ∂μ, ∀ j : ℕ,
      ∀ᶠ n in atTop, h ∉ badActiveMesh U c (1 / (j + 1 : ℝ)) n :=
    ae_all_iff.mpr fun j => ae_eventually_notMem (hs j)
  filter_upwards [hall] with h hh
  intro ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hh j)
  refine ⟨N, fun n hn a ha hp hl => ?_⟩
  apply lt_trans _ hj
  apply lt_of_not_ge
  exact fun hd => hN n hn ⟨a, ha, hp, hl, hd⟩

/-- Conditional estimates bounded by the expected active area give the
summability input. All constants may depend on the fixed radius. -/
theorem ae_uniformActiveMesh_of_area_bound (hu : U6_2f) (U : Window)
    (hU : IsJordanWindow U) (c : ℝ)
    (hb : ∀ r : ℝ, 0 < r → ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ n : ℕ,
      (gffLaw U (fun _ => c * heightGap)) (badActiveMesh U c r (n + 1)) ≤
        C * ∫⁻ h, volume (activeAreaSet U c h n)
          ∂gffLaw U (fun _ => c * heightGap)) :
    ∀ᵐ h ∂gffLaw U (fun _ => c * heightGap), UniformActiveMesh U c h := by
  have hp := (hu U hU c).2.2.2.1
  have := probability_of_pair_survival (jordanWindow_nonempty hU) hp
  apply ae_uniformActiveMesh_of_summable
  intro j
  obtain ⟨C, hC, hbound⟩ := hb (1 / (j + 1 : ℝ)) (by positivity)
  have htail : (∑' n : ℕ, (gffLaw U (fun _ => c * heightGap))
      (badActiveMesh U c (1 / (j + 1 : ℝ)) (n + 1))) ≠ ∞ := by
    have hvol : volume (points U) ≠ (∞ : ℝ≥0∞) := hU.2.measure_lt_top.ne
    have hfin : C * (4 * volume (points U)) ≠ ∞ :=
      ENNReal.mul_ne_top hC (ENNReal.mul_ne_top (by norm_num) hvol)
    apply ne_top_of_le_ne_top hfin
    calc
      _ ≤ ∑' n : ℕ, C * ∫⁻ h, volume (activeAreaSet U c h n)
          ∂gffLaw U (fun _ => c * heightGap) := ENNReal.tsum_le_tsum hbound
      _ = C * ∑' n : ℕ, ∫⁻ h, volume (activeAreaSet U c h n)
          ∂gffLaw U (fun _ => c * heightGap) := ENNReal.tsum_mul_left
      _ ≤ C * (4 * volume (points U)) := mul_le_mul' le_rfl (tsum_expected_area_le hu U hU c)
  rw [tsum_eq_zero_add' ENNReal.summable]
  exact ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, htail⟩

theorem sweepNode_diam_le_parent (U : Window) (hU : Bornology.IsBounded (points U))
    (c : ℝ) (h : Fld U) (a : List ℕ) (i : ℕ) :
    Metric.diam (closure (points (sweepNode U c h (a ++ [i])).domain)) ≤
      Metric.diam (closure (points (sweepNode U c h a).domain)) :=
  Metric.diam_mono (closure_mono (sweepNode_domain_subset U c h a [i]))
    (hU.subset (sweepNode_domain_subset_root U c h a)).closure

/-- Finite nesting of null families. Small parents cannot have large children;
at a fixed depth only the finitely many large parents need to be examined. -/
theorem stageNullFamily_of_children (U : Window)
    (hU : Bornology.IsBounded (points U)) (c : ℝ) (h : Fld U)
    (hc : ∀ a : List ℕ, (sweepNode U c h a).present = true →
      (sweepNode U c h a).active = true → ∀ ε > 0,
      {i : ℕ | (sweepNode U c h (a ++ [i])).present = true ∧
        ε ≤ Metric.diam (closure (points (sweepNode U c h (a ++ [i])).domain))}.Finite) :
    StageNullFamily U c h := by
  intro n
  induction n with
  | zero => exact fun ε _ => stageNullFamily_zero U c h ε
  | succ n ih =>
      intro ε hε
      let parents := {a : List ℕ | a.length = n ∧ (sweepNode U c h a).present = true ∧
        ε ≤ Metric.diam (closure (points (sweepNode U c h a).domain))}
      let children (a : List ℕ) := {i : ℕ |
        (sweepNode U c h (a ++ [i])).present = true ∧
        ε ≤ Metric.diam (closure (points (sweepNode U c h (a ++ [i])).domain))}
      have hfin : (⋃ a ∈ parents, (fun i => a ++ [i]) '' children a).Finite := by
        apply (ih ε hε).biUnion
        intro a ha
        by_cases hl : (sweepNode U c h a).active = true
        · exact (hc a ha.2.1 hl ε hε).image _
        · have he : children a = ∅ := by
            apply eq_empty_iff_forall_notMem.mpr
            intro i hi
            have hp := hi.1
            rw [sweepNode_append_singleton] at hp
            exact hl (nextHalf_present_parent c _ i hp).2
          simp [he]
      apply hfin.subset
      intro b hb
      cases b using List.reverseRecOn with
      | nil => simp at hb
      | append_singleton a i =>
          have hp := hb.2.1
          rw [sweepNode_append_singleton] at hp
          have hpa := nextHalf_present_parent c _ i hp
          have ha : a ∈ parents := by
            refine ⟨?_, hpa.1, hb.2.2.trans (sweepNode_diam_le_parent U hU c h a i)⟩
            simpa only [List.length_append, List.length_singleton,
              Nat.succ_eq_add_one, Nat.add_right_cancel_iff] using hb.1
          exact mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨ha, ⟨i, hb.2, rfl⟩⟩⟩

/-- Absolute continuity transfers the three sample conclusions together.
It is enough to prove this event under the ordinary Dirichlet law. -/
theorem L6_8_mesh_iff_ordinary : L6_8_mesh ↔
    ∀ U : Window, IsJordanWindow U → ∀ c : ℝ,
      ∀ᵐ h ∂gffLaw U (fun _ => c * heightGap),
        UniformActiveMesh U c h ∧ StageNullFamily U c h ∧ ReachesOriginalChildren U c h := by
  constructor
  · intro h U hU c
    exact h U hU c _ Measure.AbsolutelyContinuous.rfl
  · intro h U hU c μ hμ
    exact hμ.ae_le (h U hU c)

/-- A reduction, not the requested `L6_8_mesh_of`: `hbound` and `hchildren`
are the two remaining random-caller geometric inputs. -/
theorem mesh_reduction (ha : U6_2a) (hd : D6_6_kernel) (hu : U6_2f)
    (hbound : ∀ U : Window, IsJordanWindow U → ∀ c r : ℝ, 0 < r →
      ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ n : ℕ,
        (gffLaw U (fun _ => c * heightGap)) (badActiveMesh U c r (n + 1)) ≤
          C * ∫⁻ h, volume (activeAreaSet U c h n) ∂gffLaw U (fun _ => c * heightGap))
    (hchildren : ∀ U : Window, IsJordanWindow U → ∀ c : ℝ,
      ∀ᵐ h ∂gffLaw U (fun _ => c * heightGap),
        ∀ a : List ℕ, (sweepNode U c h a).present = true →
          (sweepNode U c h a).active = true → ∀ ε > 0,
            {i : ℕ | (sweepNode U c h (a ++ [i])).present = true ∧
              ε ≤ Metric.diam (closure (points (sweepNode U c h (a ++ [i])).domain))}.Finite) :
    L6_8_mesh := by
  rw [L6_8_mesh_iff_ordinary]
  intro U hU c
  have hm := ae_uniformActiveMesh_of_area_bound hu U hU c (hbound U hU c)
  have hr := ae_reachesOriginalChildren ha hd hu U hU c _ Measure.AbsolutelyContinuous.rfl
  filter_upwards [hm, hchildren U hU c, hr] with h hm hc hr
  exact ⟨hm, stageNullFamily_of_children U hU.2 c h hc, hr⟩

end CriticalFK.P214

#print axioms CriticalFK.P214.ae_uniformActiveMesh_of_area_bound
#print axioms CriticalFK.P214.stageNullFamily_of_children
#print axioms CriticalFK.P214.mesh_reduction
