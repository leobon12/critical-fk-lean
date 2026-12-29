import CriticalFK.S49Statements4
import CriticalFK.P495SidesTopology
import CriticalFK.P170Nest

/-! P622: the topological part of changing the marked chart of a cut. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P622
open S08 ST3

theorem cut_nonempty {γ : ℝ} {x : PalmPoint} {s : Bool}
    {d : S04.DiskState} {e : SphereClosureMap} (h : InteriorCut γ x s d e) :
    (sideDomain x.2.1 s).Nonempty := by
  rw [← P495.InteriorCut_image h]
  exact (Metric.nonempty_ball.2 (by norm_num : (0 : ℝ) < 1)).image _

/-- A valid record necessarily has a loop avoiding the pole of its chart. -/
theorem valid_avoids_pole {γ : ℝ} {r : CutRecord} (h : r.Valid γ) :
    (OnePoint.infty : Sphere) ∉ r.1.2.2.1.trace := by
  have hn : (sideDomain r.1.2.2.1 true).Nonempty := by
    cases hs : r.1.2.2.2
    · simpa [forgetPalm, hs] using cut_nonempty h.1.2.2.2.2.2.2.1
    · simpa [forgetPalm, hs] using cut_nonempty h.1.2.2.2.2.2.1
  simpa only [sideDomain, Bool.true_eq, ↓reduceIte, connectedComponentIn_nonempty_iff,
    mem_compl_iff] using hn

/-- Naming the two components uses only the location of the pole. -/
theorem name_sides {L : Loop} {A B : Set Sphere}
    (h : P209.TwoSides L.trace A B) (hp : (OnePoint.infty : Sphere) ∉ L.trace) :
    ∃ b : Bool, sideDomain L b = A ∧ sideDomain L (!b) = B := by
  have hp' : (OnePoint.infty : Sphere) ∈ A ∪ B := h.union.symm ▸ hp
  have key {A B : Set Sphere} (h : P209.TwoSides L.trace A B)
      (ha : (OnePoint.infty : Sphere) ∈ A) :
      sideDomain L true = A ∧ sideDomain L false = B := by
    have ht : sideDomain L true = A := h.compA ha
    refine ⟨ht, ?_⟩
    change (L.trace ∪ connectedComponentIn L.traceᶜ OnePoint.infty)ᶜ = B
    rw [h.compA ha]
    ext z
    have hu : z ∈ A ∨ z ∈ B ↔ z ∉ L.trace := by
      change z ∈ A ∪ B ↔ z ∈ L.traceᶜ
      rw [h.union]
    have hd : z ∈ A → z ∈ B → False := fun a b => h.disj.le_bot ⟨a, b⟩
    simp only [mem_compl_iff, mem_union]
    tauto
  rcases hp' with hp' | hp'
  · exact ⟨true, key h hp'⟩
  · exact ⟨false, (key h.symm hp').2, (key h.symm hp').1⟩

theorem move_sides {L L' : Loop} (M : Sphere ≃ₜ Sphere)
    (hs : L'.IsSimple) (hp : (OnePoint.infty : Sphere) ∉ L.trace)
    (hp' : (OnePoint.infty : Sphere) ∉ L'.trace) (ht : L.trace = M '' L'.trace)
    (s : Bool) : ∃ s' : Bool,
      sideDomain L s = M '' sideDomain L' s' ∧
      sideDomain L (!s) = M '' sideDomain L' (!s') := by
  have htwo := (P495.sideDomains_twoSides hs hp').image M
  rw [← ht] at htwo
  obtain ⟨b, hb, hb'⟩ := name_sides htwo hp
  cases b <;> cases s
  · exact ⟨false, hb, hb'⟩
  · exact ⟨true, hb', hb⟩
  · exact ⟨true, hb', hb⟩
  · exact ⟨false, hb, hb'⟩

/-- The dummy values of `closureExtension` outside the closed disk cannot
occur in a genuine decoration: every occurrence has positive diameter. -/
theorem decoration_in_disk {γ : ℝ} {x : PalmPoint} {s : Bool}
    {d : S04.DiskState} {e : SphereClosureMap} {Γ Δ : LoopCollection}
    (hc : InteriorCut γ x s d e) (hi : Function.Injective e)
    (hs : x.2.1.IsSimple) (hp : (OnePoint.infty : Sphere) ∉ x.2.1.trace)
    (hd : InteriorDecoration Γ Δ (sideDomain x.2.1 s) e) :
    ∀ i : Occurrence Δ, (occurrenceLoop i).trace ⊆ OnePoint.some '' ball (0 : ℂ) 1 := by
  obtain ⟨b, hb⟩ := hd
  intro i
  let A : Set Sphere := OnePoint.some '' ball (0 : ℂ) 1
  let B : Set Sphere := (OnePoint.some '' closedBall (0 : ℂ) 1)ᶜ
  have hoA : IsOpen A := OnePoint.isOpenMap_coe _ isOpen_ball
  have hoB : IsOpen B := ((isCompact_closedBall (0 : ℂ) 1).image OnePoint.continuous_coe).isClosed.isOpen_compl
  have hdisj : Disjoint A B := disjoint_left.2 fun _ hx hx' =>
    hx' ((image_mono ball_subset_closedBall) hx)
  have hbound (z : ℂ) (hz : OnePoint.some z ∈ (occurrenceLoop i).trace) : ‖z‖ ≠ 1 := by
    intro hz1
    have hseam : closureExtension e z ∈ x.2.1.trace := by
      rw [← P495.InteriorCut_rim hc hi hs hp]
      exact ⟨z, by simpa using hz1, rfl⟩
    have hin : closureExtension e z ∈ sideDomain x.2.1 s :=
      (b i).property ((hb i).symm ▸ mem_image_of_mem (closureExtension e) hz)
    exact (P495.sideDomain_disjoint_trace hs hp s).le_bot ⟨hin, hseam⟩
  have hsub : (occurrenceLoop i).trace ⊆ A ∪ B := by
    intro z hz
    cases z using OnePoint.rec with
    | infty => right; simp [B]
    | coe z =>
      by_cases hlt : ‖z‖ < 1
      · exact Or.inl ⟨z, by simpa using hlt, rfl⟩
      · right
        intro hmem
        obtain ⟨w, hw, hwz⟩ := hmem
        have : w = z := OnePoint.coe_injective hwz
        subst w
        exact hbound z hz (le_antisymm (by simpa using hw) (le_of_not_gt hlt))
  rcases (P170.trace_connected (occurrenceLoop i)).subset_or_subset hoA hoB hdisj hsub with hA | hB
  · exact hA
  · have hsingle : (occurrenceLoop (b i).val).trace ⊆ {OnePoint.infty} := by
      rw [hb i]
      rintro _ ⟨z, hz, rfl⟩
      have hout : z ∉ closedBall (0 : ℂ) 1 := fun h => hB hz ⟨z, h, rfl⟩
      simp [closureExtension, hout]
    have hz : (occurrenceLoop (b i).val).diameter = 0 :=
      Metric.diam_subsingleton (fun _ hx _ hy =>
        (mem_singleton_iff.mp (hsingle hx)).trans (mem_singleton_iff.mp (hsingle hy)).symm)
    exact False.elim ((b i).val.val.1.property.ne' hz)

#print axioms valid_avoids_pole
#print axioms move_sides
#print axioms decoration_in_disk
end CriticalFK.P622
