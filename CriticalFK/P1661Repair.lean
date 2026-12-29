import CriticalFK.P967Plan
import CriticalFK.P1661

/-! P1661: the repair of `P967.RoutesTight`, which is false for pinched splits (`P1661.Gap1_false`): both sides are at
least a fixed fraction of the perimeter. `SizesGood` gets the matching clause. Together they give `P967.QueryPaths`
as before, hence the plan of `P551.Gap6`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1661
open I01 P967

/-- Nodes are not much larger than the disk, the splits of nodes with a target are not pinched, and survivors on the
way to them are small. -/
def SizesGood : Prop :=
  ∀ (k : ℕ) (a : S12.Address) (η : ℝ≥0∞), 0 < η → ∃ M L : ℕ, ∀ n : ℕ,
    S48.fanLaw n {x | SurvivorAbove x k a M ∨ ∃ t r, nodeRecord x k a = some (t,r) ∧
      (L * (n+1) < r.1.perimeter ∨ t = true ∧ ∃ s, L * (r.1.get s + 1) < r.1.perimeter)} ≤ η

/-- This is now the text of `P967.SizesGood`. -/
theorem SizesGood.old (h : SizesGood) : P967.SizesGood := h

theorem QueryPaths_of (h1 : RoutesTight) (h2 : WordsDominated) (h3 : SizesGood) :
    QueryPaths := by
  intro P hP hl K k a η hη
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  obtain ⟨M, L, h3⟩ := h3 k a (η/2) hη2
  obtain ⟨C, hC, h2⟩ := h2 k a M
  let R : ℝ := L * (|K| + 1)
  have hθ : 0 < η / 2 / (C+1) := ENNReal.div_pos hη2.ne' (by finiteness)
  obtain ⟨S, hS, h1⟩ := h1 P hP hl R L _ hθ
  refine ⟨S ∪ boxPaths R ∪ {restPath}, (hS.union (boxPaths_compact R)).union isCompact_singleton, ?_⟩
  filter_upwards [h1, hl.eventually_ge_atTop 1] with j hj hj1 n hn
  let A : Set (S08.SideLengths × List F14.Step) :=
    {r | ((r.1.perimeter:ℝ) ≤ R * P j ∧ ∀ s, r.1.perimeter ≤ L * (r.1.get s + 1)) ∧ routePath (P j) r ∉ S}
  have hA := h2 n A (η / 2 / (C+1)) fun b => by
    by_cases hb : (b.perimeter:ℝ) ≤ R * P j ∧ ∀ s, b.perimeter ≤ L * (b.get s + 1)
    · exact (measure_mono fun s hs => hs.2).trans (hj b hb.1 hb.2)
    · have : {s : S08.PeelingSequence | (b,S48.stopWord s) ∈ A} = ∅ :=
        eq_empty_of_forall_notMem fun s hs => hb hs.1
      rw [this, measure_empty]
      exact zero_le
  refine (measure_mono (t := _ ∪ _) fun x hx => ?_).trans ((measure_union_le _ _).trans
    ((add_le_add (h3 n) (hA.trans ?_)).trans (ENNReal.add_halves η).le))
  · by_cases hg : SurvivorAbove x k a M ∨ ∃ t r, nodeRecord x k a = some (t,r) ∧
        (L * (n+1) < r.1.perimeter ∨ t = true ∧ ∃ s, L * (r.1.get s + 1) < r.1.perimeter)
    · exact Or.inl hg
    · push Not at hg
      right
      rw [mem_ofPred_eq, diskTree_path] at hx
      cases hr : nodeRecord x k a with
      | none => simp [hr] at hx
      | some q =>
        obtain ⟨t, r⟩ := q
        simp only [hr, Option.map_some, Option.getD_some, mem_union, not_or] at hx
        have g1 := (hg.2 t r hr).1
        have hsize : (r.1.perimeter:ℝ) ≤ R * P j := by
          have e1 : (r.1.perimeter:ℝ) ≤ L * (n+1) := by exact_mod_cast g1
          refine e1.trans ?_
          have e2 : (n:ℝ) + 1 ≤ (|K| + 1) * P j := by
            nlinarith [le_abs_self K, hP j]
          calc (L:ℝ) * (n+1) ≤ L * ((|K| + 1) * P j) := by gcongr
            _ = R * P j := by ring
        cases t with
        | false =>
          have h4 := record_no_target hr
          obtain ⟨b, w⟩ := r
          dsimp only at h4
          subst h4
          exact absurd (route_nil (hP j) hsize) hx.1.2
        | true => exact ⟨hg.1, r, ⟨⟨hsize, (hg.2 true r hr).2 rfl⟩, hx.1.1⟩, hr⟩
  · calc C * (η / 2 / (C+1)) ≤ (C+1) * (η / 2 / (C+1)) := by gcongr; exact le_self_add
      _ = η / 2 := ENNReal.mul_div_cancel (by positivity) (by finiteness)

/-- The plan of `P551.Gap6` with the two repaired gaps. -/
theorem Gap6_plan (h1 : RoutesTight) (h2 : CriticalFK.P967.Gap2) (h3 : SizesGood)
    (h4 : CriticalFK.P967.Gap4) (h5 : CriticalFK.P967.Gap5) (h6 : CriticalFK.P967.Gap6) : CriticalFK.P551.Gap6 :=
  have hq := QueryPaths_of h1 h2 h3
  ⟨fun hb => ReferenceTight_of (ReferencePaths_of hq ReferenceDisks_of hb) hb,
    fun hb => ActualTight_of (PayloadPaths_of hq h4 hb) (CutPaths_of h5 h6) hb⟩

/-- What is left of the plan of `P551.Gap6`: the repaired Gap3 and the four other gaps. -/
theorem Gap6_rest (h2 : CriticalFK.P967.Gap2) (h3 : CriticalFK.P1661.SizesGood) (h4 : CriticalFK.P967.Gap4)
    (h5 : CriticalFK.P967.Gap5) (h6 : CriticalFK.P967.Gap6) : CriticalFK.P551.Gap6 :=
  Gap6_plan RoutesTight_of h2 h3 h4 h5 h6

#print axioms Gap6_rest
end CriticalFK.P1661
