import CriticalFK.P206Coding
import CriticalFK.P208Geometry
import CriticalFK.S10StatementsWalls

noncomputable section
open MeasureTheory ProbabilityTheory Set
open IGBlueprint hiding Wall
namespace CriticalFK.P208
open S10

theorem measurableEmbedding_graph {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableEq Y] {f : X → Y} (hf : Measurable f) :
    MeasurableEmbedding (fun x => (x, f x)) := by
  have hr : range (fun x => (x, f x)) = {y | y.2 = f y.1} := by
    ext y
    exact ⟨fun ⟨x, h⟩ => by simp only [← h, mem_ofPred_eq],
      fun h => ⟨y.1, Prod.ext rfl h.symm⟩⟩
  apply MeasurableEmbedding.of_measurable_inverse (measurable_id.prodMk hf)
    (g := Prod.fst) _ measurable_fst (fun _ => rfl)
  change MeasurableSet (range (fun x => (x, f x)))
  rw [hr]
  exact measurableSet_eq_fun measurable_snd (hf.comp measurable_fst)

theorem measurable_selectedWall (n : ℕ) :
    Measurable (fun S : WallSystem => selectedWall S n) :=
  (P206.measurable_option_getD _).comp (measurable_pi_apply n)

theorem measurable_wallSelected (n : ℕ) :
    MeasurableSet {x : WallSample | (x.2 n).isSome} := by
  have he : {x : WallSample | (x.2 n).isSome} =
      (fun x : WallSample => x.2 n) ⁻¹' {o | o ≠ none} := by
    ext x
    change (x.2 n).isSome = true ↔ x.2 n ≠ none
    cases x.2 n <;> simp
  rw [he]
  exact ((measurable_pi_apply n).comp measurable_snd)
    (Lib.N34_2.measurableSet_option_ne_none _)

/-- Zero Campbell counts are exactly simultaneous statements about all walls
of a sample. No measurability assumption on the tested predicate is needed. -/
theorem ae_wallCampbell_iff (Q : Measure WallSample) (R : PalmSample → Prop) :
    (∀ᵐ x ∂wallCampbell Q, R x) ↔
      ∀ᵐ x ∂Q, ∀ W, Occurs x.2 W → R (x, W) := by
  let := P206.wall_standardBorel
  unfold wallCampbell
  rw [Measure.ae_sum_iff]
  have hmap (n : ℕ) : MeasurableEmbedding
      (fun x : WallSample => (x, selectedWall x.2 n)) :=
    measurableEmbedding_graph ((measurable_selectedWall n).comp measurable_snd)
  constructor
  · intro h
    have hn : ∀ n, ∀ᵐ x ∂Q, (x.2 n).isSome → R (x, selectedWall x.2 n) := by
      intro n
      exact (ae_restrict_iff' (measurable_wallSelected n)).mp
        ((hmap n).ae_map_iff.mp (h n))
    filter_upwards [ae_all_iff.mpr hn] with x hx
    intro W hW
    obtain ⟨n, hn⟩ := hW
    have hR := hx n (by simp [hn])
    simpa only [selectedWall, hn, Option.getD_some] using hR
  · intro h n
    apply (hmap n).ae_map_iff.mpr
    apply (ae_restrict_iff' (measurable_wallSelected n)).mpr
    filter_upwards [h] with x hx hsome
    obtain ⟨W, hn⟩ := Option.isSome_iff_exists.mp hsome
    simpa only [selectedWall, hn, Option.getD_some] using hx W ⟨n, hn⟩

/-- The same countable principle for properly observed arcs. -/
theorem ae_arcCampbell_iff {B : Window}
    (he : ArcEnumerator B (arcEnumeration B)) (p : Bool) (R : ArcSample → Prop) :
    (∀ᵐ x ∂arcCampbell p B, R x) ↔
      ∀ᵐ x ∂wallCampbell (preliminaryLaw p), ∀ n,
        (arcEnumeration B x.2 n).isSome → R (x, arcAt B x.2 n) := by
  let := P206.arc_standardBorel
  unfold arcCampbell
  rw [Measure.ae_sum_iff, ae_all_iff]
  apply forall_congr'
  intro n
  rw [(measurableEmbedding_graph (f := fun x : PalmSample => arcAt B x.2 n)
    ((P206.measurable_arcAt he n).comp measurable_snd)).ae_map_iff,
    ae_restrict_iff' (P206.measurable_arcSelected he n)]
  rfl

/-- The selected physical system contains every counted preliminary wall. -/
theorem wallCampbell_matches_of (hh : S10.U6_1h) (p : Bool) :
    ∀ᵐ x ∂wallCampbell (preliminaryLaw p),
      ∃ W, Occurs (walls p x.1.1) W ∧ SameWall x.2 W := by
  apply (ae_wallCampbell_iff _ _).mpr
  filter_upwards [(hh p).1.2.1] with x hx
  exact hx.1

end CriticalFK.P208
