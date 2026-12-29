import CriticalFK.P801RecoveryDefs
import CriticalFK.P205Lift
import CriticalFK.P205Level

/-! Counting-Palm facts for an arbitrary preliminary witness. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1013
open S10 P801

/-- An arbitrary samplewise predicate can be transported through counting.
The graph embedding avoids assuming that the predicate is measurable. -/
theorem ae_wallCampbell_iff {Q : Measure WallSample} {P : PalmSample → Prop} :
    (∀ᵐ x ∂wallCampbell Q, P x) ↔
      ∀ᵐ x ∂Q, ∀ W, Occurs x.2 W → P (x, W) := by
  let := P204.wall_measurableEq
  rw [wallCampbell, Measure.ae_sum_iff]
  have he (n : ℕ) :
      (∀ᵐ x ∂(Q.restrict {x | (x.2 n).isSome}).map
        (fun x => (x, selectedWall x.2 n)), P x) ↔
      ∀ᵐ x ∂Q, (x.2 n).isSome → P (x, selectedWall x.2 n) := by
    have hm : Measurable (fun x : WallSample => selectedWall x.2 n) :=
      (P203.measurable_selectedWall n).comp
      (measurable_snd : Measurable (Prod.snd : WallSample → WallSystem))
    have hs : MeasurableSet {x : WallSample | (x.2 n).isSome} :=
      P204.measurableSet_isSome.preimage ((measurable_pi_apply n).comp
        (measurable_snd : Measurable (Prod.snd : WallSample → WallSystem)))
    rw [(P204.measurableEmbedding_graph hm).ae_map_iff,
      ae_restrict_iff' hs]
    rfl
  simp_rw [he]
  rw [← ae_all_iff]
  apply eventually_congr
  apply Eventually.of_forall
  intro x
  constructor
  · intro hx W hW
    obtain ⟨n, hn⟩ := hW
    have hh := hx n (by simp [hn])
    simpa only [selectedWall, hn, Option.getD_some] using hh
  · intro hx n hn
    exact hx _ ⟨n, P203.occupied_selectedWall hn⟩

theorem ae_counted_valid {p : Bool} {Q : Measure WallSample}
    (hQ : PreliminaryCoupling p Q) :
    ∀ᵐ x ∂wallCampbell Q, x.2.Valid := by
  apply ae_wallCampbell_iff.2
  filter_upwards [hQ.2.2.1] with x hx W hW
  exact (hx.1.1 W hW).1

/-- The selected normalized lift has a Borel version for every witness. -/
theorem exists_measurable_lift {p : Bool} {Q : Measure WallSample}
    (hQ : PreliminaryCoupling p Q) :
    ∃ L : PalmSample → PlaneField, Measurable L ∧
      ∀ᵐ x ∂wallCampbell Q, L x = liftAtWall x.1.1 x.2 := by
  have hm := P205.lift_aem hQ.2.2.2.2.2 (ae_counted_valid hQ)
  exact ⟨hm.mk _, hm.measurable_mk, hm.ae_eq_mk.symm⟩

end CriticalFK.P1013
