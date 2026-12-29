import CriticalFK.P650Defs
import CriticalFK.P485Exists
import CriticalFK.P475Couple
import CriticalFK.P723Exact

/-! P650: the two choices of `P650Defs` exist: a disk drawn again inside of its class, and a Borel version of the nested loops. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical unitInterval
namespace CriticalFK.P650
open S44 (levelLaw cutConst)
open S48 (LoopDisk unitLaw)

instance K1_prob : IsProbabilityMeasure (S05.K 2 1) := P101.K_prob P158.l44 (Or.inr rfl) one_pos
instance lev_prob (c : ℝ) : IsProbabilityMeasure (levelLaw c) := P475.level_prob c
instance unitLaw_prob : IsProbabilityMeasure unitLaw := by unfold unitLaw; infer_instance

lemma standard_D : StandardBorelSpace S05.D := by
  have := P189.finite_standard (X := ℂ)
  have : StandardBorelSpace S04.StripField := LQGMetric.standardBorelSpace_distOn _
  exact inferInstanceAs (StandardBorelSpace ((S04.StripField × FiniteMeasure ℂ × FiniteMeasure ℂ) × ℂ))

lemma standard_fld : StandardBorelSpace (Fld dWin) := LQGMetric.standardBorelSpace_distOn _

lemma standard_smp : StandardBorelSpace Smp := by
  have := standard_D
  have := standard_fld
  exact inferInstanceAs (StandardBorelSpace ((S05.D × (ℝ × Fld dWin)) × (ℕ → S05.D × (I × Fld dWin))))

theorem ae_ok : ∀ᵐ d ∂S05.K 2 1, P107.Ok d := P157.ok_ae P158.l44 one_pos

theorem rs_ex : ∃ f, IsResample f := by
  have := standard_D
  have m : Measurable fun d : S05.D => (d, P107.root 2 d) := measurable_id.prodMk (P107.measurable_root 2)
  have : IsProbabilityMeasure ((S05.K 2 1).map fun d => (d, P107.root 2 d)) :=
    (Measure.isProbabilityMeasure_map_iff m.aemeasurable).2 inferInstance
  obtain ⟨f, hf, h⟩ := P191.noise (Q := (S05.K 2 1).map fun d => (d, P107.root 2 d))
  refine ⟨f, hf, ?_⟩
  rwa [Measure.map_map measurable_snd m] at h

theorem rs_spec : IsResample rs := by unfold rs; rw [dite_eq_left rs_ex]; exact rs_ex.choose_spec

theorem nst_ex : ∃ F, IsNest F := by
  have hν : S43.IsNestedCLE4In (IGBlueprint.onSphere dWin) (ST3.nestedDiskLaw 1 zero_lt_one) := by
    have h := (P723.nestedDisk.1 dWin P465.dom_disk).exists
    rw [P475.disk_one] at h ⊢
    exact Classical.epsilon_spec h
  obtain ⟨F, mF, eF, hF⟩ := P38.s43_disk_witness hν
  refine ⟨mF.mk F, mF.measurable_mk, (Measure.map_congr mF.ae_eq_mk).symm.trans eF, ?_⟩
  filter_upwards [hF, mF.ae_eq_mk] with h h1 h2
  rw [← h2]; exact h1

theorem nst_spec : IsNest nst := by unfold nst; rw [dite_eq_left nst_ex]; exact nst_ex.choose_spec

/-- The redrawn disk: law, and its class. -/
theorem rs_law : (((S05.K 2 1).map (P107.root 2)).prod (volume : Measure I)).map (fun z => rs z.1 z.2) = S05.K 2 1 := by
  have h := congrArg (Measure.map Prod.fst) rs_spec.2
  have m : Measurable fun z : S05.D × I => (rs z.1 z.2, z.1) := rs_spec.1.prodMk measurable_fst
  have m2 : Measurable fun d : S05.D => (d, P107.root 2 d) := measurable_id.prodMk (P107.measurable_root 2)
  rw [Measure.map_map measurable_fst m, Measure.map_map measurable_fst m2] at h
  exact h.trans Measure.map_id

theorem rs_class : ∀ᵐ z ∂((S05.K 2 1).map (P107.root 2)).prod (volume : Measure I),
    P107.Ok (rs z.1 z.2) ∧ P107.root 2 (rs z.1 z.2) = z.1 := by
  have := standard_D
  have : MeasurableEq S05.D := by let := upgradeStandardBorel S05.D; infer_instance
  have m : Measurable fun z : S05.D × I => (rs z.1 z.2, z.1) := rs_spec.1.prodMk measurable_fst
  have hS : MeasurableSet {q : S05.D × S05.D | P107.Ok q.1 ∧ P107.root 2 q.1 = q.2} :=
    (P107.measurableSet_ok.preimage measurable_fst).inter
      (measurableSet_eq_fun ((P107.measurable_root 2).comp measurable_fst) measurable_snd)
  have h : ∀ᵐ q ∂(S05.K 2 1).map (fun d => (d, P107.root 2 d)), P107.Ok q.1 ∧ P107.root 2 q.1 = q.2 :=
    (ae_map_iff (measurable_id.prodMk (P107.measurable_root 2)).aemeasurable hS).2 (ae_ok.mono fun d hd => ⟨hd, rfl⟩)
  rw [← rs_spec.2] at h
  exact ae_of_ae_map m.aemeasurable h

end CriticalFK.P650
