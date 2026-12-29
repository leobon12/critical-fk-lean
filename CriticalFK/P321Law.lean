import CriticalFK.P321Bump
import CriticalFK.P321Move

/-! P321, part 3: for a fixed direction the moved shape and the OLD area constant have a joint law with the null
sets of a product. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P321
open S01 S14

abbrev gam : Measure ℝ := gaussianReal 0 1

theorem bump_cont (L : ℝ) : Continuous (bump L) := (bump L).continuous

theorem bump_bdd (L : ℝ) : ∃ M : ℝ, ∀ z, |bump L z| ≤ M := by
  obtain ⟨M, hM⟩ := (bump_cont L).bounded_above_of_compact_support (bump L).hasCompactSupport
  exact ⟨M, hM⟩

theorem shape_move_ac (L u : ℝ) : shapeLaw.map (move (bump L) u) ≪ shapeLaw := by
  have hm : Measurable (fun Y : PlaneField => Y + regular ⊤ (fun z => u * bump L z)) :=
    Lib.N25_2.measurable_add_fld _
  have e : move (bump L) u = Prod.map id (Prod.map id
      (fun Y : PlaneField => Y + regular ⊤ (fun z => u * bump L z))) := rfl
  have : IsProbabilityMeasure (lateralLaw.map
      (fun Y : PlaneField => Y + regular ⊤ (fun z => u * bump L z))) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  rw [e]
  unfold shapeLaw
  rw [← Measure.map_prod_map _ _ measurable_id (measurable_id.prodMap hm),
    ← Measure.map_prod_map _ _ measurable_id hm, Measure.map_id]
  exact Measure.AbsolutelyContinuous.rfl.prod
    (Measure.AbsolutelyContinuous.rfl.prod (lateral_shift L u))

/-- The moved shape and the OLD constant have a joint law with the null sets of a product. -/
theorem pair_ae (hE : S01.E2_1) {L : ℝ} (hL : 0 ≤ L) {N : Set (ShapeSample × ℝ)}
    (hN : MeasurableSet N) (h0 : ∀ᵐ x ∂shapeLaw.prod gam, x ∉ N) :
    ∀ᵐ p ∂shapeLaw.prod gam, (move (bump L) p.2 p.1, oldC p.1) ∉ N := by
  have hg := bump_cont L
  have hmv := measurable_move hg
  -- the bad set in the moved coordinates
  have hF : Measurable (fun q : ShapeSample × ℝ => (q.1, oldC (move (bump L) (-q.2) q.1))) :=
    measurable_fst.prodMk (measurable_oldC.comp (hmv.comp
      (measurable_fst.prodMk measurable_snd.neg)))
  have h1 : ∀ᵐ ω ∂shapeLaw, ∀ᵐ u ∂gam, (ω, oldC (move (bump L) (-u) ω)) ∉ N := by
    filter_upwards [ae_good hE, Measure.ae_ae_of_ae_prod h0] with ω hω h2
    have h3 : volume (Prod.mk ω ⁻¹' N) = 0 := by
      refine (gaussianReal_absolutelyContinuous' 0 one_ne_zero) ?_
      exact measure_eq_zero_iff_ae_notMem.2 h2
    have hneg : ∃ z, (fun z => -bump L z) z ≠ 0 := by
      obtain ⟨z, hz⟩ := bump_ne hL
      exact ⟨z, neg_ne_zero.2 hz⟩
    have hb : ∃ M : ℝ, ∀ z, |(fun z => -bump L z) z| ≤ M := by
      obtain ⟨M, hM⟩ := bump_bdd L
      exact ⟨M, fun z => by simpa only [abs_neg] using hM z⟩
    filter_upwards [oldC_ac hg.neg hb hneg hω h3] with u hu
    have e : move (bump L) (-u) ω = move (fun z => -bump L z) u ω := by
      unfold move
      simp only [neg_mul, mul_neg]
    rw [e]
    exact hu
  have h2 := (Measure.ae_ae_comm (p := fun ω u => (ω, oldC (move (bump L) (-u) ω)) ∉ N)
    (hF hN.compl)).1 h1
  have hT : Measurable (fun p : ShapeSample × ℝ => (move (bump L) p.2 p.1, oldC p.1)) :=
    hmv.prodMk (measurable_oldC.comp measurable_fst)
  refine (Measure.ae_prod_iff_ae_ae (hT hN.compl)).2 ?_
  refine (Measure.ae_ae_comm (p := fun ω u => (move (bump L) u ω, oldC ω) ∉ N)
    (hT hN.compl)).2 ?_
  filter_upwards [h2] with u hu
  have hmu : Measurable (move (bump L) u) := hmv.comp (measurable_id.prodMk measurable_const)
  filter_upwards [ae_of_ae_map hmu.aemeasurable ((shape_move_ac L u).ae_le hu)] with ω hω
  rwa [move_neg hg] at hω

end CriticalFK.P321
