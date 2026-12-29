import CriticalFK.P474Tours
import CriticalFK.P474Inputs

/-! The endpoint regularity used in clock comparison is a Borel event. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P474
open S07

theorem measurableSet_inTour :
    MeasurableSet {p : S05.Geometry × ℝ≥0 | S44.InTour p.1 p.2} := by
  have he : {p : S05.Geometry × ℝ≥0 | S44.InTour p.1 p.2} =
      ⋃ n : ℕ, {p | P106.has n p.1} ∩
        {p | (P106.ends n p.1).1 < p.2} ∩ {p | p.2 < (P106.ends n p.1).2} := by
    ext p
    simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff]
    constructor
    · rintro ⟨n, a, b, hn, ha, hb⟩
      obtain ⟨h, rfl, rfl⟩ := P106.exc_iff.1 hn
      exact ⟨n, ⟨h, ha⟩, hb⟩
    · rintro ⟨n, ⟨hn, ha⟩, hb⟩
      exact ⟨n, _, _, P106.exc_iff.2 ⟨hn, rfl, rfl⟩, ha, hb⟩
  rw [he]
  exact MeasurableSet.iUnion fun n =>
    ((P106.has_meas n).preimage measurable_fst).inter
      (measurableSet_lt ((P106.ends_meas n).comp measurable_fst).fst measurable_snd)
      |>.inter (measurableSet_lt measurable_snd ((P106.ends_meas n).comp measurable_fst).snd)

theorem endpointRegular_iff (g : S05.Geometry) : EndpointRegular g ↔
    ∀ n, P106.has n g → (P106.ends n g).1 < (P106.ends n g).2 ∧
      ¬ S44.InTour g (P106.ends n g).1 ∧ ¬ S44.InTour g (P106.ends n g).2 := by
  constructor
  · intro h n hn
    exact h n _ _ (P106.exc_iff.2 ⟨hn, rfl, rfl⟩)
  · intro h n a b hn
    obtain ⟨he, rfl, rfl⟩ := P106.exc_iff.1 hn
    exact h n he

theorem measurableSet_endpointRegular : MeasurableSet {g | EndpointRegular g} := by
  have he : {g | EndpointRegular g} = ⋂ n : ℕ, {g | P106.has n g}ᶜ ∪
      ({g | (P106.ends n g).1 < (P106.ends n g).2} ∩
        {g | S44.InTour g (P106.ends n g).1}ᶜ ∩
        {g | S44.InTour g (P106.ends n g).2}ᶜ) := by
    ext g
    simp only [mem_setOf_eq, endpointRegular_iff, mem_iInter, mem_union,
      mem_compl_iff, mem_inter_iff]
    constructor
    · intro h n
      by_cases hn : P106.has n g
      · exact Or.inr ⟨⟨(h n hn).1, (h n hn).2.1⟩, (h n hn).2.2⟩
      · exact Or.inl hn
    · intro h n hn
      rcases h n with h0 | h1
      · exact False.elim (h0 hn)
      · exact ⟨h1.1.1, h1.1.2, h1.2⟩
  rw [he]
  refine MeasurableSet.iInter fun n => (P106.has_meas n).compl.union ?_
  exact ((measurableSet_lt (P106.ends_meas n).fst (P106.ends_meas n).snd).inter
    (measurableSet_inTour.preimage (measurable_id.prodMk (P106.ends_meas n).fst)).compl).inter
    (measurableSet_inTour.preimage (measurable_id.prodMk (P106.ends_meas n).snd)).compl

theorem crit_endpoints : ∀ᵐ J ∂gffLaw hWin (fun _ => 0), EndpointRegular (S44.crit J) := by
  by_cases H : ∃ G, S44.IsCritMap G
  · exact (S44.crit_spec H).2.2.mono fun _ h => tour_endpoints h
  · exact ae_of_all _ fun J n a b hn => by
      rw [S44.crit, dite_eq_right H] at hn
      cases hn

theorem critLaw_endpoints : ∀ᵐ g ∂S44.critLaw, EndpointRegular g :=
  S44.ae_critLaw measurableSet_endpointRegular.nullMeasurableSet crit_endpoints

theorem signed_endpoints (ht : S44.Q13_transport) {z : ℝ × ℝ}
    (hz : z ∈ F04.positiveQuadrant) (c : ℝ) :
    ∀ᵐ w ∂signedInputLaw z c, EndpointRegular (S44.signedSample c w).2 := by
  have := marked_prob hz
  have := S44.critLaw_prob
  have H : ∀ᵐ p ∂S44.cutLaw z, EndpointRegular p.2 :=
    Measure.quasiMeasurePreserving_snd.ae critLaw_endpoints
  rw [← (ht.2.2 z hz c).2] at H
  exact ae_of_ae_map (ht.2.2 z hz c).1 H

end CriticalFK.P474
