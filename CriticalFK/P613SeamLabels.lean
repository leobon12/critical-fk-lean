import CriticalFK.P613CollarFields

/-! P613: the two readings agree at every point of the outer loop. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric MeasureTheory IGBlueprint MoT
open scoped Classical ENNReal
namespace CriticalFK.P613
open S49 ST3

theorem ring_labels {h h' : PField} {L L' : Loop} {p p' q : ℂ} {a b : ℂ → ℂ}
    (hL : L.IsSimple) (hs : L.trace ⊆ pt '' points pWin)
    (ha : P615.FullChart ‖q‖ (outside pWin L) (flat L.trace) p a)
    (hb : P615.FullChart ‖q‖ (outside pWin L') (flat L'.trace) p' b)
    (hi : InjOn a (P615.cring ‖q‖)) (hi' : InjOn b (P615.cring ‖q‖))
    (haq : a q = 1) (hbq : b q = 1)
    (he : rimFields a q h = rimFields b q h')
    (hc : Charted h) (hc' : Charted h')
    (hp : 0 < perim 2 h) (hf : perim 2 h < ⊤)
    (hν : S04.CircleLength (circleLen 2 h) (perim 2 h).toReal)
    (hν' : S04.CircleLength (circleLen 2 h') (perim 2 h').toReal) :
    ∀ t, annularChange ‖q‖ a b (label 2 h t) = label 2 h' t := by
  obtain ⟨R, H, hR⟩ := annularChange_collar hL hs ha hb hi hi' rfl haq hbq
  have hfield := rimFields_determine (ringChart_conf ha.toRingChart inter_subset_left)
    (ringChart_conf hb.toRingChart inter_subset_left) he
  have hcollar := annularChange_field ha hb hi inter_subset_left inter_subset_left hR hfield
  exact collar_labels H
    (collar_length_covariant H (annularChange_circle ha hb hi) hc hc' hcollar)
    hp hf hν hν'

theorem label_surjective {h : PField} (hp : 0 < perim 2 h) (hf : perim 2 h < ⊤)
    (hν : S04.CircleLength (circleLen 2 h) (perim 2 h).toReal)
    {z : ℂ} (hz : z ∈ S04.boundaryCircle) : ∃ t, label 2 h t = z := by
  exact ⟨_, P91.label_cdf_turn (ENNReal.toReal_pos hp.ne' hf.ne) hν
    (by show ‖(1 : ℂ)‖ = 1; simp) hz⟩

theorem seam_labels {W : Window} {ρ : Sph} {h h' : Fld W} {Γ Γ' : LoopCollection}
    {L L' : Loop} {p p' : ℂ} {O : Rim} {I I' : Core}
    (H : LoopHole W ρ h Γ L p O I) (H' : LoopHole W ρ h' Γ' L' p' O I')
    {a a' b b' f : ℂ → ℂ}
    (ha : RingChart 0 (inside L) (flat L.trace) p a)
    (ha' : RingChart 0 (inside L') (flat L'.trace) p' a')
    (hb : RingChart ‖O.1‖ (outside W L) (flat L.trace) p b)
    (hb' : RingChart ‖O.1‖ (outside W L') (flat L'.trace) p' b')
    (hf : ∀ t, f (label 2 I.1 t) = label 2 I'.1 t) :
    ∀ z ∈ S04.boundaryCircle,
      ∃ w ∈ S04.boundaryCircle, a z = b w ∧ a' (f z) = b' w := by
  obtain ⟨v, hv, hv1⟩ := exists_rat_btwn hb.radius.2
  obtain ⟨n, hn⟩ := radius_surj v (by exact_mod_cast (norm_nonneg O.1).trans hv.le)
    (by exact_mod_cast hv1)
  have hnr : ‖O.1‖ ≤ radius n := by rw [hn]; exact hv.le
  intro z hz
  obtain ⟨t, ht⟩ := label_surjective H.finite.1.1 H.finite.1.2.1 H.finite.2 hz
  refine ⟨label 2 (O.2.1 n) (-t), P91.label_mem _ (by show ‖(1 : ℂ)‖ = 1; simp) _, ?_, ?_⟩
  · rw [← ht]; exact (H.match_len n hnr).2 b a hb ha t
  · rw [← ht, hf]; exact (H'.match_len n hnr).2 b' a' hb' ha' t

#print axioms ring_labels
#print axioms seam_labels
end CriticalFK.P613
