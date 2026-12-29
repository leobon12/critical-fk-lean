import CriticalFK.P1065Defs
import CriticalFK.P208Circle

/-! For Jordan sides a proper boundary component exists exactly when the
second loop meets the first side without lying in it. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P1065
open S10 P801

theorem cis_period (t : ℝ) (n : ℤ) : cis (t + n * (2 * Real.pi)) = cis t := by
  unfold cis
  have : ((t + n * (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
      (t : ℂ) * Complex.I + n * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [this, Complex.exp_periodic.int_mul n]

theorem properBoundary_iff {Q : Set ST3.Sphere} (hQ : IsOpen Q) {V : S10.Wall}
    (hV : V.Valid) (t : Side) :
    ProperBoundaryComponent Q (V.side t) ↔
      (V.loop.trace ∩ Q).Nonempty ∧ ¬ V.loop.trace ⊆ Q := by
  have hfr : frontier (V.side t) = V.loop.trace := (P209.sides hV t).frontierA
  have hdis : Disjoint (frontier Q) Q := disjoint_frontier_iff_isOpen.mpr hQ
  constructor
  · rintro ⟨f, hf, hi, I, _, _, ⟨u, hu⟩, _, hIQ, hl, _⟩
    have hmem : ∀ r : ℝ, f (pt (cis r)) ∈ V.loop.trace := fun r => by
      rw [← hfr, ← P208.extended_frontier hf hi]
      exact mem_image_of_mem f (P208.cpt_frontier r)
    exact ⟨⟨_, hmem u, hIQ u hu⟩, fun h => hdis.le_bot ⟨hl, h (hmem _)⟩⟩
  · rintro ⟨⟨x, hx, hxQ⟩, hn⟩
    obtain ⟨hf, hi⟩ := P205.sideChart_spec hV t
    set f := sideChart V t
    have himg : ∀ y ∈ V.loop.trace, ∃ r : ℝ, f (pt (cis r)) = y := by
      intro y hy
      rw [← hfr, ← P208.extended_frontier hf hi, ← P208.cpt_full_turn 0] at hy
      obtain ⟨_, ⟨r, _, rfl⟩, rfl⟩ := hy
      exact ⟨r, rfl⟩
    have hc : Continuous fun r : ℝ => f (pt (cis r)) :=
      hf.2.comp_continuous P208.cpt_continuous
        (fun r => frontier_subset_closure (P208.cpt_frontier r))
    let A : Set ℝ := (fun r : ℝ => f (pt (cis r))) ⁻¹' Q
    have hA : IsOpen A := hQ.preimage hc
    obtain ⟨u, hu⟩ := himg x hx
    obtain ⟨y, hy, hyQ⟩ := not_subset.1 hn
    obtain ⟨w, hw⟩ := himg y hy
    have huA : u ∈ A := by change f _ ∈ Q; rw [hu]; exact hxQ
    have h2 : (0 : ℝ) < 2 * Real.pi := by positivity
    have hwA : ∀ n : ℤ, w + n * (2 * Real.pi) ∉ A := fun n h => hyQ (by
      change f (pt (cis _)) ∈ Q at h
      rwa [cis_period, hw] at h)
    let n : ℤ := ⌊(u - w) / (2 * Real.pi)⌋
    have hn1 : w + n * (2 * Real.pi) ≤ u := by
      have := (le_div_iff₀ h2).1 (Int.floor_le ((u - w) / (2 * Real.pi)))
      linarith
    have hn2 : u < w + (n + 1 : ℤ) * (2 * Real.pi) := by
      have := (div_lt_iff₀ h2).1 (Int.lt_floor_add_one ((u - w) / (2 * Real.pi)))
      push_cast
      linarith
    let I := connectedComponentIn A u
    have hIA : I ⊆ A := connectedComponentIn_subset _ _
    have hIc : IsConnected I := isConnected_connectedComponentIn_iff.2 huA
    have hIo : IsOpen I := hA.connectedComponentIn
    have huI : u ∈ I := mem_connectedComponentIn huA
    have hlow : ∀ r ∈ I, w + n * (2 * Real.pi) < r := fun r hr => by
      by_contra h
      exact hwA n (hIA (hIc.isPreconnected.ordConnected.out hr huI ⟨not_lt.1 h, hn1⟩))
    have hupp : ∀ r ∈ I, r < w + (n + 1 : ℤ) * (2 * Real.pi) := fun r hr => by
      by_contra h
      exact hwA (n + 1) (hIA (hIc.isPreconnected.ordConnected.out huI hr ⟨hn2.le, not_lt.1 h⟩))
    have hbb : BddBelow I := ⟨_, fun r hr => (hlow r hr).le⟩
    have hba : BddAbove I := ⟨_, fun r hr => (hupp r hr).le⟩
    have hne : I.Nonempty := ⟨u, huI⟩
    have hend : ∀ r ∈ closure I, r ∉ I → f (pt (cis r)) ∈ frontier Q := by
      intro r hr hrI
      rw [hQ.frontier_eq]
      refine ⟨closure_mono (image_subset_iff.2 hIA)
        (image_closure_subset_closure_image hc (mem_image_of_mem _ hr)), fun hrA => hrI ?_⟩
      have hs : IsPreconnected (insert r I) :=
        hIc.isPreconnected.subset_closure (subset_insert r I)
          (insert_subset hr subset_closure)
      exact hs.subset_connectedComponentIn (mem_insert_of_mem _ huI)
        (insert_subset hrA hIA) (mem_insert r I)
    have hinf : sInf I ∉ I := fun h => by
      obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hIo _ h
      have := csInf_le hbb (hb (show sInf I - ε / 2 ∈ Metric.ball (sInf I) ε by
        rw [Metric.mem_ball, Real.dist_eq]; rw [show sInf I - ε / 2 - sInf I = -(ε / 2) by ring,
          abs_neg, abs_of_pos (by linarith)]; linarith))
      linarith
    have hsup : sSup I ∉ I := fun h => by
      obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hIo _ h
      have := le_csSup hba (hb (show sSup I + ε / 2 ∈ Metric.ball (sSup I) ε by
        rw [Metric.mem_ball, Real.dist_eq]; rw [show sSup I + ε / 2 - sSup I = ε / 2 by ring,
          abs_of_pos (by linarith)]; linarith))
      linarith
    refine ⟨f, hf, hi, I, hIo, hIc, hne, (Metric.isBounded_Icc _ _).subset
      (fun r hr => ⟨(hlow r hr).le, (hupp r hr).le⟩), fun r hr => hIA hr,
      hend _ (csInf_mem_closure hne hbb) hinf, hend _ (csSup_mem_closure hne hba) hsup, ?_⟩
    have h3 : w + n * (2 * Real.pi) ≤ sInf I := le_csInf hne fun r hr => (hlow r hr).le
    have h4 : sSup I ≤ w + (n + 1 : ℤ) * (2 * Real.pi) := csSup_le hne fun r hr => (hupp r hr).le
    push_cast at h4
    linarith

#print axioms properBoundary_iff

end CriticalFK.P1065
