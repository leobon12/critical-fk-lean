import CriticalFK.P617Plan
import CriticalFK.P791Length
import CriticalFK.P791Good
import CriticalFK.P791Geom

/-! P791: the inverted record of a cut of the sphere is a valid cut (`P617.Gap1`). -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P791
open S49 ST3 Lib.SphereTopology P626

theorem field_inv (h : CField) : chg 2 deletedPlane S49.inv h = inverseField h := by
  unfold inverseField
  congr 1
  funext z
  simp only [S49.inv, one_div]

/-- The pathwise statement: one good field of finite area suffices. -/
theorem flip_hole {h : CField} {Γ : LoopCollection} {L : Loop} {p : ℂ} {O : Rim} {I : Core}
    (H : LoopHole deletedPlane pole h Γ L p O I)
    (hg : P47.CriticalGood h) (hfin : mass 2 h < ⊤) :
    LoopHole deletedPlane pole (inverseField h) (P617.flipLoops Γ) (inverseLoop L) p⁻¹
      (P617.fullRim I) O.core := by
  have hs := H.simple
  have h0 := H.around
  have hp : pole ∉ L.trace := by
    intro hp
    obtain ⟨z, -, he⟩ := H.sub hp
    exact OnePoint.coe_ne_infty z he
  have hq : O.1 = 0 := P617.sphere_rim_zero (r := (((h, Γ), L), p, O, I)) H
  have hmass := (P617.sphere_side_masses (r := (((h, Γ), L), p, O, I)) H).1
  have hn : ‖O.1‖ = 0 := by rw [hq, norm_zero]
  obtain ⟨b, hb, hIf, hbl, -⟩ := H.inner
  obtain ⟨a, ha, -, hOf, hal, -⟩ := H.outer
  have hmatch := H.match_len 0 (by rw [hn]; exact le_rfl)
  rw [hn] at ha hal
  have hO0 : O.core.1 = chg 2 pWin a h := by
    change O.2.1 0 = _
    rw [hOf, rimFields, ite_eq_left (by rw [hn]; exact le_rfl)]
    rfl
  have hUo : (0 : ℂ) ∉ outside deletedPlane L := by
    intro hh
    have := hh.1
    rw [points_deleted] at this
    exact this rfl
  have hUi : (0 : ℂ) ∉ inside L := fun hh => hh.2 rfl
  have ha' := inverse_outer_chart hs hp h0 ha
  have hb' := inverse_inner_chart hs hp h0 hb
  have hs' := inverseLoop_simple hs
  have hp' := inverseLoop_pole h0
  have h0' := inverseLoop_around hs hp h0
  have hg' : P47.CriticalGood (inverseField h) :=
    P468.critical_good_chg hg MoT.S04C1.conf_inv_plane
  have hsub' : (inverseLoop L).trace ⊆ pt '' points deletedPlane := by
    intro x hx
    induction x using OnePoint.rec with
    | infty => exact (hp' hx).elim
    | coe z =>
      refine ⟨z, ?_, rfl⟩
      rw [points_deleted]
      rintro (rfl : z = 0)
      rw [inverseLoop_trace] at hx
      have := (mem_invert_image L.trace (pt 0)).1 hx
      rw [show invertHomeo (pt 0) = pole from invert_pt_zero] at this
      exact hp this
  have hperim : perim 2 O.core.1 = perim 2 I.1 := hmatch.1
  have hrim : (P617.fullRim I).2.1 = rimFields (fun z => (b z)⁻¹) 0 (inverseField h) := by
    funext n
    have hr0 : (0 : ℝ) ≤ radius n := (radius_mem n).1
    have hid : Conf id (ringWin (radius n)) pWin :=
      ⟨differentiableOn_id, injOn_id _, fun z hz => P617.ring_le_pWin n hz⟩
    rw [rimFields, ite_eq_left (by rwa [norm_zero]),
      inverse_chart_field (ringChart_conf_collar hb (inner_subset_deleted L) hr0)]
    change chg 2 (ringWin (radius n)) id I.1 = _
    rw [hIf, chg_comp 2 (ringChart_conf hb (inner_subset_deleted L)) hid]
    rfl
  have hq' : (P617.fullRim I).1 = 0 := rfl
  have hn' : ‖(P617.fullRim I).1‖ = 0 := by rw [hq', norm_zero]
  refine ⟨hs', h0', hsub', ?_, ?_, ?_, ?_⟩
  · refine ⟨_, ha', ?_, ?_, ?_⟩
    · rw [hO0, inverse_outer_field ha]
    · rw [inverseLoop_inside hs hp h0]
      exact loops_flip ha hUo hal
    · rw [hO0, ← inverse_outer_field ha]
      exact inner_area_map ha' (inner_subset_deleted _) hg'
  · refine ⟨_, by rw [hn']; exact hb', ?_, hrim, ?_, ?_⟩
    · rw [hn', hq']
      exact inverse_inner_mark hs hp h0 hb
    · rw [hn', inverseLoop_outside hs hp h0]
      exact loops_flip hb hUi hbl
    · rw [hrim]
      exact rim_area_map (q := 0) (by rw [norm_zero]; exact hb') hg'
  · intro n _
    have hc : circleLen 2 ((P617.fullRim I).2.1 n) = circleLen 2 I.1 :=
      circleLen_collar (radius_mem n).1 (radius_mem n).2 H.finite.1.1
    refine ⟨(congrArg (fun μ : Measure ℂ => μ univ) hc).trans hperim.symm, ?_⟩
    intro a₁ b₁ ha₁ hb₁ t
    rw [hn'] at ha₁
    have e1 := P612.inner_chart_unique hs' hp' h0' hb₁ ha'
    have e2 := (P613.outer_chart_unique (Or.inr rfl) hs' hsub' h0' ha₁ hb').2
    have hl : label 2 ((P617.fullRim I).2.1 n) (-t) = label 2 I.1 (-t) :=
      congrArg (fun μ => S04.boundaryLabel μ 1 (-t)) hc
    rw [hl]
    have m1 : label 2 O.core.1 t ∈ S04.boundaryCircle :=
      P91.label_mem (circleLen 2 O.core.1) one_edge t
    have m2 : label 2 I.1 (-t) ∈ S04.boundaryCircle :=
      P91.label_mem (circleLen 2 I.1) one_edge (-t)
    have hh := hmatch.2 a b (by rw [hn]; exact ha) hb (-t)
    rw [neg_neg] at hh
    refine (e1 (Or.inr m1)).trans (Eq.trans ?_ (e2 (Or.inr m2)).symm)
    exact congrArg (fun z : ℂ => z⁻¹) hh.symm
  · have hpos : 0 < perim 2 O.core.1 := by rw [hperim]; exact H.finite.1.1
    have hlt : perim 2 O.core.1 < ⊤ := by rw [hperim]; exact H.finite.1.2.1
    refine ⟨⟨hpos, hlt, ?_⟩, ?_⟩
    · refine lt_of_le_of_lt ?_ hfin
      exact hmass.le.trans (measure_mono (subset_univ _))
    · rw [hperim]
      refine circleLength_of_labels (a := a) (b := b)
        (ENNReal.toReal_pos H.finite.1.1.ne' H.finite.1.2.1.ne) H.finite.2
        (P625.length_supported _) ?_ (ha.inj.mono subset_union_right)
        (hb.inj.mono subset_union_right) (ha.edge.trans hb.edge.symm)
        (hmatch.2 a b (by rw [hn]; exact ha) hb)
      rw [ENNReal.ofReal_toReal H.finite.1.2.1.ne]
      exact hperim

/-- **The inverted cut is a cut**, almost surely. -/
theorem Gap1_of : P617.Gap1 := by
  intro _ J hJ
  filter_upwards [hJ.valid, cut_field_ae hJ twoEnded_good,
    cut_field_ae hJ P602.twoEnded_positiveFinite] with r H hg hm
  have hh := flip_hole H hg hm.2
  rw [← field_inv] at hh
  exact hh

end CriticalFK.P791

#print axioms CriticalFK.P791.Gap1_of
