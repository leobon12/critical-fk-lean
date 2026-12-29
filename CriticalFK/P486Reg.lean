import CriticalFK.P486Side
import CriticalFK.P84Loop

/-! P486: the region of the relation is the closed collared disk; the loop is the interface through the ring. -/
noncomputable section
open Set Topology
open scoped Classical
namespace CriticalFK.P486
open ST1 S03 P84 P84.RingData

variable {n n' : ℕ+} {k : ℕ}

theorem tr_mem {p : Triangle} (h : p.val.2 ≤ 1/3) (h' : p.val.1 ≤ 2 * p.val.2) : ∃ σ ρ : II, p = tr σ ρ := by
  obtain ⟨h1, h2, h3⟩ := coord p
  by_cases h0 : p.val.2 = 0
  · refine ⟨0, 0, Subtype.ext (Prod.ext ?_ ?_)⟩
    · change p.val.1 = 2 * (0:ℝ) * 0 / 3; linarith
    · change p.val.2 = (0:ℝ) / 3; linarith
  · have h4 : 0 < p.val.2 := lt_of_le_of_ne h2 (Ne.symm h0)
    refine ⟨⟨p.val.1 / (2 * p.val.2), by positivity, by rw [div_le_one (by positivity)]; exact h'⟩, ⟨3 * p.val.2, by positivity, by linarith⟩,
      Subtype.ext (Prod.ext ?_ ?_)⟩
    · change p.val.1 = 2 * (3 * p.val.2) * (p.val.1 / (2 * p.val.2)) / 3; field_simp
    · change p.val.2 = 3 * p.val.2 / 3; ring
theorem we_mem {p : Triangle} (h : p.val.1 + p.val.2 ≤ 1/3) : ∃ σ ρ : II, p = we σ ρ := by
  obtain ⟨h1, h2, h3⟩ := coord p
  by_cases h0 : p.val.1 + p.val.2 = 0
  · refine ⟨0, 0, Subtype.ext (Prod.ext ?_ ?_)⟩
    · change p.val.1 = (0:ℝ) * 0 / 3; linarith
    · change p.val.2 = (0:ℝ) * (1 - 0) / 3; linarith
  · have h4 : 0 < p.val.1 + p.val.2 := lt_of_le_of_ne (by linarith) (Ne.symm h0)
    refine ⟨⟨p.val.1 / (p.val.1 + p.val.2), by positivity, by rw [div_le_one h4]; linarith⟩, ⟨3 * (p.val.1 + p.val.2), by positivity, by linarith⟩,
      Subtype.ext (Prod.ext ?_ ?_)⟩
    · change p.val.1 = 3 * (p.val.1 + p.val.2) * (p.val.1 / (p.val.1 + p.val.2)) / 3; field_simp
    · change p.val.2 = 3 * (p.val.1 + p.val.2) * (1 - p.val.1 / (p.val.1 + p.val.2)) / 3; field_simp; ring

theorem ori_ori (j : ℕ) (σ : II) : ori j (ori j σ) = σ := by unfold ori; split_ifs <;> simp

namespace CutOn
variable {s s' : Bool} {M : Decorated n} {M' : Decorated n'} {D : Disk k} {R I R' I' : Type} {G : RingData R I} {G' : RingData R' I'}
  [Finite I] [Finite I'] (C : CutOn s M D G) (C' : CutOn s' M' D G')

/-- The members of a fan are ring flags; the parameter `ρ` is the height. -/
theorem fan_ht (b : BD D) {j : ℕ} (hj : j ≤ 2 * C.len b + 1) (σ ρ : II) : C.Ring (C.arc b j) ∧
    ht (ocb s M (C.arc b j)) (cpt (2 * C.len b + 1) j σ ρ) = ρ.1 / 3 := by
  rcases arc_cases C.fan b hj with ⟨h, h1⟩ | ⟨h, h1⟩ | ⟨h1, h2⟩
  · change C.arc b j = C.fl _ at h1
    have h3 : ocb s M (C.fl (.inr (b, true))) = true := C.fl_oc _
    rw [h1, h3, cpt, ite_eq_left (Or.inl h)]
    exact ⟨C.fl_ring _, rfl⟩
  · change C.arc b j = C.fl _ at h1
    change j = 2 * C.len b + 1 at h
    have h3 : ocb s M (C.fl (.inr (nxD D b, false))) = true := C.fl_oc _
    rw [h1, h3, cpt, ite_eq_left (Or.inr h)]
    exact ⟨C.fl_ring _, rfl⟩
  · obtain ⟨q, x, h3, h4, h5, -⟩ := C.arc_red b h1 h2
    have h6 : ocb s M (C.rf (G.s^[q] (C.ix b)) x) = false := by
      have h7 := C.rf_oc (G.s^[q] (C.ix b)) x
      rw [C.len_red b h3 h4] at h7
      unfold Oc at h7; simpa using h7
    have h8 : ¬ (j = 0 ∨ j = 2 * C.len b + 1) := by
      change j ≤ 2 * C.len b at h2; omega
    rw [h5, h6, cpt, ite_eq_right h8]
    refine ⟨C.ring_rf _ _, ?_⟩
    change ρ.1 * (ori j σ).1 / 3 + ρ.1 * (1 - (ori j σ).1) / 3 = ρ.1 / 3; ring

theorem rel_ht {t : Flag n} {p : Triangle} {z : FlagSphere M'.1.val} (h : Rel C.fan C'.fan t p z) :
    C.InA t p ∧ (z ∈ C'.setL ↔ C.OnL t p) := by
  cases h with
  | core a p =>
    refine ⟨Or.inl ⟨a, rfl⟩, (C'.mem_L).trans (iff_of_false (fun h => C'.inn_not ⟨a, rfl⟩ h.1) (fun h => C.inn_not ⟨a, rfl⟩ h.1))⟩
  | side b x p hp =>
    have h1 : ocb s M (C.fl (.inr (b, x))) = true := C.fl_oc _
    have h1' : ocb s' M' (C'.fl (.inr (b, x))) = true := C'.fl_oc _
    have h2 := (coord p).2.2
    refine ⟨Or.inr ⟨C.fl_ring _, ?_⟩, (C'.mem_L).trans ?_⟩
    · change ht (ocb s M (C.fl _)) p ≤ _; rw [h1]; change p.val.2 ≤ 1/3; linarith
    · change (C'.Ring (C'.fl _) ∧ ht (ocb s' M' (C'.fl _)) p = _) ↔ (C.Ring (C.fl _) ∧ ht (ocb s M (C.fl _)) p = _)
      rw [h1, h1']; exact and_congr (iff_of_true (C'.fl_ring _) (C.fl_ring _)) Iff.rfl
  | fan b j hj σ ρ =>
    obtain ⟨h1, h2⟩ := C.fan_ht b hj σ ρ
    have h3 := ρ.2.2
    refine ⟨Or.inr ⟨h1, by change ht (ocb s M (C.arc b j)) (cpt (2 * C.len b + 1) j σ ρ) ≤ 1/3; rw [h2]; linarith⟩, ?_⟩
    obtain ⟨j', hj', σ', e⟩ := C'.fan.sweep_cell b (param_mem hj σ).1 (param_mem hj σ).2
    obtain ⟨h1', h2'⟩ := C'.fan_ht b hj' σ' ρ
    rw [e, C'.fan.sweep_eq b hj']
    refine (C'.mem_L).trans ?_
    change (C'.Ring (C'.arc b j') ∧ ht (ocb s' M' (C'.arc b j')) (cpt (2 * C'.len b + 1) j' σ' ρ) = 1/3) ↔
      (C.Ring (C.arc b j) ∧ ht (ocb s M (C.arc b j)) (cpt (2 * C.len b + 1) j σ ρ) = 1/3)
    rw [h2, h2']; exact and_congr (iff_of_true h1' h1) Iff.rfl

/-- All of the closed collared disk is reached. -/
theorem exists_rel (hw : ∃ i, G.w i = true) {t : Flag n} {p : Triangle} (h : C.InA t p) : ∃ z, Rel C.fan C'.fan t p z := by
  rcases h with ⟨a, rfl⟩ | ⟨h1, h2⟩
  · exact ⟨_, Rel.core a p⟩
  · by_cases ho : Oc s M t
    · obtain ⟨⟨b, x⟩, rfl⟩ := C.ring_oc h1 ho
      rw [show ocb s M (C.fl (.inr (b, x))) = true from ho] at h2
      change p.val.2 ≤ 1/3 at h2
      by_cases h3 : 2 * p.val.2 ≤ p.val.1
      · exact ⟨_, Rel.side b x p h3⟩
      · obtain ⟨σ, ρ, rfl⟩ := tr_mem h2 (by linarith)
        cases x
        · obtain ⟨b, rfl⟩ := (core D).nx_surj b
          refine ⟨_, (Rel.fan (F := C.fan) b (2 * C.len b + 1) le_rfl (ori (2 * C.len b + 1) σ) ρ).copy (C.fan.last b) ?_ rfl⟩
          rw [cpt]; refine (ite_eq_left (Or.inr rfl)).trans ?_; rw [ori_ori]
        · refine ⟨_, (Rel.fan (F := C.fan) b 0 (Nat.zero_le _) (ori 0 σ) ρ).copy (C.fan.first b) ?_ rfl⟩
          rw [cpt]; refine (ite_eq_left (Or.inl rfl)).trans ?_; rw [ori_ori]
    · have ho' : ocb s M t = false := by simpa [Oc] using ho
      rw [ho'] at h2
      obtain ⟨σ, ρ, rfl⟩ := we_mem h2
      obtain ⟨i, x, rfl⟩ := C.ring_iff.1 h1
      have hi : G.w i = false := by simpa using fun h => ho ((C.rf_oc i x).2 h)
      obtain ⟨b, q, h3, h4, rfl⟩ := C.run_exists hw hi
      have key : ∀ j, 1 ≤ j → j ≤ 2 * C.len b → C.arc b j = C.rf (G.s^[q] (C.ix b)) x →
          ∃ z, Rel C.fan C'.fan (C.rf (G.s^[q] (C.ix b)) x) (we σ ρ) z := by
        intro j h5 h6 h7
        refine ⟨_, (Rel.fan (F := C.fan) b j (by change j ≤ 2 * C.len b + 1; omega) (ori j σ) ρ).copy h7 ?_ rfl⟩
        have h8 : ¬ (j = 0 ∨ j = 2 * C.fan.m b + 1) := by change ¬ (j = 0 ∨ j = 2 * C.len b + 1); omega
        rw [cpt]; refine (ite_eq_right h8).trans ?_; rw [ori_ori]
      cases x
      · refine key (2 * (q-1) + 1) (by omega) (by omega) ?_
        rw [C.arc_odd, show q - 1 + 1 = q by omega]
      · exact key (2 * q) (by omega) (by omega) (C.arc_even b q)

theorem reg_eq (hw : ∃ i, G.w i = true) : reg C.fan C'.fan = C.setA := by
  ext x; constructor
  · rintro ⟨t, p, z, h, rfl⟩; exact ⟨t, p, (C.rel_ht C' h).1, rfl⟩
  · rintro ⟨t, p, h, rfl⟩
    obtain ⟨z, hz⟩ := C.exists_rel C' hw h
    exact ⟨t, p, z, hz, rfl⟩

omit [Finite I'] in
/-- The flags of the ring are the flags of one interface. -/
theorem ring_comp {t₀ : Flag n} (h₀ : C.Ring t₀) (t : Flag n) : comp M t = comp M t₀ ↔ C.Ring t := by
  constructor
  · intro h
    have h1 := P70.reachable_invariant (interfaceGraph M.1.val M.2) C.Ring (fun a b hab => ?_) (SimpleGraph.ConnectedComponent.exact h)
    · rw [h1]; exact h₀
    · have h2 : ∀ a, C.Ring (across M.1.val 1 a) = C.Ring a := fun a => propext
        ⟨fun h => by have := C.ring_one h; rwa [P70.across_involutive] at this, C.ring_one⟩
      have h3 : ∀ a, C.Ring (seam M a) = C.Ring a := fun a => propext
        ⟨fun h => by have := C.ring_seam h; rwa [P70.seam_involutive] at this, C.ring_seam⟩
      rcases hab.2 with (h | h) | (h | h)
      · rw [← h, h2]
      · rw [← h]; exact (h3 a).symm
      · rw [← h, h2]
      · rw [← h]; exact h3 b
  · intro h
    obtain ⟨i₀, x₀, rfl⟩ := C.ring_iff.1 h₀
    obtain ⟨i, x, rfl⟩ := C.ring_iff.1 h
    have hb : ∀ i x, comp M (C.rf i x) = comp M (C.rf i true) := by
      intro i x
      cases x
      · have := P70.seam_component M (C.rf i true)
        rw [C.rf_seam] at this; exact this
      · rfl
    rw [hb i, hb i₀]
    refine G.ind_fwd (Q := fun i => comp M (C.rf i true) = comp M (C.rf i₀ true)) (fun i hi => ?_) rfl i
    rw [← hi, ← hb (G.s i) false, ← C.rf_one]
    exact comp_one M _

omit [Finite I'] in
theorem setL_eq {t₀ : Flag n} (h₀ : C.Ring t₀) : C.setL = interfaceTrace M.1.val M.2 (comp M t₀) := by
  ext x; constructor
  · rintro ⟨t, p, ⟨h, h1⟩, rfl⟩
    have h2 := (onSeg_co s M t p).2 h1
    have h3 : ∃ r, co s M t p = segmentPoint M.2 t r := by
      refine on_segment M t _ ?_ ?_ <;> unfold P191.OnSegment at h2
      · unfold BlueP; split_ifs at h2 ⊢ <;> exact (h2 ▸ lt_irrefl _)
      · unfold RedP; split_ifs at h2 ⊢ <;> exact (h2 ▸ lt_irrefl _)
    obtain ⟨r, hr⟩ := h3
    exact ⟨t, (C.ring_comp h₀ t).2 h, r, congrArg (flagInclusion M.1.val t) hr⟩
  · rintro ⟨t, h, r, rfl⟩
    refine ⟨t, coi s M t (segmentPoint M.2 t r), ⟨(C.ring_comp h₀ t).1 h, (onSeg_co s M t _).1 ?_⟩, congrArg (flagInclusion M.1.val t) (co_coi s M t _)⟩
    rw [co_coi]; exact P191.onSegment_point M t r

end CutOn
end CriticalFK.P486
