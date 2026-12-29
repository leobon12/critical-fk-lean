import CriticalFK.P1886Inner
import CriticalFK.P1793Same
import CriticalFK.P1684Many

/-! P1886: common slots which are on no rim at or above their consumer (`Off`) were made by an operation of this same caller. In one realization all of
them have one value, or there is one such slot only (`off_const`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1886
open I01 S08 S03 P799 P873 P872 P1649 P1514
open P865 hiding reqs
open P866 (rim rimPos sgn Steady reqs pairValue)
open P1801 (Comm Ports adr mem_comm comm_eq Plain)
open P965 (arc innerBefore rimLen sideLen)
open P1793 (sd)
open P1804 (st sp st_eq sp_eq)

variable {c : FiniteChartCode} {s t : BoundaryPort} {x : PalmSample} {P : ℝ} {m : MosaicMarks} {n a : S12.Address}

/-- Two distances of one slot at two states. -/
theorem two_deps (H : Alive x n) {T l : ℕ} (hT : ∃ z, mosaicState x n T = some z) (hl : ∃ z, mosaicState x n l = some z) {σ σ' : F14.Side} {u b : ℤ} {v : ℕ}
    (h1 : Dep x n T σ u v) (h2 : Dep x n l σ' b v) (b1 : Bd x n T v) (b2 : Bd x n l v) (nt : ¬ IsT x n T v) :
    if σ = σ' then u - sideLen x n T σ = b - sideLen x n l σ else u + sideLen x n (max T l) σ - sideLen x n T σ = 0 := by
  have hz : ∃ z, mosaicState x n (max T l) = some z := by
    rcases le_total T l with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  have hb : Bd x n (max T l) v := by
    rcases le_total T l with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  have k1 := P1793.dep_move H (le_max_left T l) hz h1 hb
  have k2 := P1793.dep_move H (le_max_right T l) hz h2 hb
  have nt' : ¬ IsT x n (max T l) v := fun h => nt ((isT_iff H hT hz).2 h)
  split_ifs with h
  · subst h
    have := k1.uniq H k2; linarith
  · cases σ <;> cases σ'
    · exact (h rfl).elim
    · exact (P1793.dep_both H k1 k2 nt').1
    · exact (P1793.dep_both H k2 k1 nt').2
    · exact (h rfl).elim

/-- The consumer of a slot off the rims. -/
theorem off_consumer (hO : Off c s t) (hp : Ports s t) (hx : c.Realized x P m) (hb : ∀ a ε, (reqs c)[t.1]? ≠ some (.bridge a ε)) :
    ∃ l, ∀ y ∈ Comm c s t x P m, Alive x (adr c t) ∧ (∃ z, mosaicState x (adr c t) l = some z) ∧ Bd x (adr c t) l y.1.1 ∧ Dep x (adr c t) l (sd t.2.2) y.2.2 y.1.1 := by
  refine ⟨firstAt x P m (reqs c) t.1, fun y hy => ?_⟩
  obtain ⟨r, hr, hnc, ha, -, -, -, h2, -⟩ := comm_data hp hx hy
  have h0 : ∀ a, r ≠ .terminal a .start := by
    rintro a rfl
    exact hO x P m hx y hy _ List.prefix_rfl (ha ▸ P1793.start_rim hx hr hp.consumer_kind h2)
  obtain ⟨g1, g2, -, g4, g5⟩ := P1793.consumer_dep hx.1 hr hp.consumer_kind h2 h0
  rw [← ha]
  refine ⟨g1, g2, g4, ?_⟩
  rcases g5 with ⟨-, h⟩ | ⟨⟨a, ε, rfl⟩, -⟩
  · exact h
  · exact (hb a ε hr).elim

/-- **The maker of a slot off the rims.** -/
theorem off_maker (hO : Off c s t) (hp : Ports s t) (hx : c.Realized x P m) (hb : ∀ a ε, (reqs c)[t.1]? ≠ some (.bridge a ε)) :
    ∃ T σ, ∃ κ ε : ℤ, ε ≠ 0 ∧ (σ = sd t.2.2 → ε = if P1684.nat s.2.2 t.2.2 then -1 else 1) ∧ ∀ y ∈ Comm c s t x P m, (∃ z, mosaicState x (adr c t) T = some z) ∧
      Bd x (adr c t) T y.1.1 ∧ ¬ IsT x (adr c t) T y.1.1 ∧ Dep x (adr c t) T σ (κ + ε * y.1.2) y.1.1 := by
  have A := adm_of hx.1
  by_cases hex : ∃ y, y ∈ Comm c s t x P m
  swap
  · exact ⟨0, .left, 0, if P1684.nat s.2.2 t.2.2 then -1 else 1, by split_ifs <;> decide, fun _ => rfl, fun y hy => (hex ⟨y, hy⟩).elim⟩
  obtain ⟨y0, hy0⟩ := hex
  obtain ⟨l, hc⟩ := off_consumer hO hp hx hb
  have hoff : ∀ y ∈ Comm c s t x P m, ∀ a, a <+: adr c t → y.1.1 ∉ rim x a := fun y hy a h => hO x P m hx y hy a h
  obtain ⟨rs, hrs, hk⟩ := source_kinds hp hx hy0
  rcases hk with ⟨t', u', rfl⟩ | ⟨n', t', u', rfl⟩ | hring
  · exfalso
    obtain ⟨_, _, _, _, hocc, _, _, _, hsv⟩ := comm_data hp hx hy0
    obtain ⟨H, -, hB, -⟩ := hc y0 hy0
    obtain ⟨g1, g2⟩ := P1793.central_no H hB (hoff _ hy0)
    obtain ⟨d, hd⟩ := H.1
    obtain ⟨pair, hq⟩ := P865.cut_of hd
    obtain ⟨h1, h2, h3, h4, -⟩ := P1648.central_read hrs (A.valid _ _ hrs) hq
    rw [(P1804.root_caller hq).1] at g1
    rw [(P1804.root_caller hq).2] at g2
    rcases hp.source_kind with hy' | hy'
    · rw [hy', h3] at hsv
      exact g1 (List.mem_of_getElem? (P1804.arc_entry hsv fun r _ h => by
        rw [P656.boundary_length, (P874.central_split x hq).2.1]; exact h.trans_le h2).2)
    · rw [hy', h4] at hsv
      have hb := (P1646.Gap5_of.1 x pair hq).2 (by omega)
      have hw := hb ▸ P1648.inner_mono (centralPanel x) h2
      exact g2 (List.mem_of_getElem? (P1804.arc_entry hsv fun r _ h => by
        rw [P656.boundary_length, (P874.central_split x hq).2.2.1]; exact Nat.mod_lt _ (by omega)).2)
  · refine ⟨(readMosaicPiece x P (reqs c) m s.1 (.sweep n' t' u')).last, sd s.2.2, 0, 1, one_ne_zero, fun h => ?_, fun y hy => ?_⟩
    · rcases hp.source_kind with h1 | h1 <;> rcases hp.consumer_kind with h2 | h2 <;> simp [h1, h2, sd, P1684.nat] at h ⊢
    obtain ⟨_, _, _, _, hocc, _, _, _, hsv⟩ := comm_data hp hx hy
    obtain ⟨H, -, hB, -⟩ := hc y hy
    obtain ⟨H', z, w, s1, s2, s3, s4, h5, h6, -⟩ := P1804.sweep_slot hrs (A.valid _ _ hrs) hp.source_kind hsv
    have hadr : n' = adr c t := P1793.source_same A hocc (P1514.occurs_of hrs (by rintro ⟨_, _, h⟩; cases h)) H H' hB (hoff _ hy) s1 h5 ⟨_, s2, h6⟩ s4
    have hm : (y.1.1, y.1.2) ∈ sideLabels w.frame (sd s.2.2) := by
      rw [P1647.interface_eq x P hrs] at hsv
      have ho : (readMosaicPiece x P (reqs c) m s.1 (.sweep n' t' u')).outputs = w.freshSides z.disk.boundary := by
        simp only [MosaicPiece.outputs, request_eq, show (readMosaicPiece x P (reqs c) m s.1 (.sweep n' t' u')).before = some z from s1, s3]
      rw [ite_eq_left rfl, ho] at hsv
      exact (P1793.fresh_mem hp.source_kind hsv).1
    rw [← hadr]
    refine ⟨⟨w, s2⟩, ⟨w, s2, h6⟩, P1793.labels_target H' s2 hm, ?_⟩
    have := P1793.labels_dep s2 hm
    simpa using this
  · have hnc' := (ring_jump hring).2
    have hocc' : Occurs (reqs c) rs.address := P1514.occurs_of hrs hnc'
    rcases hp.source_kind with hy' | hy'
    · obtain ⟨_, _, _, _, -, _, _, _, hsv⟩ := comm_data hp hx hy0
      rw [hy'] at hsv
      obtain ⟨H', z, e, σ, runs, h1, h2, h3, h4, -⟩ := P1793.outer_dep hrs hring (A.valid _ _ hrs) hsv
      refine ⟨firstAt x P m (reqs c) s.1 + 1, σ, if σ = .left then (st x P m (reqs c) s.1 : ℤ) - 1 else (sp x P m (reqs c) s.1 : ℤ) - 1, if σ = .left then 1 else -1,
        by split_ifs <;> decide, fun h => ?_, fun y hy => ?_⟩
      · rcases hp.consumer_kind with h2 | h2 <;> simp [h2, sd] at h <;> subst h <;> simp [hy', h2, P1684.nat]
      obtain ⟨_, _, _, _, hocc, _, _, _, hsv⟩ := comm_data hp hx hy
      rw [hy'] at hsv
      obtain ⟨H, -, hB, -⟩ := hc y hy
      obtain ⟨-, z', e', σ', runs', h1', h2', h3', h4', h5, h6, h7, h8⟩ := P1793.outer_dep hrs hring (A.valid _ _ hrs) hsv
      cases h2.symm.trans h2'
      rw [h4] at h4'
      cases h4'
      have hadr := P1793.source_same A hocc hocc' H H' hB (hoff _ hy) h1' h5 h6 (Nat.le_succ _)
      rw [← hadr]
      refine ⟨⟨_, h3⟩, h6, h7, cast (congrArg (fun t => Dep x rs.address _ σ t _) ?_) h8⟩
      cases σ <;> simp only [reduceCtorEq, ite_true, ite_false] <;> ring
    · exfalso
      obtain ⟨_, _, _, _, hocc, _, _, _, hsv⟩ := comm_data hp hx hy0
      obtain ⟨H, -, hB, -⟩ := hc y0 hy0
      rw [hy'] at hsv
      obtain ⟨z, e, side, runs, h1, h2, h3, h4, h5, -⟩ := inner_slot hx hrs hring hsv
      exact P1793.inner_no A hocc hocc' H hB (hoff _ hy0) h1 h2 h5 h4

/-- **Off the rims all values are equal.** -/
theorem off_const (hO : Off c s t) (hp : Ports s t) (hx : c.Realized x P m) (hP : Plain c) (hb : ∀ a ε, (reqs c)[t.1]? ≠ some (.bridge a ε)) :
    ∀ y ∈ Comm c s t x P m, ∀ w ∈ Comm c s t x P m, pairValue (P1684.nat s.2.2 t.2.2) y = pairValue (P1684.nat s.2.2 t.2.2) w := by
  intro y hy w hw
  obtain ⟨l, hc⟩ := off_consumer hO hp hx hb
  obtain ⟨T, σ, κ, ε, h0, h1, hm⟩ := off_maker hO hp hx hb
  have key : ∀ y ∈ Comm c s t x P m, _ := fun y hy =>
    let ⟨a1, a2, a3, a4⟩ := hc y hy
    let ⟨b1, b2, b3, b4⟩ := hm y hy
    two_deps a1 b1 a2 b4 a4 b2 a3 b3
  have k1 := key y hy
  have k2 := key w hw
  by_cases h : σ = sd t.2.2
  · rw [ite_eq_left h] at k1 k2
    unfold pairValue
    rw [h1 h] at k1 k2
    linarith
  · rw [ite_eq_right h] at k1 k2
    obtain ⟨p1, p2, p3, -⟩ := hP s t hp x P m hx
    rw [comm_eq p1 p3 hy hw]
    have : ε * (y.1.2 : ℤ) = ε * w.1.2 := by linarith
    exact_mod_cast mul_left_cancel₀ h0 this

end CriticalFK.P1886
