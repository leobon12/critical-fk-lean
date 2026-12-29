import CriticalFK.P1687Slices
import CriticalFK.P1514Apart
import CriticalFK.P876Bridge

/-! P1687: the slots of the window are all on a side at a listed time of a caller of at most the same depth, or all outside of it; and the same for
the disks of the other designated bridges. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1687
open I01 S08 S03 P799 P961 P965 P1645 P872 P865 P1514 P1647
open P873 (IsCentral nameDarts)
open P1343 (Has Sits RingLabel)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n q : S12.Address} {h i M : ℕ} {s : F14.Side}
  {T : ℕ → List (ℕ × ℕ)} {r : MosaicRequest}

theorem band_sub {x : PalmSample} {l : ℕ} {s : F14.Side} {lo : ℕ} {z} (hz : mosaicState x n l = some z) (vz : z.Valid) {v : ℕ}
    (hv : v ∈ Lb (band x n l s lo)) : v ∈ z.disk.boundary := by
  obtain ⟨⟨v, d⟩, h1, rfl⟩ := List.mem_map.1 hv
  exact (mem_boundary vz).2 (.inr (.inr ⟨s, d, ((mem_band hz).1 h1).1⟩))

/-- What a designated bridge does. -/
theorem bridge_ev (E : Env p ω h m) {k : ℕ} {ε : ℚ} (hk : (mosaicRequests h)[k]? = some (.bridge q ε)) :
    ∀ᶠ j in atTop, ∃ c z e s' k', mosaicCaller (p.finite j ω) q = some c ∧ 0 < (mosaicTrace (p.finite j ω) q).length ∧
      jumpAt (p.finite j ω) (p.scale j) h m q k z e ∧ e.step = .bridge s' k' ∧ IsPeelEvent (p.finite j ω).2.1 z e ∧
      (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m k (.bridge q ε)).events = [e] ∧
      (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m k (.bridge q ε)).before = some z ∧
      stp p ω h m q (.beforeJump k) j = (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m k (.bridge q ε)).first ∧
      stp p ω h m q (.afterJump k) j = stp p ω h m q (.beforeJump k) j + 1 ∧
      mosaicState (p.finite j ω) q (stp p ω h m q (.afterJump k) j) = some e.after := by
  have hq : Named (mosaicRequests h) q := named_of_occurs (occurs_of hk (by rintro ⟨_, _, h⟩; cases h))
  filter_upwards [trace_pos E hq, E.set.legal.at hk] with j ⟨c, h1, h2⟩ hv
  obtain ⟨z, e, h3, h4, h5, h6⟩ := jump_before hk rfl hv
  obtain ⟨e', s', k', h7, h8, -, -⟩ := bridge_kind hv
  cases h6.symm.trans h7
  have hd := (jump_first rfl hk hv).1
  have hb : stp p ω h m q (.beforeJump k) j = (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m k (.bridge q ε)).first := by
    have hd : designatedStep (p.finite j ω) (p.scale j) (mosaicRequests h) m q k = _ := hd
    simp [stp, requestStep, hd]
  have ha : stp p ω h m q (.afterJump k) j = stp p ω h m q (.beforeJump k) j + 1 := after_eq (by
    have hd : designatedStep (p.finite j ω) (p.scale j) (mosaicRequests h) m q k = _ := hd
    simp [hd])
  obtain ⟨z', hz', hpe, -, -, hw⟩ := step_data h1 h4
  cases h3.symm.trans hz'
  exact ⟨c, z, e, s', k', h1, h2, ⟨by rw [show requestStep _ _ _ _ _ _ = _ from hb]; exact h3, by rw [show requestStep _ _ _ _ _ _ = _ from hb]; exact h4⟩, h8, hpe, h6, h5, hb, ha,
    by rw [ha, hb]; exact hw⟩

/-- The side of a designated bridge settles, and the detached slots are a band. -/
theorem bridge_band (E : Env p ω h m) {k : ℕ} {ε : ℚ} (hk : (mosaicRequests h)[k]? = some (.bridge q ε)) :
    ∃ s' : F14.Side, ∀ᶠ j in atTop, ∃ c z e k', mosaicCaller (p.finite j ω) q = some c ∧ jumpAt (p.finite j ω) (p.scale j) h m q k z e ∧
      e.step = .bridge s' k' ∧ sideLen (p.finite j ω) q (stp p ω h m q (.afterJump k) j) s' + 2 + k' = sideLen (p.finite j ω) q (stp p ω h m q (.beforeJump k) j) s' ∧
      ∀ v, v ∈ Lb (band (p.finite j ω) q (stp p ω h m q (.beforeJump k) j) s' (sideLen (p.finite j ω) q (stp p ω h m q (.afterJump k) j) s' + 2)) ↔
        v ∈ e.child.boundary := by
  have G := bridge_ev (m := m) (ω := ω) E hk
  obtain ⟨s', hs'⟩ := bridge_side E.set hk rfl rfl (G.mono fun j ⟨c, z, e, s', k', h1, _, h2, h3, _⟩ => ⟨c, z, e, s', k', h1, h2, h3⟩)
    (by filter_upwards [E.set.legal.at hk] with j hv
        rw [show designatedStep _ _ _ _ _ _ = _ from (jump_first rfl hk hv).1]; rfl)
  refine ⟨s', ?_⟩
  filter_upwards [G, hs'] with j ⟨c, z, e, s1, k', h1, h2, h3, h4, h5, _, _, _, h6, h7⟩ h8
  obtain ⟨k1, h9⟩ := h8 z e h3
  cases h4.symm.trans h9
  obtain ⟨-, h10, -⟩ := bridge_eats h1 h2 h3.1 h3.2 h4
  refine ⟨c, z, e, k', h1, h3, h4, by rw [sideLen_eq h7, sideLen_eq h3.1]; exact h10, fun v => ?_⟩
  rw [P876.child_mem h5 h4 v, show (z.frame.sideList s').length - k' = sideLen (p.finite j ω) q (stp p ω h m q (.afterJump k) j) s' + 2 by
    rw [sideLen_eq h7]; omega]
  constructor
  · intro hv
    obtain ⟨⟨v, d⟩, h11, rfl⟩ := List.mem_map.1 hv
    obtain ⟨h12, h13⟩ := (mem_band h3.1).1 h11
    exact ⟨d, h13, h12⟩
  · rintro ⟨d, h13, h12⟩
    exact List.mem_map.2 ⟨(v, d), (mem_band h3.1).2 ⟨h12, h13⟩, rfl⟩

namespace Jmp
variable (A : Jmp p ω h m n i r s)
include A

theorem uni_band (hq : Named (mosaicRequests h) q) {t' : MosaicTime} (ht : IsCut h q t') (hl : Live p ω h m q t') (s' : F14.Side) {lo : ℕ → ℕ}
    (h1 : KK p ω h m q fun j => (lo j : ℤ)) (h2 : q = n → Old p ω h m n (Early p ω h m n i) fun j => (lo j : ℤ))
    (h3 : q = n → ∀ᶠ j in atTop, stp p ω h m n t' j ≤ stp p ω h m n (.beforeJump i) j) (h4 : q.length ≤ n.length) :
    ∀ᶠ j in atTop, Uni (Win p ω h m n i s M j) (Lb (band (p.finite j ω) q (stp p ω h m q t' j) s' (lo j))) := by
  have E := A.spot.env
  have sub : ∀ᶠ j in atTop, ∀ v ∈ Lb (band (p.finite j ω) q (stp p ω h m q t' j) s' (lo j)), ∃ z, mosaicState (p.finite j ω) q (stp p ω h m q t' j) = some z ∧
      v ∈ z.disk.boundary := by
    filter_upwards [hl] with j ⟨c, z, k1, k2, k3⟩ v hv
    exact ⟨z, k3, band_sub k3 (valid_state k1 k2 k3) hv⟩
  rcases A.place hq with rfl | ⟨s'', hu⟩ | ⟨s'', hu⟩ | hd
  · exact A.uni_later (band_sideK (clsOld E.set q _) hl s' (h2 rfl) (old_len ht (h3 rfl) s')) ht (h3 rfl)
  · exact A.uni_above (band_anch E.set ht hl s' h1) hu sub
  · have := hu.length.1; rw [P873.child_length] at this; omega
  · refine A.uni_apart hd ?_
    filter_upwards [sub, trace_pos E hq] with j k1 ⟨c, k2, _⟩ v hv
    obtain ⟨z, k3, k4⟩ := k1 v hv
    exact mem_name k2 k3 k4

/-- **Sides at listed times.** -/
theorem uni_sides (hq : Named (mosaicRequests h) q) {t' : MosaicTime} (ht : IsCut h q t') (hl : Live p ω h m q t') (s' : F14.Side) :
    ∀ᶠ j in atTop, (q.length < n.length ∨ q.length = n.length ∧ stp p ω h m q t' j ≤ stp p ω h m n (.beforeJump i) j) →
      ∀ w, mosaicState (p.finite j ω) q (stp p ω h m q t' j) = some w → Uni (Win p ω h m n i s M j) (w.frame.sideList s') := by
  have E := A.spot.env
  have fin : ∀ᶠ j in atTop, Uni (Win p ω h m n i s M j) (Lb (band (p.finite j ω) q (stp p ω h m q t' j) s' 0)) →
      ∀ w, mosaicState (p.finite j ω) q (stp p ω h m q t' j) = some w → Uni (Win p ω h m n i s M j) (w.frame.sideList s') := by
    refine .of_forall fun j U w hw => U.congr fun v _ => propext ⟨fun hv => ?_, fun hv => ?_⟩
    · obtain ⟨⟨v, d⟩, h1, rfl⟩ := List.mem_map.1 hv
      exact List.mem_of_getElem? ((mem_band hw).1 h1).1
    · obtain ⟨d, hd⟩ := List.mem_iff_getElem?.1 hv
      exact List.mem_map.2 ⟨(v, d), (mem_band hw).2 ⟨hd, Nat.zero_le _⟩, rfl⟩
  by_cases h4 : q.length ≤ n.length
  · have go := fun h3 => A.uni_band (M := M) hq ht hl s' (lo := fun _ => 0) (.const q 0) (fun _ => .const 0) h3 h4
    by_cases h0 : q = n
    · subst h0
      rcases P1648.cuts_order (typ_of E.set) A.named ht A.cut with k | k
      · filter_upwards [fin, go fun _ => k] with j a b _
        exact a b
      · filter_upwards [k] with j a b
        have a : stp p ω h m q (.beforeJump i) j < stp p ω h m q t' j := a
        omega
    · filter_upwards [fin, go fun h => absurd h h0] with j a b _
      exact a b
  · exact .of_forall fun j hj => by omega

/-- **The other designated bridges.** -/
theorem uni_bridge {k : ℕ} {ε ε' : ℚ} (hk : (mosaicRequests h)[k]? = some (.bridge q ε)) (hi : (mosaicRequests h)[i]? = some (.bridge n ε')) (hne : k ≠ i) :
    ∀ᶠ j in atTop, (q.length < n.length ∨ q.length = n.length ∧ stp p ω h m q (.beforeJump k) j ≤ stp p ω h m n (.beforeJump i) j) →
      ∀ z e, jumpAt (p.finite j ω) (p.scale j) h m q k z e → Uni (Win p ω h m n i s M j) e.child.boundary := by
  have E := A.spot.env
  have hq : Named (mosaicRequests h) q := named_of_occurs (occurs_of hk (by rintro ⟨_, _, h⟩; cases h))
  have ck : IsCut h q (.beforeJump k) := .before hk rfl rfl
  have ca : IsCut h q (.afterJump k) := .after hk rfl rfl
  have G := bridge_ev (m := m) (ω := ω) E hk
  obtain ⟨s', B⟩ := bridge_band (m := m) (ω := ω) E hk
  by_cases h4 : q.length ≤ n.length
  swap
  · exact .of_forall fun j hj => by omega
  by_cases h0 : q = n
  · subst h0
    rcases P1648.cuts_order (typ_of E.set) A.named A.cut ck with c | c
    · -- not later, and not at the same step
      filter_upwards [c, G, bridge_ev (m := m) (ω := ω) E hi, sit_ev (typ_of E.set), E.adm] with j c ⟨_, _, _, _, _, _, _, _, _, _, _, _, g1, _⟩
        ⟨_, _, _, _, _, _, _, _, _, _, _, _, g2, _⟩ S hA h5
      have c : stp p ω h m q (.beforeJump i) j ≤ stp p ω h m q (.beforeJump k) j := c
      exact absurd ((P865.adm_of hA).apart k _ i _ hk hi hne).1 (bridges_apart S hk hi (by rw [← g1, ← g2]; omega))
    · filter_upwards [c, G, A.win_mem M] with j c ⟨c1, z, e, _, _, g1, _, g2, _⟩ ⟨c', z', _, _, g4, _, g5⟩ _ z1 e1 g6
      cases g2.1.symm.trans g6.1; cases g2.2.symm.trans g6.2
      refine .inl fun v hv hc => ?_
      obtain ⟨d, hd, hdv⟩ := slot_of hc
      obtain ⟨d', hd', hdv'⟩ := slot_of (g5 v hv).1
      exact Has.clash (S := At (p.finite j ω) q _) ⟨d, child_at g1 g2.1 g2.2 hd, hdv⟩ (T := St (p.finite j ω) q _) ⟨d', ⟨z', g4, hd'⟩, hdv'⟩ (at_st g1 c)
  · have U := A.uni_band (M := M) hq ck (G.mono fun j ⟨c, z, _, _, _, g1, g2, g3, _⟩ => ⟨c, z, g1, g2, g3.1⟩) s'
      (lo := fun j => sideLen (p.finite j ω) q (stp p ω h m q (.afterJump k) j) s' + 2)
      (((cls E.set q).addc (seen_len ca s') 2).congr (.of_forall fun j => by push_cast; rfl)) (fun h => absurd h h0) (fun h => absurd h h0) h4
    filter_upwards [U, B] with j U ⟨c, z, e, k', _, g1, _, _, g2⟩ _ z1 e1 g3
    cases g1.1.symm.trans g3.1; cases g1.2.symm.trans g3.2
    exact U.congr fun v _ => propext (g2 v)

end Jmp
end CriticalFK.P1687
