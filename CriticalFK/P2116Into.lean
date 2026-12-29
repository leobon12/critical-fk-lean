import CriticalFK.P2116Ports

/-! P2116: designated jumps as consumers of a sweep, both sequences at once. A ring shows its active slot if its slice holds the root; a bridge shows its active slot and, on its own side, the slot with which this is glued. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical
namespace CriticalFK.P2116
open I01 S08 P965 P873 P1514 P1649 P1995
open P2115 (Settles World Ctx Fixed kid Duo ite_const)
open P2069 (Stage Tick Loc Spot)
open P865 (isRing)

variable {D : Duo} (G : ∀ b, P1338.Good (D.A b).p (D.A b).ω (D.A b).h (D.A b).m) (K : ∀ b, ∃ l, ∀ᶠ j in atTop, chartMarkKeys ((D.A b).p.finite j (D.A b).ω) (D.A b).h = l)

variable {i k i' k' : ℕ} {r r' : MosaicRequest}

/-- Only the active slot. -/
theorem mem_active {x : PalmSample} {n : S12.Address} {l : ℕ} {z} (hz : mosaicState x n l = some z) (s : F14.Side) (v b : ℕ) :
    (b = 0 ∧ v = z.frame.active) ↔ Dep x n l s b v ∧ (b : ℤ) ≤ sideLen x n l s - (sideLen x n l s : ℤ) := by
  constructor
  · rintro ⟨rfl, rfl⟩; exact ⟨.inl ⟨rfl, z, hz, rfl⟩, by simp⟩
  · rintro ⟨h1, h2⟩
    obtain rfl : b = 0 := by omega
    have h0 : Dep x n l s ((0 : ℕ) : ℤ) z.frame.active := .inl ⟨rfl, z, hz, rfl⟩
    exact ⟨rfl, h1.val h0⟩

theorem fresh_get {x : PalmSample} (y : PeelState (ST1.representative x.2.1.1.1)) (L : List ℕ) (hk : k' < 2) :
    ((y.freshSides L)[k']?).getD [] = (sideLabels y.frame (sideOf k')).filter fun a => a.1 ∉ L := by interval_cases k' <;> rfl

include G K in
/-- **Designated jumps as consumers.** -/
theorem to_jump (P : Src D i k r) (hr' : (mosaicRequests (D.A false).h)[i']? = some r') (hj : r'.isJump = true) (hk : k' < 2) : Fixed D.world.F fun z => carry2 (port D i true k z) (port D i' false k' z) := by
  have C := D.ctx
  have H := Duo.jmp_of hr' hj
  have hn : D.world.Rd (D.name i' r'.address.length) := H.reader (Duo.cal_of hr')
  have c1 : D.world.Cut (D.name i' r'.address.length) (D.tick (.first i')) := H.cuts.1
  have c2 : D.world.Cut (D.name i' r'.address.length) (D.tick (.last i')) := H.cuts.2
  have J := Duo.jump_ev (Duo.cal_of hr') H
  have B := Duo.read_jump hr' hj
  have hD := straight G K i k i' k' sg_nat
  -- only the active slot
  have one : (∀ᶠ z in D.world.F, ∀ y, mosaicState (D.Z z).x (D.name i' r'.address.length z) (D.tick (.first i') z) = some y → ∀ v b, (v, b) ∈ port D i' false k' z ↔ b = 0 ∧ v = y.frame.active) →
      Fixed D.world.F fun z => carry2 (port D i true k z) (port D i' false k' z) := fun h => by
    refine use_side C (free G) P hn c1 (sideOf k') (C.hp_side hn c1 (sideOf k')) (.of_forall fun z => ⟨by omega, le_rfl⟩) ?_ hD
    filter_upwards [h, C.state hn c1] with z h ⟨_, y, hy⟩ v b
    rw [h y hy v b]; exact mem_active hy (sideOf k') v b
  rcases Duo.jump_kind (Duo.cal_of hr') H hr' with ⟨hR, σ, Q⟩ | ⟨hR, σ, Q⟩
  · obtain ⟨g, hg⟩ := Duo.holds hr' hR
    have e : ∀ᶠ z in D.world.F, ∀ y e, D.Ev (D.name i' r'.address.length) i' z y e → port D i' false k' z =
        if g then (((y.freshSides (e.after.disk.boundary ++ e.child.boundary))[k']?).getD []) else [] := by
      change ∀ᶠ z in D.F, _
      filter_upwards [B, hg] with ⟨b, j⟩ ⟨u, y, e, h1, h2, h3, h4, h5, h6⟩ h8 y' e' h4'
      obtain rfl : y = y' := Option.some.inj (h4.1.symm.trans h4'.1)
      obtain rfl : e = e' := Option.some.inj (h4.2.symm.trans h4'.2)
      have : (Duo.pc (D.Z (b,j)) i' u).inputs = if (Duo.pc (D.Z (b,j)) i' u).holdsRoot then y.freshSides (e.after.disk.boundary ++ e.child.boundary) else [] := by
        have hR' := h2.trans hR
        cases u <;> first | (simp only [isRing, Bool.false_eq_true] at hR'; done) | (unfold MosaicPiece.inputs; rw [P865.request_eq, h5, h6]; rfl)
      refine (P1647.interface_eq _ _ h1 false k').trans ?_
      change (((Duo.pc (D.Z (b,j)) i' u).inputs)[k']?).getD [] = _
      rw [this]
      by_cases h9 : g
      · rw [ite_eq_left ((h8 u h1).2 h9), ite_eq_left h9]
      · rw [ite_eq_right (fun h => h9 ((h8 u h1).1 h)), ite_eq_right h9]; rfl
    by_cases h9 : g
    swap
    · refine use_none ?_
      filter_upwards [e, J] with z h ⟨_, _, _, _, y, e, _, _, h4, _⟩
      exact .inr (by rw [h y e h4, ite_eq_right h9])
    refine one ?_
    filter_upwards [e, J, Q] with z h ⟨_, _, _, c, y, e, h1, h2, h4, _, h5, h6, _⟩ h7 z' hz' v b
    obtain rfl : y = z' := Option.some.inj (h5.symm.trans hz')
    obtain ⟨runs, hst, h3⟩ := h7 y e h4
    obtain ⟨k1, -, -, k2⟩ := P1647.face_eats h1 h2 h5 h6 hst (by omega)
    rw [h y e h4, ite_eq_left h9, fresh_get y _ hk, List.mem_filter, P1647.mem_sideLabels, decide_eq_true_iff]
    constructor
    · rintro ⟨h12 | ⟨q, -, h12⟩, h13⟩
      · exact h12
      · exact (h13 (List.mem_append_left _ (k2 _ _ _ h12))).elim
    · rintro ⟨rfl, rfl⟩; exact ⟨.inl ⟨rfl, rfl⟩, k1⟩
  · have e : ∀ᶠ z in D.world.F, ∀ y e, D.Ev (D.name i' r'.address.length) i' z y e → port D i' false k' z = (((y.freshSides (e.after.disk.boundary ++ e.child.boundary))[k']?).getD []).map fun a => (a.1, 0) := by
      change ∀ᶠ z in D.F, _
      filter_upwards [B] with ⟨b, j⟩ ⟨u, y, e, h1, h2, h3, h4, h5, h6⟩ y' e' h4'
      obtain rfl : y = y' := Option.some.inj (h4.1.symm.trans h4'.1)
      obtain rfl : e = e' := Option.some.inj (h4.2.symm.trans h4'.2)
      have : (Duo.pc (D.Z (b,j)) i' u).inputs = (y.freshSides (e.after.disk.boundary ++ e.child.boundary)).map fun l => l.map fun a => (a.1, 0) := by
        have hR' := h2.trans hR
        cases u with
        | bridge a ε => unfold MosaicPiece.inputs; rw [P865.request_eq, h5, h6]; rfl
        | face => cases hR'
        | chunk => cases hR'
        | _ => cases h3
      refine (P1647.interface_eq _ _ h1 false k').trans ?_
      change (((Duo.pc (D.Z (b,j)) i' u).inputs)[k']?).getD [] = _
      rw [this, List.getElem?_map]
      cases (y.freshSides (e.after.disk.boundary ++ e.child.boundary))[k']? <;> rfl
    -- the labels of a bridge
    have f : ∀ᶠ z in D.world.F, ∀ y, mosaicState (D.Z z).x (D.name i' r'.address.length z) (D.tick (.first i') z) = some y → sideLen (D.Z z).x (D.name i' r'.address.length z) (D.tick (.last i') z) σ + 1 < (y.frame.sideList σ).length ∧
        y.frame.active ∉ (y.frame.sideList σ) ∧
        ∀ v b, (v, b) ∈ port D i' false k' z ↔ b = 0 ∧ (v = y.frame.active ∨ (sideOf k' = σ ∧ (y.frame.sideList σ)[sideLen (D.Z z).x (D.name i' r'.address.length z) (D.tick (.last i') z) σ + 1]? = some v)) := by
      filter_upwards [e, J, Q] with z h ⟨_, _, _, c, y, e, h1, h2, h4, _, h5, h6, h6'⟩ h7 z' hz'
      obtain rfl : y = z' := Option.some.inj (h5.symm.trans hz')
      obtain ⟨q, hst⟩ := h7 y e h4
      obtain ⟨k1, k3, -, k2⟩ := P1647.bridge_eats h1 h2 h5 h6 hst
      rw [sideLen_eq h6' σ]
      refine ⟨by omega, fun hm => ?_, fun v b => ?_⟩
      · have fv := (P1647.valid_state h1 h2 h5).2.1
        have h0 : IsA (D.Z z).x (D.name i' r'.address.length z) (D.tick (.first i') z) y.frame.active := ⟨y, h5, rfl⟩
        obtain ⟨g, hg⟩ := List.getElem?_of_mem hm
        have h3 : On (D.Z z).x (D.name i' r'.address.length z) (D.tick (.first i') z) σ g y.frame.active := ⟨y, h5, hg⟩
        exact h3.not_a ⟨⟨c, h1⟩, h2⟩ h0
      rw [h y e h4, fresh_get y _ hk, List.mem_map]
      constructor
      · rintro ⟨⟨v', d⟩, h11, h12⟩
        cases h12
        refine ⟨rfl, ?_⟩
        rw [List.mem_filter, P1647.mem_sideLabels, decide_eq_true_iff] at h11
        rcases h11 with ⟨⟨-, h11⟩ | ⟨q', -, h11⟩, h13⟩
        · exact .inl h11
        · obtain ⟨g1, rfl⟩ := (k2 _ _ _ h11).1 h13
          exact .inr ⟨g1, g1 ▸ h11⟩
      · rintro ⟨rfl, rfl | ⟨g1, h11⟩⟩
        · refine ⟨(y.frame.active, 0), ?_, rfl⟩
          rw [List.mem_filter, P1647.mem_sideLabels, decide_eq_true_iff]
          exact ⟨.inl ⟨rfl, rfl⟩, k1⟩
        · have h12 := (List.getElem?_eq_some_iff.1 h11).1
          refine ⟨(v, (y.frame.sideList σ).length - ((e.after.frame.sideList σ).length + 1)), ?_, rfl⟩
          rw [List.mem_filter, P1647.mem_sideLabels, decide_eq_true_iff, g1]
          exact ⟨.inr ⟨_, by omega, h11⟩, (k2 _ _ _ h11).2 ⟨rfl, rfl⟩⟩
    by_cases h0 : sideOf k' = σ
    swap
    · refine one ?_
      filter_upwards [f] with z h y hy v b
      rw [(h y hy).2.2 v b]; simp [h0]
    -- the two slots
    have ex : ∀ᶠ z in D.world.F, ∃ q : ℕ × ℕ, ∃ y, mosaicState (D.Z z).x (D.name i' r'.address.length z) (D.tick (.first i') z) = some y ∧ q.1 = y.frame.active ∧
        (y.frame.sideList σ)[sideLen (D.Z z).x (D.name i' r'.address.length z) (D.tick (.last i') z) σ + 1]? = some q.2 := by
      filter_upwards [f, C.state hn c1] with z h ⟨_, y, hy⟩
      exact ⟨(_, _), y, hy, rfl, List.getElem?_eq_getElem (h y hy).1⟩
    have ex' : ∀ᶠ z in D.F, _ := ex
    obtain ⟨q, hq⟩ := ex'.choice
    have hL : D.world.HP (D.name i' r'.address.length) σ (D.tick (.first i')) fun z => (sideLen (D.Z z).x (D.name i' r'.address.length z) (D.tick (.last i') z) σ : ℤ) := by
      refine Duo.hp_congr (Duo.hp_low hn c1 c2 (J.mono fun z h => by rw [h.1]; omega) σ).1 ?_
      filter_upwards [J, Q] with z ⟨a1, _, _, c, y, e, h1, h2, h4, _, h5, h6, h7⟩ h8
      obtain ⟨q, hst⟩ := h8 y e h4
      obtain ⟨-, k3, -⟩ := P1647.bridge_eats h1 h2 h5 h6 hst
      have e1 := sideLen_eq h5 σ; have e2 := sideLen_eq h7 σ
      rw [a1] at e2 ⊢
      rw [P2115.low_step (by omega)]
    refine use_two (v := fun z => (q z).1) (v' := fun z => (q z).2) (g := True) (g' := True) ?_ ?_ ?_ ?_ ?_
    · filter_upwards [P.num, C.alive _ P.rd] with z h H v v' d d' h1 h2
      have a1 := ((h v d).1 ⟨d, rfl, h1⟩).1.1
      have a2 := ((h v' d').1 ⟨d', rfl, h2⟩).1.1
      constructor
      · rintro rfl; exact_mod_cast a1.uniq H a2
      · rintro rfl; exact a1.val a2
    · refine place_num C (free G) P hn c1 σ (C.hp_side hn c1 σ) (.of_forall fun z => ⟨by omega, le_rfl⟩) ?_
      filter_upwards [hq] with z ⟨y, h1, h2, _⟩
      exact .inl ⟨sub_self _, y, h1, h2.symm⟩
    · refine place_num C (free G) P hn c1 σ (C.hp_add hL 1) ?_ ?_
      · filter_upwards [f, C.state hn c1] with z h ⟨_, y, hy⟩
        have h1 := (h y hy).1
        have h2 := sideLen_eq hy σ
        rw [← h2] at h1
        exact ⟨by omega, by simp only [len]; exact_mod_cast h1.le⟩
      · filter_upwards [hq] with z ⟨y, h1, _, h2⟩
        exact .inr (.inr ⟨_, by push_cast; simp only [len]; ring, y, h1, h2⟩)
    · filter_upwards [hq, f] with z ⟨y, h1, h2, h3⟩ h4 h5
      exact (h4 y h1).2.1 (by rw [← h2, h5]; exact List.mem_of_getElem? h3)
    · filter_upwards [hq, f] with z ⟨y, h1, h2, h3⟩ h4 w b
      rw [(h4 y h1).2.2 w b, h3, h2]
      simp [h0, eq_comm]

end CriticalFK.P2116
