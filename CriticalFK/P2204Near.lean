import CriticalFK.P2204Read
import CriticalFK.P2204Cut

/-! P2204, part 10, one finite map: `near_common`: two common slots which are close in the source have equal values, up to one exception; `Off`: common slots on no rim (`near_off`, `fill_off`). -/
set_option autoImplicit false
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2204
open I01 S08 S03 P799 P873 P872 P1649 P1514 P1886
open P865 hiding reqs
open P866 (rim rimPos sgn Steady reqs pairValue AtBirth freshAt sourceAt rightAt)
open P1801 (Comm Ports adr mem_comm comm_eq Plain SameType)
open P965 (rimLen sideLen innerBefore)
open P1793 (sd)

variable {c : FiniteChartCode} {s t : BoundaryPort} {x : PalmSample} {P : ℝ} {m : MosaicMarks} {n a a0 : S12.Address} {l : List S12.Address} {Z A : Prop}

/-- At the consumer: both sides are long at the start and at its first state f, a side is not a little shorter there, and a jump is not small. -/
structure Tall (x : PalmSample) (n : S12.Address) (f M : ℕ) : Prop where
  alive : Alive x n
  zero : ∀ σ, (M : ℤ) + 1 ≤ sideLen x n 0 σ
  now : ∀ σ, (M : ℤ) + 1 ≤ sideLen x n f σ
  low : ∀ σ, (sideLen x n 0 σ : ℤ) ≤ sideLen x n f σ ∨ (sideLen x n f σ : ℤ) + M + 1 ≤ sideLen x n 0 σ

/-- The jump of a bridge is not small. -/
def Jumps (c : FiniteChartCode) (t : BoundaryPort) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (M : ℕ) : Prop :=
  (∃ a ε, (reqs c)[t.1]? = some (.bridge a ε)) → ∀ σ, (sideLen x (adr c t) (firstAt x P m (reqs c) t.1) σ : ℤ) ≤ sideLen x (adr c t) (firstAt x P m (reqs c) t.1 + 1) σ + 1 ∨
    (sideLen x (adr c t) (firstAt x P m (reqs c) t.1 + 1) σ : ℤ) + M + 2 ≤ sideLen x (adr c t) (firstAt x P m (reqs c) t.1) σ

theorem same_slot (hP : Plain c) (hp : Ports s t) (hx : c.Realized x P m) {y w} (hy : y ∈ Comm c s t x P m) (hw : w ∈ Comm c s t x P m) (h : y.1.1 = w.1.1) : y = w := by
  obtain ⟨p1, p2, p3, -⟩ := hP s t hp x P m hx
  obtain ⟨h1, h2, h3⟩ := mem_comm.1 hy
  obtain ⟨k1, k2, k3⟩ := mem_comm.1 hw
  exact Prod.ext (P1801.once p2 h1 k1 h) (P1801.once p3 h2 k2 (by rw [h3, k3, h]))

theorem nat_iff (hp : Ports s t) (y w : (ℕ × ℕ) × (ℕ × ℕ)) :
    pairValue (P1684.nat s.2.2 t.2.2) y = pairValue (P1684.nat s.2.2 t.2.2) w ↔ sgn t.2.2 * ((y.2.2 : ℤ) - w.2.2) = sgn s.2.2 * ((y.1.2 : ℤ) - w.1.2) := by
  have q1 := sgn_nat hp y
  have q2 := sgn_nat hp w
  constructor
  · intro h; rw [h] at q1; linarith
  · intro h
    have : sgn t.2.2 * pairValue (P1684.nat s.2.2 t.2.2) y = sgn t.2.2 * pairValue (P1684.nat s.2.2 t.2.2) w := by linarith
    rcases sgn_cases t.2.2 with h' | h' <;> rw [h'] at this <;> linarith

/-- Two distances of a bridge which are close are equal. -/
theorem bridge_near (hp : Ports s t) (hx : c.Realized x P m) {M : ℕ} (hj : Jumps c t x P m M) {a ε} (hr : (reqs c)[t.1]? = some (.bridge a ε)) :
    ∃ δ : ℕ → ℤ, (∀ y ∈ Comm c s t x P m, y.2.2 = 0 ∧ Alive x (adr c t) ∧ Bd x (adr c t) (firstAt x P m (reqs c) t.1) y.1.1 ∧ (∃ z, mosaicState x (adr c t) (firstAt x P m (reqs c) t.1) = some z) ∧
      (t.2.2 = 1 → ¬ IsT x (adr c t) (firstAt x P m (reqs c) t.1) y.1.1) ∧ Dep x (adr c t) (firstAt x P m (reqs c) t.1) (sd t.2.2) (δ y.1.1) y.1.1) ∧
      ∀ y ∈ Comm c s t x P m, ∀ w ∈ Comm c s t x P m, |δ y.1.1 - δ w.1.1| ≤ M → δ y.1.1 = δ w.1.1 := by
  have ha : a = adr c t := by unfold adr; rw [hr]; rfl
  subst ha
  have key : ∀ y ∈ Comm c s t x P m, _ := fun y hy => P1793.consumer_dep hx.1 hr hp.consumer_kind (comm_data hp hx hy).choose_spec.2.2.2.2.2.2.1 (by simp)
  refine ⟨fun v => if ((chartInterface x P c.key.requests m (t.1, false, t.2.2)).head?).map Prod.fst = some v then 0 else
          (sideLen x (adr c t) (firstAt x P m (reqs c) t.1) (sd t.2.2) : ℤ) - sideLen x (adr c t) (firstAt x P m (reqs c) t.1 + 1) (sd t.2.2) - 1, fun y hy => ?_, fun y hy w hw h => ?_⟩
  · obtain ⟨g1, g2, g3, g4, ⟨h, -⟩ | ⟨-, g5, g6⟩⟩ := key y hy
    · exact (h _ _ rfl).elim
    · exact ⟨g5, g1, g4, g2, g3, g6⟩
  · have rg : ∀ y ∈ Comm c s t x P m, 0 ≤ (if ((chartInterface x P c.key.requests m (t.1, false, t.2.2)).head?).map Prod.fst = some y.1.1 then (0 : ℤ) else
          (sideLen x (adr c t) (firstAt x P m (reqs c) t.1) (sd t.2.2) : ℤ) - sideLen x (adr c t) (firstAt x P m (reqs c) t.1 + 1) (sd t.2.2) - 1) := fun y hy => by
      obtain ⟨g1, g2, g3, g4, ⟨h, -⟩ | ⟨-, g5, g6⟩⟩ := key y hy
      · exact (h _ _ rfl).elim
      · exact (dep_range g6).1
    have r1 := rg y hy
    have r2 := rg w hw
    have hj := hj ⟨_, _, hr⟩ (sd t.2.2)
    rw [abs_le] at h
    dsimp only at h ⊢
    split_ifs at h r1 r2 ⊢ <;> omega

/-- **Close common slots have equal values**, or the consumer reads the whole rim of a fresh disk, this rim is the first one, and one of the slots is the slot 0 of the source. -/
theorem near_common (F : First c s t a0 Z) (hW : Way a0 (adr c t :: l)) (hp : Ports s t) (hP : Plain c) (hx : c.Realized x P m) {M : ℕ} (hl : ∀ b ∈ l, ∀ σ, M ≤ sideLen x b 0 σ)
    (hT : Tall x (adr c t) (firstAt x P m (reqs c) t.1) M) (hj : Jumps c t x P m M) {y w} (hy : y ∈ Comm c s t x P m) (hw : w ∈ Comm c s t x P m) (hd : |(y.1.2 : ℤ) - w.1.2| ≤ M) :
    pairValue (P1684.nat s.2.2 t.2.2) y = pairValue (P1684.nat s.2.2 t.2.2) w ∨
      (∃ a, (reqs c)[t.1]? = some (.terminal a .start)) ∧ (y.1.2 = 0 ∨ w.1.2 = 0) ∧ ∀ z ∈ Comm c s t x P m, ∀ z' ∈ Comm c s t x P m, 0 < z.1.2 → 0 < z'.1.2 →
        pairValue (P1684.nat s.2.2 t.2.2) z = pairValue (P1684.nat s.2.2 t.2.2) z' := by
  have H := hT.alive
  obtain ⟨i, hi, hi0⟩ := way_near F hp hx hy hw hd hW _ _ rfl .refl hl
  have ry := (way_rims F hp hx hW hy List.prefix_rfl).2 List.mem_cons_self
  have rw' := (way_rims F hp hx hW hw List.prefix_rfl).2 List.mem_cons_self
  have hk : |sgn s.2.2 * ((y.1.2 : ℤ) - w.1.2)| ≤ M := by rcases sgn_cases s.2.2 with h | h <;> rw [h] <;> simpa [abs_sub_comm] using hd
  obtain ⟨r, hr, hnc, ha, -, -, -, ty, -⟩ := comm_data hp hx hy
  by_cases hb : ∃ a ε, r = .bridge a ε
  · left
    obtain ⟨a, ε, rfl⟩ := hb
    obtain ⟨δ, h1, h2⟩ := bridge_near hp hx hj hr
    obtain ⟨by0, -, by1, -, -, by3⟩ := h1 y hy
    obtain ⟨bw0, -, bw1, -, -, bw3⟩ := h1 w hw
    rcases near_dep H hT.zero hT.now hT.low ry rw' by3 bw3 by1 bw1 hk ⟨i, hi⟩ with h | h
    · rw [same_slot hP hp hx hy hw h]
    · rw [ds_sd hp.consumer_kind] at h
      have h3 := h2 y hy w hw (by rcases sgn_cases t.2.2 with h' | h' <;> rw [h'] at h <;> rw [← h] at hk <;> rw [abs_le] at hk ⊢ <;> constructor <;> linarith)
      rw [nat_iff hp, by0, bw0, ← h, h3]; simp
  have hb : ∀ a ε, r ≠ .bridge a ε := fun a ε h => hb ⟨a, ε, h⟩
  have R := reads hx hr (ha ▸ H) hnc hb hp.consumer_kind ⟨_, _, ty⟩
  obtain ⟨-, -, -, -, -, -, -, tw, -⟩ := comm_data hp hx hw
  rw [ha] at R
  rcases R with S | ⟨⟨a, rfl⟩, h0, W⟩
  · left
    obtain ⟨dy, ly, -⟩ := S.rd _ _ ty
    obtain ⟨dw, lw, -⟩ := S.rd _ _ tw
    rcases near_dep H hT.zero hT.now hT.low ry rw' dy dw ly lw hk ⟨i, hi⟩ with h | h
    · rw [same_slot hP hp hx hy hw h]
    · rw [ds_sd hp.consumer_kind] at h
      exact (nat_iff hp y w).2 h
  · have pos : ∀ z ∈ Comm c s t x P m, rimPos x (adr c t) z.1.1 = z.2.2 := fun z hz =>
      (P1805.rim_place ((W _ _).1 (comm_data hp hx hz).choose_spec.2.2.2.2.2.2.1)).2
    by_cases h : i = 0
    · left
      rw [nat_iff hp, ← pos y hy, ← pos w hw, hi, h, h0]; simp [sgn]
    have e := hi0.resolve_right h
    obtain ⟨K, hK⟩ := F.read x P m hx
    have all : ∀ z ∈ Comm c s t x P m, ∀ z' ∈ Comm c s t x P m, 0 < z.1.2 → 0 < z'.1.2 → pairValue (P1684.nat s.2.2 t.2.2) z = pairValue (P1684.nat s.2.2 t.2.2) z' := fun z hz z' hz' h1 h2 => by
      have e1 := (hK z hz).2.2
      have e2 := (hK z' hz').2.2
      rw [ite_eq_right (by omega), ← e, pos _ ‹_›] at e1 e2
      rw [nat_iff hp, h0, e1, e2, show sgn 0 = 1 from rfl]; ring
    by_cases h' : y.1.2 = 0 ∨ w.1.2 = 0
    · exact .inr ⟨⟨a, hr⟩, h', all⟩
    · exact .inl (all y hy w hw (by omega) (by omega))

/-! ### Slots on no rim -/

theorem off_bd (hO : Off c s t) (hp : Ports s t) (hx : c.Realized x P m) {y} (hy : y ∈ Comm c s t x P m) :
    Alive x (adr c t) ∧ (∀ a, (reqs c)[t.1]? ≠ some (.terminal a .start)) ∧ Bd x (adr c t) (firstAt x P m (reqs c) t.1) y.1.1 := by
  obtain ⟨r, hr, hnc, ha, -, -, -, h2, -⟩ := comm_data hp hx hy
  have h0 : ∀ a, r ≠ .terminal a .start := by
    rintro a rfl
    exact hO x P m hx y hy _ List.prefix_rfl (ha ▸ P1793.start_rim hx hr hp.consumer_kind h2)
  obtain ⟨g1, -, -, g4, -⟩ := P1793.consumer_dep hx.1 hr hp.consumer_kind h2 h0
  rw [← ha]
  exact ⟨g1, fun a h => h0 a (Option.some.inj (hr.symm.trans h)), g4⟩

theorem off_made (hO : Off c s t) (hp : Ports s t) (hx : c.Realized x P m) {y} (hy : y ∈ Comm c s t x P m) : ∃ T σ κ ε, Made c s x P m (adr c t) T σ κ ε := by
  have A := adm_of hx.1
  have e0 : s = (s.1, true, s.2.2) := by rw [← hp.source]
  have hm : (y.1.1, y.1.2) ∈ Src c s x P m := (mem_comm.1 hy).1
  obtain ⟨H, -, hB⟩ := off_bd hO hp hx hy
  have hoff := hO x P m hx y hy
  obtain ⟨_, _, _, _, hocc, _, _, _, hsv⟩ := comm_data hp hx hy
  have fin : ∀ {n' T σ κ ε}, Occurs (reqs c) n' → Made c s x P m n' T σ κ ε → ∃ T σ κ ε, Made c s x P m (adr c t) T σ κ ε := fun {n' T σ κ ε} h D => by
    obtain ⟨l, z, k1, k2, k3⟩ := D.new _ _ hm
    have : n' = adr c t := P1793.source_same A hocc h H D.alive hB hoff k1 k3 (D.bd _ _ hm) k2
    exact ⟨T, σ, κ, ε, this ▸ D⟩
  obtain ⟨rs, hrs, hk⟩ := source_kinds hp hx hy
  rcases hk with ⟨t', u', rfl⟩ | ⟨n', t', u', rfl⟩ | hring
  · exfalso
    obtain ⟨g1, g2⟩ := P1793.central_no H hB hoff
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
  · obtain ⟨T, D⟩ := sweep_made hp hx hrs ⟨_, _, hm⟩
    exact fin (P1514.occurs_of hrs (by rintro ⟨_, _, h⟩; cases h)) D
  · have hocc' : Occurs (reqs c) rs.address := P1514.occurs_of hrs (ring_jump hring).2
    rcases hp.source_kind with hy' | hy'
    · obtain ⟨T, σ, κ, ε, D⟩ := outer_made hp hx hrs hring hy' ⟨_, _, hm⟩
      exact fin hocc' D
    · exfalso
      rw [hy'] at hsv
      obtain ⟨z, e, side, runs, h1, h2, h3, h4, h5, -⟩ := inner_slot hx hrs hring hsv
      exact P1793.inner_no A hocc hocc' H hB hoff h1 h2 h5 h4

theorem eps {n T σ} {κ ε : ℤ} (D : Made c s x P m n T σ κ ε) : ε = 1 ∨ ε = -1 := by
  rw [D.sign]; rcases sgn_cases s.2.2 with h | h <;> rw [h] <;> split_ifs <;> simp


theorem near_off (hO : Off c s t) (hp : Ports s t) (hP : Plain c) (hx : c.Realized x P m) {M : ℕ} (hj : Jumps c t x P m M) {y w} (hy : y ∈ Comm c s t x P m) (hw : w ∈ Comm c s t x P m)
    (hd : |(y.1.2 : ℤ) - w.1.2| ≤ M) : pairValue (P1684.nat s.2.2 t.2.2) y = pairValue (P1684.nat s.2.2 t.2.2) w := by
  by_cases hb : ∃ a ε, (reqs c)[t.1]? = some (.bridge a ε)
  swap
  · exact off_const hO hp hx hP (fun a ε h => hb ⟨a, ε, h⟩) y hy w hw
  obtain ⟨a, ε', hr⟩ := hb
  obtain ⟨δ, h1, h2⟩ := bridge_near hp hx hj hr
  obtain ⟨T, σ, κ, ε, D⟩ := off_made hO hp hx hy
  have my : (y.1.1, y.1.2) ∈ Src c s x P m := (mem_comm.1 hy).1
  have mw : (w.1.1, w.1.2) ∈ Src c s x P m := (mem_comm.1 hw).1
  obtain ⟨by0, H, by1, st', -, by3⟩ := h1 y hy
  obtain ⟨bw0, -, bw1, -, -, bw3⟩ := h1 w hw
  have hT : ∃ z, mosaicState x (adr c t) T = some z := (D.bd _ _ my).imp fun _ h => h.1
  have k1 := two_deps H hT st' (D.dep _ _ my) by3 (D.bd _ _ my) by1 (D.not _ _ my)
  have k2 := two_deps H hT st' (D.dep _ _ mw) bw3 (D.bd _ _ mw) bw1 (D.not _ _ mw)
  have : (y.1.2 : ℤ) = w.1.2 := by
    rw [abs_le] at hd
    split_ifs at k1 k2 with h
    · have h3 := h2 y hy w hw (by rcases eps D with rfl | rfl <;> rw [abs_le] <;> constructor <;> linarith)
      rcases eps D with rfl | rfl <;> linarith
    · rcases eps D with rfl | rfl <;> linarith
  rw [nat_iff hp, by0, bw0, this]; simp

/-- Between two common slots on no rim all slots of the source are common. -/
theorem fill_off (hO : Off c s t) (hp : Ports s t) (hP : Plain c) (hx : c.Realized x P m) (hb : ∀ a ε, (reqs c)[t.1]? ≠ some (.bridge a ε)) {y w} (hy : y ∈ Comm c s t x P m)
    (hw : w ∈ Comm c s t x P m) {v e : ℕ} (hv : (v, e) ∈ Src c s x P m) (h1 : y.1.2 < e) (h2 : e < w.1.2) : ∃ b, (v, b) ∈ chartInterface x P c.key.requests m t := by
  have e0 : t = (t.1, false, t.2.2) := by rw [← hp.consumer]
  obtain ⟨H, h0, -⟩ := off_bd hO hp hx hy
  obtain ⟨T, σ, κ, ε, D⟩ := off_made hO hp hx hy
  obtain ⟨r, hr, hnc, ha, -, -, -, ty, -⟩ := comm_data hp hx hy
  obtain ⟨-, -, -, -, -, -, -, tw, -⟩ := comm_data hp hx hw
  have my : (y.1.1, y.1.2) ∈ Src c s x P m := (mem_comm.1 hy).1
  have mw : (w.1.1, w.1.2) ∈ Src c s x P m := (mem_comm.1 hw).1
  have R := reads hx hr (ha ▸ H) hnc (fun a ε h => hb a ε (h ▸ hr)) hp.consumer_kind ⟨_, _, ty⟩
  rw [ha] at R
  rcases R with S | ⟨⟨a, rfl⟩, -⟩
  swap
  · exact (h0 a hr).elim
  rw [e0]
  obtain ⟨dy, ly, -⟩ := S.rd _ _ ty
  obtain ⟨dw, lw, -⟩ := S.rd _ _ tw
  have hT : ∃ z, mosaicState x (adr c t) T = some z := (D.bd _ _ my).imp fun _ h => h.1
  have hl : ∃ z, mosaicState x (adr c t) (firstAt x P m (reqs c) t.1) = some z := ly.imp fun _ h => h.1
  have k1 := two_deps H hT hl (D.dep _ _ my) dy (D.bd _ _ my) ly (D.not _ _ my)
  have k2 := two_deps H hT hl (D.dep _ _ mw) dw (D.bd _ _ mw) lw (D.not _ _ mw)
  by_cases h : σ = sd t.2.2
  swap
  · rw [ite_eq_right h] at k1 k2
    rcases eps D with rfl | rfl <;> omega
  rw [ite_eq_left h] at k1 k2
  subst h
  have py := (dep_range (D.dep _ _ my)).1
  have pw := (dep_range (D.dep _ _ mw)).1
  rcases dep_on (D.dep _ _ hv) (D.not _ _ hv) with ⟨h3, -⟩ | ⟨h3, g, og, eg⟩
  · rcases eps D with rfl | rfl <;> omega
  rcases eps D with rfl | rfl
  · exact S.fill _ _ tw (by omega) v g (persist H (D.dep _ _ my) dy (D.not _ _ my) ly og (by omega)) (by omega)
  · exact S.fill _ _ ty (by omega) v g (persist H (D.dep _ _ mw) dw (D.not _ _ mw) lw og (by omega)) (by omega)

end CriticalFK.P2204
