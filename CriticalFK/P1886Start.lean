import CriticalFK.P1886Eat

/-! P1886: `Eat` for a terminal at `.start`, and for every consumer but a bridge (`eat`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1886
open I01 S08 S03 P799 P873 P872 P1649 P1514
open P865 hiding reqs
open P866 (rim rimPos sgn Steady reqs pairValue AtBirth freshAt sourceAt rightAt moves)
open P1801 (Comm Ports adr mem_comm comm_eq Plain)
open P965 (rimLen sideLen)
open P1793 (sd)

variable {c : FiniteChartCode} {s t : BoundaryPort} {x : PalmSample} {P : ℝ} {m : MosaicMarks} {n a a0 : S12.Address} {l : List S12.Address} {Z A : Prop}

theorem first_start (hr : (reqs c)[t.1]? = some (.terminal n .start)) : firstAt x P m (reqs c) t.1 = 0 := by rw [firstAt_eq hr]; rfl

theorem eat_start (hP : Plain c) (hp : Ports s t) (hx : c.Realized x P m) (hr : (reqs c)[t.1]? = some (.terminal n .start)) (hA : A) : Eat c s t A x P m := by
  have ha : adr c t = n := by unfold adr; rw [hr]; rfl
  subst ha
  have AA : Adm x P (reqs c) m := adm_of hx.1
  obtain ⟨d, hd⟩ := P865.caller_of (AA.valid t.1 _ hr) (by rintro ⟨_, _, h⟩; cases h)
  have hd : mosaicCaller x (adr c t) = some d := hd
  have cr : ∀ y, ¬ Cross c t A x y := fun y h => h.1 hA
  have H := fun y (hy : y ∈ Comm c s t x P m) => (comm_data hp hx hy).choose_spec.2.2.2.2.2.2.1
  obtain ⟨-, -, nd, -⟩ := hP s t hp x P m hx
  have ndt : ∀ v b b', (v, b) ∈ chartInterface x P c.key.requests m (t.1, false, t.2.2) → (v, b') ∈ chartInterface x P c.key.requests m (t.1, false, t.2.2) → b = b' := by
    intro v b b' h1 h2
    have e : (t.1, false, t.2.2) = t := by rw [← hp.consumer]
    rw [e] at h1 h2
    exact congrArg Prod.snd (P1801.once nd h1 h2 rfl)
  have fin : (∃ J : ℤ, ∀ y ∈ Comm c s t x P m, sgn t.2.2 * y.2.2 = rimPos x (adr c t) y.1.1 + J + base c t A x y (adr c t) * rimLen x (adr c t)) →
      (∃ θ : ℤ, ∀ y ∈ Comm c s t x P m, base c t A x y (adr c t) = if rimPos x (adr c t) y.1.1 < θ then 1 else 0) →
      (∀ y ∈ Comm c s t x P m, y.2.2 ≠ 0 → ¬ (AtBirth c t.1 (adr c t) ∧ freshAt x (adr c t) = some true) → (y.1.1 ∈ rightAt x (adr c t) ↔ t.2.2 = 1)) → Eat c s t A x P m := by
    rintro ⟨J, h1⟩ h2 h3
    exact ⟨⟨J, fun y hy => by rw [ite_eq_right (cr y), add_zero]; exact h1 y hy⟩, fun y _ h => (cr y h).elim, fun y _ h => (cr y h).elim, fun y _ _ _ h => (cr y h).elim, h2,
      fun h => (h hA).elim, fun _ => h3⟩
  have hz := P874.requestState_zero hd
  have e := stop_ports (x := x) (P := P) (m := m) hr t.2.2 hz
  by_cases hf : d.fresh = true
  · have hfr : freshAt x (adr c t) = some true := by simp [P866.freshAt, hd, hf]
    rw [ite_eq_left ⟨rfl, by rw [hd]; simpa using hf⟩] at e
    have hb : ∀ y, base c t A x y (adr c t) = if t.2.2 = 1 ∧ y.2.2 = 0 then 1 else 0 := fun y => by
      unfold base; simp only [show AtBirth c t.1 (adr c t) from hr, hfr, and_self, not_true_eq_false, and_false, ite_false, zero_add, hA, true_and]
    rcases hp.consumer_kind with hk | hk
    · have h1 : ∀ y ∈ Comm c s t x P m, (y.2.2 : ℤ) = rimPos x (adr c t) y.1.1 := fun y hy => by
        have := H y hy
        erw [e] at this
        rw [hk] at this
        have h2 : d.disk.boundary[y.2.2]? = some y.1.1 := List.mk_mem_zipIdx_iff_getElem?.1 (show (y.1.1, y.2.2) ∈ d.disk.boundary.zipIdx from this)
        exact (P1805.rim_place ⟨d, hd, h2⟩).2.symm
      refine fin ⟨0, fun y hy => ?_⟩ ⟨0, fun y hy => ?_⟩ fun y hy _ h => (h ⟨hr, hfr⟩).elim
      · rw [hb, h1 y hy]; simp [hk, sgn]
      · have := pos_nonneg (x := x) (a := adr c t) y.1.1
        rw [hb]; simp only [hk, zero_ne_one, false_and, ite_false]; rw [ite_eq_right (by omega)]
    · have no : ∀ y ∈ Comm c s t x P m, False := fun y hy => by
        have := H y hy
        erw [e] at this
        rw [hk] at this
        simp at this
      exact fin ⟨0, fun y hy => (no y hy).elim⟩ ⟨0, fun y hy => (no y hy).elim⟩ fun y hy => (no y hy).elim
  have hf : d.fresh = false := by simpa using hf
  have hfr : freshAt x (adr c t) = some false := by simp [P866.freshAt, hd, hf]
  have hS0 := P1803.source_zero hd hf
  have hS : sourceAt x (adr c t) = 0 := by simp [sourceAt, hd, hS0]
  have hb : ∀ y, base c t A x y (adr c t) = if t.2.2 = 1 ∧ y.2.2 = 0 then 1 else 0 := fun y => by
    have := pos_nonneg (x := x) (a := adr c t) y.1.1
    unfold base; rw [hS, ite_eq_right (fun h => by omega), zero_add]; simp only [hA, true_and]
  have R := fun y (hy : y ∈ Comm c s t x P m) => P1793.start_read hx hr hfr hp.consumer_kind (H y hy)
  have hl : ((rim x (adr c t)).length : ℤ) = rimLen x (adr c t) := P1805.rim_length
  -- the frame
  have hB : 0 < d.disk.boundary.length := by
    obtain ⟨w, hw, hp⟩ := AA.alive t.1 _ .start hr
    cases hz.symm.trans hw
    rw [P656.boundary_length]; exact hp
  have hnf : ¬ (requestStep x P (mosaicRequests c.key.requests) m (adr c t) .start = 0 ∧
      ((mosaicCaller x (adr c t)).map fun c : FanCaller (ST1.representative x.2.1.1.1) => c.fresh).getD false = true) := fun h => by
    have := h.2
    rw [hd] at this
    simp [hf] at this
  rw [ite_eq_right hnf] at e
  have hfr0 : (P874.start x d).frame = frameAt d.disk.boundary 0 (d.disk.boundary.idxOf ((d.target x.2.1).getD d.active)) := by
    change frameAt d.disk.boundary d.sourceIndex _ = _
    rw [hS0]
  have hrt : rightAt x (adr c t) = (frameAt d.disk.boundary 0 (d.disk.boundary.idxOf ((d.target x.2.1).getD d.active))).right := by
    unfold rightAt; rw [hz, ← hfr0]; rfl
  rw [hfr0] at e
  set T := d.disk.boundary.idxOf ((d.target x.2.1).getD d.active)
  rcases hp.consumer_kind with hk | hk
  · have h1 : ∀ y ∈ Comm c s t x P m, (y.2.2 : ℤ) = rimPos x (adr c t) y.1.1 := fun y hy => by
      obtain ⟨-, h1, -, h3, -⟩ := R y hy
      rcases h1 hk with h | ⟨-, h⟩
      · exact h
      · rw [h, ndt _ _ _ (H y hy) (h3 h)]; rfl
    refine fin ⟨0, fun y hy => ?_⟩ ⟨0, fun y hy => ?_⟩ fun y hy hne _ => ?_
    · rw [hb, h1 y hy]; simp [hk, sgn]
    · have := pos_nonneg (x := x) (a := adr c t) y.1.1
      rw [hb]; simp only [hk, zero_ne_one, false_and, ite_false]; rw [ite_eq_right (by omega)]
    · simp only [hk, zero_ne_one, iff_false, hrt]
      intro h5
      have h6 := H y hy
      erw [e] at h6
      rw [hk] at h6
      obtain ⟨g, hg⟩ := List.mem_iff_getElem?.1 h5
      have g1 := (List.getElem?_eq_some_iff.1 hg).1
      have h7 := (P1793.frame_read (v := y.1.1) (b := (frameAt d.disk.boundary 0 T).right.length - g) (T := T) hB).2.2
        (mem_sideLabels.2 (.inr ⟨g, by simp only [SlotFrame.sideList]; omega, hg⟩))
      have h8 : (y.1.1, y.2.2) ∈ ((frameAt d.disk.boundary 0 T).active :: (frameAt d.disk.boundary 0 T).left.reverse ++ [(frameAt d.disk.boundary 0 T).target]).zipIdx := by simpa using h6
      have h9 := (List.getElem?_eq_some_iff.1 (List.mk_mem_zipIdx_iff_getElem?.1 h8)).1
      have h10 : d.disk.boundary[y.2.2]? = some y.1.1 := by
        have h11 := (h1 y hy)
        obtain ⟨p, d', hd', hp'⟩ := P1805.place_rim (P1793.start_rim hx hr hp.consumer_kind (H y hy))
        cases hd.symm.trans hd'
        rw [(P1805.rim_place ⟨d, hd, hp'⟩).2] at h11
        rwa [show y.2.2 = p by omega]
      have inj : ∀ {p q : ℕ}, d.disk.boundary[p]? = some y.1.1 → d.disk.boundary[q]? = some y.1.1 → p = q := fun {p q} a b => by
        obtain ⟨a1, a2⟩ := List.getElem?_eq_some_iff.1 a
        obtain ⟨b1, b2⟩ := List.getElem?_eq_some_iff.1 b
        exact (P1804.rim_nodup hd).getElem_inj_iff.1 (a2.trans b2.symm)
      rcases h7 with ⟨h7, -⟩ | ⟨-, h7, h7'⟩
      · omega
      · have h12 := inj h10 h7'
        have : (0 + d.disk.boundary.length - T % d.disk.boundary.length) % d.disk.boundary.length < d.disk.boundary.length := Nat.mod_lt _ hB
        simp only [frameAt, List.length_append, List.length_cons, List.length_reverse, List.length_nil, List.length_drop, List.length_take, List.length_rotate] at h9 h12 g1
        omega
  · have h1 : ∀ y ∈ Comm c s t x P m, y.2.2 = 0 ∧ rimPos x (adr c t) y.1.1 = 0 ∨ rimPos x (adr c t) y.1.1 = rimLen x (adr c t) - y.2.2 ∧ 0 < rimPos x (adr c t) y.1.1 ∧ y.2.2 ≠ 0 := fun y hy => by
      obtain ⟨-, -, h1, h3, -⟩ := R y hy
      rcases h1 hk with h | ⟨h, h'⟩
      · exact .inl h
      · refine .inr ⟨by rw [← hl]; exact h, h', fun h4 => ?_⟩
        have := pos_lt (P1793.start_rim hx hr hp.consumer_kind (H y hy))
        rw [h4, hl] at h; push_cast at h; omega
    refine fin ⟨-rimLen x (adr c t), fun y hy => ?_⟩ ⟨1, fun y hy => ?_⟩ fun y hy hne _ => ?_
    · rw [hb]
      rcases h1 y hy with ⟨h, h'⟩ | ⟨h, -, h'⟩
      · simp only [hk, h, h', and_self, ite_true, sgn, one_ne_zero, ite_false]; push_cast; ring
      · simp only [hk, h, h', and_false, ite_false, sgn, one_ne_zero]; ring
    · rw [hb]
      rcases h1 y hy with ⟨h, h'⟩ | ⟨h, h2, h'⟩
      · simp [hk, h, h']
      · rw [ite_eq_right (fun h => h' h.2), ite_eq_right (by omega)]
    · simp only [hk, iff_true, hrt]
      have h6 := H y hy
      erw [e] at h6
      rw [hk] at h6
      rcases mem_sideLabels.1 (show (y.1.1, y.2.2) ∈ sideLabels (frameAt d.disk.boundary 0 T) .right from h6) with ⟨h, -⟩ | ⟨g, -, h⟩
      · exact (hne h).elim
      · exact List.mem_of_getElem? h

/-- **Every consumer but a bridge.** -/
theorem eat (hP : Plain c) (hp : Ports s t) (hx : c.Realized x P m) {r} (hr : (reqs c)[t.1]? = some r) (hb : ∀ a ε, r ≠ .bridge a ε)
    (hA : A ↔ firstAt x P m (reqs c) t.1 = 0) (hon : ∀ y ∈ Comm c s t x P m, y.1.1 ∈ rim x (adr c t)) : Eat c s t A x P m := by
  by_cases h0 : ∃ a, r = .terminal a .start
  · obtain ⟨a, rfl⟩ := h0
    exact eat_start hP hp hx hr (hA.2 (first_start hr))
  · exact eat_moving hp hx hr hb (fun a h => h0 ⟨a, h⟩) hA hon

end CriticalFK.P1886
