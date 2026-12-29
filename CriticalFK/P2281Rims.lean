import CriticalFK.P2281Hop

/-! P2281: the rims of a ring step in the words of its letters. `after_rim`: the survivor is X ++ T, if the frontier before was a :: T. `Rims`: what is used later; `rims_of`: it holds. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2281
open I01 S03 S08 P1856 P2051 P2052 P490 P2128 P656

section step
variable {k : ℕ} {x : FiniteSample k} {z : PeelState (ST1.representative x.1.1)} {e : PeelEvent (ST1.representative x.1.1)} {s : F14.Side} {runs : List ℕ}

/-- **The survivor of a ring step.** -/
theorem after_rim (H : Go x z e) (hs : e.step = .face s runs) : ∃ X T : List ℕ, T ≠ [] ∧ z.disk.boundary ~r (z.frame.active :: T) ∧ e.after.disk.boundary ~r (X ++ T) ∧
    X.length + 1 = runs.length ∧ ∀ c < X.length, X[c]? = e.after.disk.boundary[c]? := by
  obtain ⟨R, h1, h2, h3⟩ := face_stk H.ev hs
  have ht : e.after.frame.target = z.frame.target := P656.applySlot_target H.ev.2.2.1
  have hz : z.disk.boundary ~r (z.frame.active :: (z.frame.left.reverse ++ z.frame.target :: z.frame.right)) := valid_frameRim H.ev.1
  have ha : e.after.disk.boundary ~r (e.after.frame.active :: (e.after.frame.left.reverse ++ e.after.frame.target :: e.after.frame.right)) := valid_frameRim H.ev.2.1
  have new (c : ℕ) (hc : c < R.length) : R[c]? = e.after.disk.boundary[if s = .left then c else runs.length - 2 - c]? := by
    rw [← face_new (exact_of H.loc) H.ev hs (by omega), h2, List.getElem?_append_left hc]
  cases s with
  | left =>
    refine ⟨R, _, by simp, hz, ?_, h1, fun c hc => by simpa using new c hc⟩
    simp only [stk, SlotFrame.sideList, F14.Side.other, List.drop_succ_cons, List.drop_zero] at h2 h3
    rw [ht, h3, ← List.cons_append, h2, List.append_assoc] at ha
    exact ha
  | right =>
    refine ⟨R.reverse, _, by simp, hz, ?_, by simpa using h1, fun c hc => ?_⟩
    · simp only [stk, SlotFrame.sideList, F14.Side.other, List.drop_succ_cons, List.drop_zero] at h2 h3
      have h4 : e.after.frame.right ++ [e.after.frame.active] = z.frame.right ++ R.reverse := by
        have := congrArg List.reverse h2
        simpa using this
      rw [ht, h3] at ha
      refine ha.trans ?_
      have e1 : (z.frame.left.reverse ++ z.frame.target :: z.frame.right) ++ R.reverse = (z.frame.left.reverse ++ z.frame.target :: e.after.frame.right) ++ [e.after.frame.active] := by
        rw [List.append_assoc, List.cons_append, ← h4]; simp
      have e2 : (e.after.frame.active :: (z.frame.left.reverse ++ z.frame.target :: e.after.frame.right)) ~r ((z.frame.left.reverse ++ z.frame.target :: z.frame.right) ++ R.reverse) := by
        rw [e1]; exact List.isRotated_append (l := [e.after.frame.active])
      exact e2.trans List.isRotated_append
    · rw [List.length_reverse] at hc
      rw [List.getElem?_reverse hc, new _ (by omega)]
      simp only [reduceCtorEq, ite_false]
      congr 1; omega
end step

/-- The base at a letter. -/
def base {n : ℕ+} {M : ST1.Decorated n} {N : ℕ} (w : Fin N → Bool) (δ : Fin N → Bool → TutteSide M) (i : Fin N) : TutteSide M := tutteNext M (δ i (!w i))

section loop
variable {n : ℕ+} {M : ST1.Decorated n} {N : ℕ} {w : Fin N → Bool} {δ : Fin N → Bool → TutteSide M} {β : Bool}

theorem base_flag (H : Loop M w δ β) {i b t} (h : δ i b = .inl t) : base w δ i = P2129.bs M t := by
  obtain ⟨u, h1, h2, h3, -⟩ := H.tri i
  unfold base
  rw [h3]
  by_cases e : b = w i
  · subst e; rw [h1] at h; rw [Sum.inl_injective h]; rfl
  · have : b = !w i := by revert e; cases b <;> cases w i <;> simp
    subst this; rw [h2] at h; rw [← Sum.inl_injective h]; exact (bs_seam u).symm

/-- A flag with the base of a letter is one of its two flags. -/
theorem flag_base (H : Loop M w δ β) {i t} (h : lb (base w δ i) = lb (P2129.bs M t)) : ∃ b, δ i b = .inl t := by
  obtain ⟨u, h1, h2, h3, -⟩ := H.tri i
  have h := lb_inj h
  unfold base at h
  rw [h3] at h
  rcases bs_eq.1 h with rfl | rfl
  · exact ⟨_, h1⟩
  · exact ⟨_, h2⟩

theorem base_inj (H : Loop M w δ β) {i j} (h : lb (base w δ i) = lb (base w δ j)) : i = j := by
  obtain ⟨t, ht⟩ := H.cross j (w j)
  rw [base_flag H ht] at h
  obtain ⟨b, hb⟩ := flag_base H h
  exact (H.inj _ _ _ _ (hb.trans ht.symm)).1
end loop

/-- The three rims at a ring: F before it, C of the child, U of the survivor; A is the active side, r the letter at the root. -/
structure Rims {n : ℕ+} {M : ST1.Decorated n} {N : ℕ} (w : Fin N → Bool) (δ : Fin N → Bool → TutteSide M) (β : Bool) (A : TutteSide M) (r : Fin N) (F C U : List ℕ) : Prop where
  loop : Loop M w δ β
  first : r.val = 0
  outer : w r = true
  root : base w δ r = tutteFlip M A
  act : lb A ∈ F
  off : ∀ i, lb (base w δ i) ∉ F
  child : ∀ {j i}, w j = false → Hop w false j i → Cyc C (lb (base w δ i)) (lb (base w δ j))
  child' : ∀ {v v'}, Cyc C v v' → ∃ j i, w j = false ∧ Hop w false j i ∧ v = lb (base w δ i) ∧ v' = lb (base w δ j)
  new : ∀ {j i}, w j = true → Hop w true j i → i ≠ r → j ≠ r → Cyc U (lb (base w δ j)) (lb (base w δ i))
  last : ∀ {j q}, w j = true → Hop w true j r → j ≠ r → Cyc F (lb A) q → Cyc U (lb (base w δ j)) q
  head : ∀ {i p}, Hop w true r i → i ≠ r → Cyc F p (lb A) → Cyc U p (lb (base w δ i))
  none : ∀ {p q}, Hop w true r r → Cyc F p (lb A) → Cyc F (lb A) q → Cyc U p q
  cases : ∀ {v v'}, Cyc U v v' → (∃ j i, w j = true ∧ Hop w true j i ∧ i ≠ r ∧ j ≠ r ∧ v = lb (base w δ j) ∧ v' = lb (base w δ i)) ∨
    (∃ j, w j = true ∧ Hop w true j r ∧ j ≠ r ∧ v = lb (base w δ j) ∧ Cyc F (lb A) v') ∨ (∃ i, Hop w true r i ∧ i ≠ r ∧ v' = lb (base w δ i) ∧ Cyc F v (lb A)) ∨
    ((∀ i, w i = true → i = r) ∧ Cyc F v (lb A) ∧ Cyc F (lb A) v') ∨ Cyc F v v'

section step
variable {k : ℕ} {x : FiniteSample k} {z : PeelState (ST1.representative x.1.1)} {e : PeelEvent (ST1.representative x.1.1)} {s : F14.Side} {runs : List ℕ}

/-- The active side and its other side lie neither in the child nor in the survivor. -/
theorem act_gone (H : Go x z e) {A : TutteSide (ST1.representative x.1.1)} (hA : lb A = z.frame.active) : A ∉ range e.child.dart ∧ A ∉ range e.after.disk.dart ∧
    tutteFlip _ A ∉ range e.child.dart ∧ tutteFlip _ A ∉ range e.after.disk.dart := by
  have h1 : A ∉ range e.child.dart := fun h => H.split.slot _ (.inl h) hA
  have h2 : A ∉ range e.after.disk.dart := fun h => H.split.slot _ (.inr h) hA
  exact ⟨h1, h2, fun h => h1 ((range_flip H.child.toPlaced).1 h), fun h => h2 ((range_flip H.after.toPlaced).1 h)⟩

theorem rims_of (H : Go x z e) (hs : e.step = .face s runs) {δ A} (R : Ringed x z e s runs δ A) :
    ∃ r, Rims (rw' s runs) δ z.disk.blue A r z.disk.boundary e.child.boundary e.after.disk.boundary := by
  have hF := P1172.event_face H.ev hs
  have hsum : runs.sum = e.child.filling.1 := hF.2.1
  have hlt : 0 < runs.length := hF.1
  have tot : ct (runWord s runs) true (runWord s runs).length = runs.length := run_true s runs
  have tot' : ct (runWord s runs) false (runWord s runs).length = e.child.filling.1 := (run_false s runs).trans hsum
  obtain ⟨r₀, hr1, hr2⟩ := ct_surj (w := runWord s runs) (b := true) (c := 0) (by rw [tot]; exact hlt)
  have hN : 0 < (runWord s runs).length := r₀.pos
  let r : Fin (runWord s runs).length := ⟨0, hN⟩
  have hr : (runWord s runs)[r] = true := by
    have := word_first (s := s) (runs := runs) hN
    simpa using this
  have hnd := boundary_nodup _ H.ev.1.1
  have hndc := boundary_nodup _ H.child_inj
  -- the letter with the number 0 is the root
  have zero {i : Fin (runWord s runs).length} (hi : (runWord s runs)[i] = true) (h0 : ct (runWord s runs) true i.val = 0) : i = r := by
    by_contra hne
    have h1 : 0 < i.val := Nat.pos_of_ne_zero fun h => hne (Fin.ext h)
    have h2 : ct (runWord s runs) true 1 ≤ ct (runWord s runs) true i.val := ct_mono _ _ h1
    have h3 := ct_succ (w := runWord s runs) true r
    rw [hr, ite_eq_left rfl] at h3
    have h3 : ct (runWord s runs) true 1 = ct (runWord s runs) true 0 + 1 := h3
    rw [h0, h3] at h2
    exact Nat.not_succ_le_zero _ h2
  have rz : ct (runWord s runs) true r.val = 0 := ct_zero _ _
  have root : base (rw' s runs) δ r = tutteFlip _ A := R.root r hr rz
  have inj {i j} (h : lb (base (rw' s runs) δ i) = lb (base (rw' s runs) δ j)) : i = j := base_inj R.loop h
  -- the child
  have cnum {i : Fin (runWord s runs).length} (hi : (runWord s runs)[i] = false) : ct (runWord s runs) false i.val < e.child.filling.1 := tot' ▸ ct_lt hi
  have cget {i : Fin (runWord s runs).length} (hi : (runWord s runs)[i] = false) :
      e.child.boundary[(e.child.filling.1 - ct (runWord s runs) false i.val) % e.child.filling.1]? = some (lb (base (rw' s runs) δ i)) := by
    obtain ⟨a, h1, h2⟩ := R.inner i hi
    have := cnum hi
    rw [boundary_get_eq _ (Nat.mod_lt _ (by omega)) h1]
    exact congrArg (fun d => some (lb d)) h2.symm
  have child {j i : Fin (runWord s runs).length} (hj : (runWord s runs)[j] = false) (h : Hop (rw' s runs) false j i) :
      Cyc e.child.boundary (lb (base (rw' s runs) δ i)) (lb (base (rw' s runs) δ j)) := by
    have hi : (runWord s runs)[i] = false := h.kind
    have h1 := hop_count h
    rw [hj, ite_eq_left rfl, tot'] at h1
    have c1 := cnum hi
    have c2 := cnum hj
    refine ⟨_, cget hi, ?_⟩
    rw [← cget hj, boundary_length]
    congr 1
    unfold Nat.ModEq at h1
    rw [Nat.mod_eq_of_lt c1] at h1
    generalize ct (runWord s runs) false i.val = a at *
    generalize ct (runWord s runs) false j.val = b at *
    generalize e.child.filling.1 = K at *
    rw [Nat.mod_add_mod]
    rcases (Nat.succ_le_of_lt c2).eq_or_lt with h2 | h2
    · have h2 : b + 1 = K := h2
      rw [h2, Nat.mod_self] at h1
      rw [h1, show K - 0 + 1 = (K - b) + K by omega, Nat.add_mod_right]
    · rw [Nat.mod_eq_of_lt h2] at h1
      rw [h1, show K - (b+1) + 1 = K - b by omega]
  -- the survivor
  obtain ⟨X, T, hT, f1, f2, f3, f4⟩ := after_rim H hs
  rw [← R.act] at f1
  have hn : (lb A :: T).Nodup := f1.nodup_iff.1 hnd
  have uget {i : Fin (runWord s runs).length} (hi : (runWord s runs)[i] = true) (h0 : i ≠ r) :
      ct (runWord s runs) true i.val ≠ 0 ∧ ct (runWord s runs) true i.val - 1 < X.length ∧ X[ct (runWord s runs) true i.val - 1]? = some (lb (base (rw' s runs) δ i)) := by
    have h1 : ct (runWord s runs) true i.val ≠ 0 := fun h => h0 (zero hi h)
    have h2 := ct_lt hi
    rw [tot] at h2
    exact ⟨h1, by omega, by rw [f4 _ (by omega)]; exact R.outer i hi h1⟩
  have ulet {c v} (h : X[c]? = some v) : ∃ i : Fin (runWord s runs).length, (runWord s runs)[i] = true ∧ i ≠ r ∧ ct (runWord s runs) true i.val = c + 1 ∧ v = lb (base (rw' s runs) δ i) := by
    have h1 := (List.getElem?_eq_some_iff.1 h).1
    obtain ⟨i, h2, h3⟩ := ct_surj (w := runWord s runs) (b := true) (c := c + 1) (by rw [tot]; omega)
    have h4 : i ≠ r := by rintro rfl; rw [rz] at h3; omega
    refine ⟨i, h2, h4, h3, ?_⟩
    have := (uget h2 h4).2.2
    rw [h3, Nat.add_sub_cancel, h] at this
    exact Option.some.inj this
  have cnt {j i : Fin (runWord s runs).length} (hj : (runWord s runs)[j] = true) (h : Hop (rw' s runs) true j i) :
      ct (runWord s runs) true i.val = (ct (runWord s runs) true j.val + 1) % runs.length := by
    have h1 := hop_count h
    have h2 := ct_lt (w := runWord s runs) (show (runWord s runs)[i] = true from h.kind)
    rw [hj, ite_eq_left rfl, tot] at h1
    rw [tot] at h2
    unfold Nat.ModEq at h1
    rwa [Nat.mod_eq_of_lt h2] at h1
  -- the letter after j has the next number
  have step {j i : Fin (runWord s runs).length} (hj : (runWord s runs)[j] = true) (h : Hop (rw' s runs) true j i) (hi : i ≠ r) :
      ct (runWord s runs) true i.val = ct (runWord s runs) true j.val + 1 := by
    have h1 := cnt hj h
    have h2 := ct_lt hj
    rw [tot] at h2
    rcases (Nat.succ_le_of_lt h2).eq_or_lt with h3 | h3
    · have h3 : ct (runWord s runs) true j.val + 1 = runs.length := h3
      rw [h3, Nat.mod_self] at h1
      exact absurd (zero h.kind h1) hi
    · rwa [Nat.mod_eq_of_lt h3] at h1
  have wrap {j : Fin (runWord s runs).length} (hj : (runWord s runs)[j] = true) (h : Hop (rw' s runs) true j r) : ct (runWord s runs) true j.val + 1 = runs.length := by
    have h1 := cnt hj h
    have h2 := ct_lt hj
    rw [tot] at h2
    rw [rz] at h1
    by_contra h3
    rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
  have ex (j) : ∃ i, Hop (rw' s runs) true j i := hop_exists (w := rw' s runs) (l := r) hr j
  have uniq {i j : Fin (runWord s runs).length} (hi : (runWord s runs)[i] = true) (hj : (runWord s runs)[j] = true) (h : ct (runWord s runs) true i.val = ct (runWord s runs) true j.val) : i = j := by
    by_cases h1 : i = r
    · subst h1; exact (zero hj (h.symm.trans rz)).symm
    by_cases h2 : j = r
    · subst h2; exact zero hi (h.trans rz)
    have a1 := (uget hi h1).2.2
    have a2 := (uget hj h2).2.2
    rw [h, a2] at a1
    exact inj (Option.some.inj a1).symm
  refine ⟨r, R.loop, rfl, hr, root, by rw [R.act]; exact P874.active_boundary H.ev.1, fun i => ?_, child, fun {v v'} h => ?_, fun {j i} hj h h1 h2 => ?_, fun {j q} hj h h1 h2 => ?_,
    fun {i p} h h1 h2 => ?_, fun {p q} h h1 h2 => ?_, fun {v v'} h => ?_⟩
  · have hl : (facePanel x z e).label (Fin.cast (by rw [R.panel]; rfl) i) = some (lb (base (rw' s runs) δ i)) := by
      have : ∀ (P : RingPanel (ST1.representative x.1.1)) (hP : P = panelOf (rw' s runs) δ runs.length fun i => P1351.baseAt s runs i) (h : (runWord s runs).length = P.length),
          P.label (Fin.cast h i) = some (lb (base (rw' s runs) δ i)) := by rintro P rfl h; rfl
      exact this _ R.panel _
    exact (P1343.label_sits H.ev hs hl).1.off
  · obtain ⟨m, h1, h2⟩ := id h
    have hK := (List.getElem?_eq_some_iff.1 h2).1
    have hK' := (List.getElem?_eq_some_iff.1 h1).1
    set b := (m+1) % e.child.boundary.length with hb
    rw [boundary_length] at hK hK'
    obtain ⟨j, h3, h4⟩ := ct_surj (w := runWord s runs) (b := false) (c := (e.child.filling.1 - b) % e.child.filling.1) (by rw [tot']; exact Nat.mod_lt _ (by omega))
    have h5 := cget h3
    have h6 : (e.child.filling.1 - ct (runWord s runs) false j.val) % e.child.filling.1 = b := by
      rw [h4]
      rcases Nat.eq_zero_or_pos b with h0 | h0
      · rw [h0]; simp
      · rw [Nat.mod_eq_of_lt (by omega : e.child.filling.1 - b < _), show e.child.filling.1 - (e.child.filling.1 - b) = b by omega, Nat.mod_eq_of_lt hK]
    rw [h6, h2] at h5
    obtain rfl := Option.some.inj h5
    obtain ⟨i, hi⟩ := hop_exists (w := rw' s runs) (l := j) h3 j
    exact ⟨j, i, h3, hi, cyc_left hndc h (child h3 hi), rfl⟩
  · obtain ⟨a1, a2, a3⟩ := uget hj h2
    obtain ⟨b1, b2, b3⟩ := uget h.kind h1
    refine cyc_rot f2.symm (app_new a3 ?_)
    rw [← b3, step hj h h1]; congr 1; omega
  · obtain ⟨a1, a2, a3⟩ := uget hj h1
    have := wrap hj h
    exact cyc_rot f2.symm (app_right hn hT (by omega) a3 (cyc_rot f1 h2))
  · obtain ⟨b1, b2, b3⟩ := uget h.kind h1
    rw [step hr h h1, rz] at b3
    exact cyc_rot f2.symm (app_left hn hT b3 (cyc_rot f1 h2))
  · have := wrap hr h
    rw [rz] at this
    obtain rfl : X = [] := List.length_eq_zero_iff.1 (by omega)
    exact cyc_rot f2.symm (by rw [List.nil_append]; exact app_none hn hT (cyc_rot f1 h1) (cyc_rot f1 h2))
  · rcases cyc_app (a := lb A) hT (cyc_rot f2 h) with ⟨c, h1, h2⟩ | ⟨c, h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | h1
    · obtain ⟨j, j1, j2, j3, rfl⟩ := ulet h1
      obtain ⟨i, i1, i2, i3, rfl⟩ := ulet h2
      obtain ⟨l, hl⟩ := ex j
      have := cnt j1 hl
      have h5 := (List.getElem?_eq_some_iff.1 h2).1
      rw [Nat.mod_eq_of_lt (by omega)] at this
      obtain rfl : l = i := uniq hl.kind i1 (by omega)
      exact .inl ⟨j, l, j1, hl, i2, j2, rfl, rfl⟩
    · obtain ⟨j, j1, j2, j3, rfl⟩ := ulet h2
      obtain ⟨l, hl⟩ := ex j
      have := cnt j1 hl
      rw [show ct (runWord s runs) true j.val + 1 = runs.length by omega, Nat.mod_self] at this
      obtain rfl := zero hl.kind this
      exact .inr (.inl ⟨j, j1, hl, j2, rfl, cyc_rot f1.symm h3⟩)
    · obtain ⟨i, i1, i2, i3, rfl⟩ := ulet h1
      obtain ⟨l, hl⟩ := ex r
      have := cnt hr hl
      have h5 := (List.getElem?_eq_some_iff.1 h1).1
      rw [rz, Nat.mod_eq_of_lt (by omega)] at this
      obtain rfl : l = i := uniq hl.kind i1 (by omega)
      exact .inr (.inr (.inl ⟨l, hl, i2, rfl, cyc_rot f1.symm h2⟩))
    · refine .inr (.inr (.inr (.inl ⟨fun i hi => ?_, cyc_rot f1.symm h2, cyc_rot f1.symm h3⟩)))
      have := ct_lt (w := runWord s runs) hi
      rw [tot, ← f3, h1] at this
      exact zero hi (Nat.lt_one_iff.1 this)
    · exact .inr (.inr (.inr (.inr (cyc_rot f1.symm h1))))
end step
end CriticalFK.P2281
#print axioms CriticalFK.P2281.rims_of
