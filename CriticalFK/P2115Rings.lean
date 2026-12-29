import CriticalFK.P2115Outer

/-! P2115: the two sides of the central slices and the inner sides of the other slices, both sequences at once. The text of `P1989Rings`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical
namespace CriticalFK.P2115.Duo
open I01 S08 P965 P873 P1514 P1649 P1995
open P2069 (Stage Tick Loc Spot)
open P865 (isRing)

variable {D : Duo} {n : Bool × ℕ → S12.Address}

/-- **Slices of the central ring.** -/
theorem central {i : ℕ} {a b : MosaicTime} (hr : (mosaicRequests (D.A false).h)[i]? = some (.central a b)) (k : ℕ) : Good D.world (D.lab i true k) := by
  have C := D.ctx
  have n0 : D.world.Cal fun _ => [] := cal_blue hr
  have n1 : D.world.Cal fun _ => [0] := cal_red D
  have E : ∀ c, ∃ a' b', (mosaicRequests (D.A c).h)[i]? = some (.central a' b') := fun c => by
    cases c with
    | false => exact ⟨a, b, hr⟩
    | true =>
      obtain ⟨u, hu⟩ := partner false true hr
      have := (D.form.form i _ _ hr hu).1
      cases u <;> first | exact ⟨_, _, hu⟩ | exact this.elim
  have hP : ∀ᶠ z in D.F, rimLen (D.Z z).x [] = palmBlue (D.Z z).x ∧ rimLen (D.Z z).x [0] = palmRed (D.Z z).x ∧ innerBefore (centralPanel (D.Z z).x) (palmBlue (D.Z z).x) = palmRed (D.Z z).x :=
    of_top fun c => P1645.palm_blue (D.E c).late.set.ready
  have e : ∀ᶠ z in D.F, ∃ d d', mosaicCaller (D.Z z).x [] = some d ∧ mosaicCaller (D.Z z).x [0] = some d' ∧ (D.Z z).slice i false < (D.Z z).slice i true ∧ (D.Z z).slice i true ≤ palmBlue (D.Z z).x ∧
      D.lab i true 0 z = P965.arc d.disk.boundary id ((D.Z z).slice i false) ((D.Z z).slice i true) ∧
      D.lab i true 1 z = P965.arc d'.disk.boundary (fun r => (palmRed (D.Z z).x - r) % palmRed (D.Z z).x) (innerBefore (centralPanel (D.Z z).x) ((D.Z z).slice i false)) (innerBefore (centralPanel (D.Z z).x) ((D.Z z).slice i true)) ∧
      ∀ k, D.lab i true (k + 2) z = [] := of_top fun c => by
    obtain ⟨a', b', h1⟩ := E c
    filter_upwards [P1648.central_ev (D.E c).seen h1, valid_at h1] with j ⟨pair, d, d', hp, k1, k2, _, k3, k4, _⟩ hv
    obtain ⟨m1, m2, m3, m4, m5⟩ := P1648.central_read h1 hv hp
    have en := (P2110.central_ends (S := (D.A c).stage j) h1).2.2
    have e0 : (D.Z (c,j)).slice i false = _ := en false
    have e1 : (D.Z (c,j)).slice i true = _ := en true
    simp only [Bool.false_eq_true, ite_false] at e0
    simp only [ite_true] at e1
    rw [e0, e1]
    refine ⟨d, d', k1, k3, m1, m2, ?_, ?_, fun k => ?_⟩
    · refine (congrArg (List.map Prod.fst) m3).trans ?_
      rw [List.zipIdx_map_fst, k2]; rfl
    · refine (congrArg (List.map Prod.fst) m4).trans ?_
      rw [List.zipIdx_map_fst, k4]; rfl
    · exact congrArg (List.map Prod.fst) (m5 k)
  have req : ∀ᶠ z in D.F, ∃ t u, (D.Z z).req i = some (.central t u) := D.ev.2 fun c => .of_forall fun j => E c
  rcases k with - | - | k
  · refine Good.arc C n0 (A := fun z => ((D.Z z).slice i false : ℤ)) (B := fun z => ((D.Z z).slice i true : ℤ))
      (rp_of (q := .blue i false) (req.mono fun z ⟨t, u, h⟩ => .blue h)) (rp_of (q := .blue i true) (req.mono fun z ⟨t, u, h⟩ => .blue h)) ?_ ?_
    · change ∀ᶠ z in D.F, _
      filter_upwards [e, hP] with z ⟨d, d', h1, h2, h3, h4, _⟩ h5; dsimp only [world]; omega
    · change ∀ᶠ z in D.F, _
      filter_upwards [e, hP] with z ⟨d, d', h1, h2, h3, h4, h6, _⟩ h5
      rw [h6]
      exact arc_forward h1 (by have h7 := rim_length h1; rw [h5.1] at h7; omega) h3.le
  · have in1 : ∀ᶠ z in D.F, innerBefore (centralPanel (D.Z z).x) ((D.Z z).slice i false) ≤ innerBefore (centralPanel (D.Z z).x) ((D.Z z).slice i true) ∧
        innerBefore (centralPanel (D.Z z).x) ((D.Z z).slice i true) ≤ palmRed (D.Z z).x := by
      filter_upwards [e, hP] with z ⟨d, d', h1, h2, h3, h4, _⟩ h5
      exact ⟨P1648.inner_mono _ h3.le, (P1648.inner_mono _ h4).trans h5.2.2.le⟩
    have cut : ∀ c, D.RP (fun _ => [0]) fun z => (palmRed (D.Z z).x : ℤ) - innerBefore (centralPanel (D.Z z).x) ((D.Z z).slice i c) + 1 := fun c =>
      rp_add (rp_of (q := .red i c) (req.mono fun z ⟨t, u, h⟩ => .red h)) 1
    have G : Good D.world fun z => (D.lab i true 1 z).reverse := by
      refine Good.arc C n1 (cut true) (cut false) ?_ ?_
      · change ∀ᶠ z in D.F, _
        filter_upwards [in1, hP] with z h1 h3; dsimp only [world]; omega
      · change ∀ᶠ z in D.F, _
        filter_upwards [e, hP, in1] with z ⟨d, d', h1, h2, h3, h4, h6, h7, _⟩ h5 h8
        rw [h7]
        exact arc_backward h2 (R := palmRed (D.Z z).x) (by have h9 := rim_length h2; rw [h5.2.1] at h9; exact_mod_cast h9) h8.2 h8.1
    exact G.reverse.congr (.of_forall fun j => (List.reverse_reverse _).symm)
  · refine Good.nil.congr ?_
    change ∀ᶠ z in D.F, _
    exact e.mono fun z ⟨_, _, _, _, _, _, _, _, h⟩ => h k

/-- **The inner sides of the other slices.** -/
theorem inner {i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests (D.A false).h)[i]? = some r) (hR : isRing r = true) : Good D.world (D.lab i true 1) := by
  have C := D.ctx
  have hj := (ring_kinds hR).1
  have H := jmp_of hr hj
  have hn := cal_of hr
  obtain ⟨s, hs, hb⟩ := kid_at hn H
  have hs' : D.world.Cal (kid (D.name i r.address.length) s) := hs
  obtain ⟨σ, R⟩ := ring_ev hr hR
  have G : ∀ᶠ z in D.F, ∃ y e runs d, P965.BornAt (D.Z z).x (D.Z z).P (D.Z z).h (D.Z z).m (D.name i r.address.length z) (kid (D.name i r.address.length) s z) i y e ∧ e.step = .face σ runs ∧
      mosaicCaller (D.Z z).x (kid (D.name i r.address.length) s z) = some d ∧ d.disk.boundary.length = runs.sum ∧
      innerBefore (facePanel (D.Z z).x.2.1 y e) ((D.Z z).slice i false) ≤ innerBefore (facePanel (D.Z z).x.2.1 y e) ((D.Z z).slice i true) ∧
      innerBefore (facePanel (D.Z z).x.2.1 y e) ((D.Z z).slice i true) ≤ runs.sum ∧
      D.lab i true 1 z = P965.arc d.disk.boundary (fun k => (runs.sum - k) % runs.sum)
        (if σ = .left then innerBefore (facePanel (D.Z z).x.2.1 y e) ((D.Z z).slice i false) else runs.sum - innerBefore (facePanel (D.Z z).x.2.1 y e) ((D.Z z).slice i true))
        (if σ = .left then innerBefore (facePanel (D.Z z).x.2.1 y e) ((D.Z z).slice i true) else runs.sum - innerBefore (facePanel (D.Z z).x.2.1 y e) ((D.Z z).slice i false)) := D.ev.2 fun b => by
    obtain ⟨u, h1, h2, h3, _, h5, _⟩ := req_at hr b
    filter_upwards [D.ev.1 R b, D.ev.1 (born_ev hn hs H hb) b, D.up (valid_at h1), D.up (ends_one h1 (h5.trans hR))]
      with j ⟨y, e, runs, c, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ ⟨y2, e2, b1, b2, b3, _⟩ hv q
    obtain rfl : y = y2 := Option.some.inj (a3.1.symm.trans b1.1)
    obtain rfl : e = e2 := Option.some.inj (a3.2.symm.trans b1.2)
    obtain ⟨-, c0, hc0, hc⟩ := id b2
    unfold Ev at a3
    rw [h2 j] at a3
    obtain ⟨q1, q2, -⟩ := q y e _ runs a3 a8
    obtain ⟨z', e', s', runs', k1, -, k3, -, -, -, k6, -⟩ := P1648.face_read h1 (h5.trans hR) hv
    obtain rfl : y = z' := Option.some.inj (a3.1.symm.trans k1.1)
    obtain rfl : e = e' := Option.some.inj (a3.2.symm.trans k1.2)
    cases a8.symm.trans k3
    have hd : (detachedCaller (D.Z (b,j)).x.2.1 c0 e).disk = e.child := P505.detachedCaller_disk _ _ _
    have hsum := ((P1645.step_lengths a3.1 a3.2).2 _ runs a8).1
    have hall := (P1646.Gap5_of.2 _ _ _ y e _ runs a3.1 a3.2 a8).2.1
    refine ⟨y, e, runs, _, b2, a8, hc, ?_, P1648.inner_mono _ a11.le, (P1648.inner_mono _ a12).trans hall.le, ?_⟩
    · rw [P656.boundary_length, hd]; exact hsum
    · refine (congrArg (List.map Prod.fst) k6).trans ?_
      rw [List.zipIdx_map_fst, hd, ← q1, ← q2]; rfl
  have K : ∀ᶠ z in D.F, ∃ r', (D.Z z).req i = some r' ∧ r'.isChunk = true := D.ev.2 fun b => .of_forall fun j => by
    obtain ⟨r', h1, _, _, _, _, _, h2, _⟩ := req_at hr b
    exact ⟨r', h1, h2.trans (ring_kinds hR).2.2.2.1⟩
  -- the two ends on the rim of the disk inside
  have cut : ∀ c, ∃ v : Bool × ℕ → ℤ, D.RP (kid (D.name i r.address.length) s) v ∧ ∀ᶠ z in D.F, ∀ y e runs, P965.BornAt (D.Z z).x (D.Z z).P (D.Z z).h (D.Z z).m (D.name i r.address.length z) (kid (D.name i r.address.length) s z) i y e →
      e.step = .face σ runs → v z = if σ = .left then (runs.sum : ℤ) - innerBefore (facePanel (D.Z z).x.2.1 y e) ((D.Z z).slice i c) else innerBefore (facePanel (D.Z z).x.2.1 y e) ((D.Z z).slice i c) := fun c => by
    have ev : ∀ᶠ z in D.F, ∃ v : ℤ, P2069.Reads (D.Z z) (.inside i c) (kid (D.name i r.address.length) s z) .rim v ∧ ∀ y e runs, P965.BornAt (D.Z z).x (D.Z z).P (D.Z z).h (D.Z z).m (D.name i r.address.length z) (kid (D.name i r.address.length) s z) i y e →
        e.step = .face σ runs → v = if σ = .left then (runs.sum : ℤ) - innerBefore (facePanel (D.Z z).x.2.1 y e) ((D.Z z).slice i c) else innerBefore (facePanel (D.Z z).x.2.1 y e) ((D.Z z).slice i c) := by
      filter_upwards [G, K] with z ⟨y, e, runs, d, g1, g2, _⟩ ⟨r', k1, k2⟩
      refine ⟨_, .inside k1 k2 (H z) g1 g2, fun y' e' runs' g1' g2' => ?_⟩
      obtain rfl : y = y' := Option.some.inj (g1.1.1.symm.trans g1'.1.1)
      obtain rfl : e = e' := Option.some.inj (g1.1.2.symm.trans g1'.1.2)
      cases g2.symm.trans g2'; rfl
    obtain ⟨v, ev⟩ := ev.choice
    exact ⟨v, rp_of (ev.mono fun z h => h.1), ev.mono fun z h => h.2⟩
  obtain ⟨v0, m0, g0⟩ := cut false
  obtain ⟨v1, m1, g1⟩ := cut true
  have K : Good D.world fun z => (D.lab i true 1 z).reverse := by
    by_cases h0 : σ = .left
    · refine Good.arc C hs' (A := fun z => v1 z + 1) (B := fun z => v0 z + 1) (rp_add m1 1) (rp_add m0 1) ?_ ?_
      · change ∀ᶠ z in D.F, _
        filter_upwards [G, g0, g1] with z ⟨y, e, runs, d, a1, a2, a3, a4, a5, a6, _⟩ h1 h2
        have h1 := h1 y e runs a1 a2; have h2 := h2 y e runs a1 a2
        rw [ite_eq_left h0] at h1 h2
        have := rim_length a3
        dsimp only [world]; omega
      · change ∀ᶠ z in D.F, _
        filter_upwards [G, g0, g1] with z ⟨y, e, runs, d, a1, a2, a3, a4, a5, a6, a7⟩ h1 h2
        rw [h1 y e runs a1 a2, h2 y e runs a1 a2, a7]
        simp only [ite_eq_left h0]
        exact arc_backward a3 a4 a6 a5
    · refine Good.arc C hs' (A := fun z => v0 z + 1) (B := fun z => v1 z + 1) (rp_add m0 1) (rp_add m1 1) ?_ ?_
      · change ∀ᶠ z in D.F, _
        filter_upwards [G, g0, g1] with z ⟨y, e, runs, d, a1, a2, a3, a4, a5, a6, _⟩ h1 h2
        have h1 := h1 y e runs a1 a2; have h2 := h2 y e runs a1 a2
        rw [ite_eq_right h0] at h1 h2
        have := rim_length a3
        dsimp only [world]; omega
      · change ∀ᶠ z in D.F, _
        filter_upwards [G, g0, g1] with z ⟨y, e, runs, d, a1, a2, a3, a4, a5, a6, a7⟩ h1 h2
        rw [h1 y e runs a1 a2, h2 y e runs a1 a2, a7]
        simp only [ite_eq_right h0]
        have := arc_backward a3 a4 (lo := runs.sum - innerBefore (facePanel (D.Z z).x.2.1 y e) ((D.Z z).slice i true)) (hi := runs.sum - innerBefore (facePanel (D.Z z).x.2.1 y e) ((D.Z z).slice i false)) (Nat.sub_le _ _) (by omega)
        convert this using 1 <;> first | rfl | omega
  exact K.reverse.congr (.of_forall fun j => (List.reverse_reverse _).symm)

end CriticalFK.P2115.Duo
