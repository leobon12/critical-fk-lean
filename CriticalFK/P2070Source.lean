import CriticalFK.P2070Kept

/-! P2070: `SourceStep`, second part: slots of the central ring (`central_twin`) and of inner sides of slices (`inner_twin`), after `P1804Wrap`. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2070
open I01 S08 S03 P799 P873 P872 P1649 P1514
open P866 hiding sideLen
open P865 hiding reqs
open P965 (arc innerBefore)
open P1804 (st sp st_eq sp_eq row_slot alive_of occurs_consumer strictly child_of_ring rim_eq caller_of_rim rimPos_eq arc_entry root_caller first_blue first_red)

variable {c c' : FiniteChartCode} {x x' : PalmSample} {P P' : ℝ} {m m' : MosaicMarks} {i j v s : ℕ} {a a' n n' : S12.Address} {r r' : MosaicRequest} {q : Row}

/-! ### Emptiness of inner sides -/

theorem inner_empty_all (hx : c.Realized x P m) (hi : (reqs c)[i]? = some r) (hr : r.isChunk = true) (hp : ∃ pair, embeddedCut (markedLoop x) = some pair) :
    innerAt x P m (reqs c) i = 0 ↔ chartInterface x P c.key.requests m (i, true, 1) = [] := by
  by_cases h0 : isRing r = true
  · exact inner_empty hx hi h0
  obtain ⟨pair, hp⟩ := hp
  have A : Adm x P (reqs c) m := adm_of hx.1
  have arc0 : ∀ (B : List ℕ) (f : ℕ → ℕ) (u v : ℕ), (arc B f u v).zipIdx = [] ↔ v ≤ u := by
    intro B f u v
    rw [← List.length_eq_zero_iff, List.length_zipIdx, arc, List.length_map, List.length_range']; omega
  obtain ⟨t, u, rfl⟩ : ∃ t u, r = .central t u := by cases r <;> simp_all [isRing, MosaicRequest.isChunk]
  obtain ⟨h1, h2, -, h3, -⟩ := P1648.central_read hi (A.valid i _ hi) hp
  rw [(P1804.inner_center A hp (mem_centrals.2 ⟨t, u, hi⟩)).2.2, h3, arc0, st_eq hi, sp_eq hi]
  change (innerBefore _ ⌊(palmBlue x : ℝ) * mosaicTime m u⌋₊ : ℤ) - innerBefore _ ⌊(palmBlue x : ℝ) * mosaicTime m t⌋₊ = 0 ↔ _
  have := P1648.inner_mono (centralPanel x) h1.le
  omega

theorem inner_zero2 (K : Kin c c') (hx : c.Realized x P m) (hx' : c'.Realized x' P' m') (hi : (reqs c)[i]? = some r) (hr : r.isChunk = true)
    (hp : ∃ pair, embeddedCut (markedLoop x) = some pair) (hp' : ∃ pair, embeddedCut (markedLoop x') = some pair) :
    innerAt x P m (reqs c) i = 0 ↔ innerAt x' P' m' (reqs c') i = 0 := by
  obtain ⟨r', hi', hsr, -⟩ := form_get K.form hi
  rw [inner_empty_all hx hi hr hp, inner_empty_all hx' hi' (by rw [SR.chunk hsr]; exact hr) hp']
  have hq : (i, true, 1) ∈ P1801.prts c := List.mem_append_left _ (P1629.port_range (List.getElem?_eq_some_iff.1 hi).1 true (.inr rfl))
  exact ⟨empty_mate K.form K.ports hx hx' hq, empty_mate K.symm.form K.symm.ports hx' hx (K_mem K hq)⟩

/-- A finite sum of inner numbers vanishes in all realizations of both codes or in none. -/
theorem sum_zero2 (K : Kin c c') (hx : c.Realized x P m) (hx' : c'.Realized x' P' m') (hp : ∃ pair, embeddedCut (markedLoop x) = some pair)
    (hp' : ∃ pair, embeddedCut (markedLoop x') = some pair) {S : Finset ℕ} (hS : ∀ i ∈ S, ∃ r, (reqs c)[i]? = some r ∧ r.isChunk = true) :
    ∑ i ∈ S, innerAt x P m (reqs c) i = 0 ↔ ∑ i ∈ S, innerAt x' P' m' (reqs c') i = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => P1804.inner_nonneg _ i, Finset.sum_eq_zero_iff_of_nonneg fun i _ => P1804.inner_nonneg _ i]
  refine forall₂_congr fun i hi => ?_
  obtain ⟨r, h1, h2⟩ := hS i hi
  exact inner_zero2 K hx hx' h1 h2 hp hp'

/-! ### The backward reading of a rim -/

/-- `P1804.wrap` for two codes; the wrap at index 0 happens in all realizations of both codes or in none. -/
theorem wrap2 (K : Kin c c') {L U D R L' U' D' R' : Obs} (hL : TwinOn c c' L L') (hU : TwinOn c c' U U')
    (h : ∀ x P m, c.Realized x P m → ∃ l u δ : ℕ, L x P m = l ∧ U x P m = u ∧ D x P m = δ ∧ u + δ < l ∧ R x P m = ((l - (u + δ)) % l : ℕ))
    (h' : ∀ x P m, c'.Realized x P m → ∃ l u δ : ℕ, L' x P m = l ∧ U' x P m = u ∧ D' x P m = δ ∧ u + δ < l ∧ R' x P m = ((l - (u + δ)) % l : ℕ))
    (h0 : ∀ x P m x' P' m', c.Realized x P m → c'.Realized x' P' m' → (U x P m = 0 ↔ U' x' P' m' = 0))
    (h1 : ∀ x P m x' P' m', c.Realized x P m → c'.Realized x' P' m' → (D x P m = 0 ↔ D' x' P' m' = 0)) :
    TwinOn c c' (fun x P m => R x P m + D x P m) fun x P m => R' x P m + D' x P m := by
  obtain ⟨x0, P0, m0, hx0⟩ := K.real
  obtain ⟨x1, P1, m1, hx1⟩ := K.real'
  have val : ∀ {l u δ : ℕ} {Lz Uz Dz Rz : ℤ}, Lz = l → Uz = u → Dz = δ → u + δ < l → Rz = ((l - (u + δ)) % l : ℕ) → (Uz = 0 ∧ Dz = 0 → Rz + Dz = 0) ∧ (¬ (Uz = 0 ∧ Dz = 0) → Rz + Dz = Lz - Uz) := by
    intro l u δ Lz Uz Dz Rz h2 h3 h4 h5 h6
    constructor
    · rintro ⟨h7, h8⟩
      have hu : u = 0 := by omega
      have hd : δ = 0 := by omega
      subst hu hd
      rw [h6, h4]; simp
    · intro hz
      have hud : u + δ ≠ 0 := fun h9 => hz ⟨by omega, by omega⟩
      rw [Nat.mod_eq_of_lt (by omega)] at h6
      rw [h6, h2, h3, h4]
      push_cast [Nat.cast_sub h5.le]
      ring
  have k1 : ∀ x P m, c.Realized x P m → (U x P m = 0 ∧ D x P m = 0 ↔ U' x1 P1 m1 = 0 ∧ D' x1 P1 m1 = 0) := fun x P m hx => and_congr (h0 _ _ _ _ _ _ hx hx1) (h1 _ _ _ _ _ _ hx hx1)
  have k2 : ∀ x P m, c'.Realized x P m → (U' x P m = 0 ∧ D' x P m = 0 ↔ U' x1 P1 m1 = 0 ∧ D' x1 P1 m1 = 0) := fun x P m hx =>
    (and_congr (h0 _ _ _ _ _ _ hx0 hx).symm (h1 _ _ _ _ _ _ hx0 hx).symm).trans (k1 _ _ _ hx0)
  by_cases hz : U' x1 P1 m1 = 0 ∧ D' x1 P1 m1 = 0
  · refine (TwinOn.const 0).congr (fun x P m hx => ?_) fun x P m hx => ?_
    · obtain ⟨l, u, δ, h2, h3, h4, h5, h6⟩ := h x P m hx
      exact (val h2 h3 h4 h5 h6).1 ((k1 x P m hx).2 hz)
    · obtain ⟨l, u, δ, h2, h3, h4, h5, h6⟩ := h' x P m hx
      exact (val h2 h3 h4 h5 h6).1 ((k2 x P m hx).2 hz)
  · refine (hL.sub hU).congr (fun x P m hx => ?_) fun x P m hx => ?_
    · obtain ⟨l, u, δ, h2, h3, h4, h5, h6⟩ := h x P m hx
      exact (val h2 h3 h4 h5 h6).2 fun g => hz ((k1 x P m hx).1 g)
    · obtain ⟨l, u, δ, h2, h3, h4, h5, h6⟩ := h' x P m hx
      exact (val h2 h3 h4 h5 h6).2 fun g => hz ((k2 x P m hx).1 g)

theorem first_const2 (hL2 : Lifts2 c c') (hq : q.In c) : ∀ x P m x' P' m', c.Realized x P m → c'.Realized x' P' m' →
    (((wit c q x P m).1.2 : ℤ) = 0 ↔ ((wit c' q x' P' m').1.2 : ℤ) = 0) := fun x P m x' P' m' hx hx' => by
  exact_mod_cast (hL2 q hq x P m x' P' m' hx hx').first

theorem cut_on (hon : OnRim c q a) (hx : c.Realized x P m) : ∃ pair, embeddedCut (markedLoop x) = some pair :=
  let ⟨_, hd, _⟩ := caller_of_rim (hon _ _ _ hx); cut_of hd

/-! ### The central ring -/

theorem blue_value (hq : q.In c) (hoff : ∀ b, b <+: a → b ≠ a → OffRim c q b) {t u} (hi : (reqs c)[q.source.1]? = some (.central t u)) (hy : q.source.2.2 = 0) (hx : c.Realized x P m)
    (hp : ∃ pair, embeddedCut (markedLoop x) = some pair) : rimPos x a (slot c q x P m) - sourcePos c q x P m = st x P m (reqs c) q.source.1 := by
  obtain ⟨pair, hp⟩ := hp
  obtain ⟨h1, h2, h3, -⟩ := P1648.central_read (P := P) hi ((adm_of hx.1).valid _ _ hi) (pair := pair) hp
  have h4 := (row_slot hq hx).1
  rw [show q.source = (q.source.1, true, 0) from Prod.ext rfl (Prod.ext (row_slot hq hx).2.2.1 hy)] at h4
  erw [h3] at h4
  have hlen : pair.1.boundary.length = palmBlue x := by rw [P656.boundary_length, (P874.central_split x hp).2.1]
  obtain ⟨h5, h6⟩ := arc_entry h4 fun r _ h => by rw [hlen]; exact h.trans_le h2
  have hr := (root_caller hp).1 ▸ List.mem_of_getElem? h6
  obtain rfl := first_blue hr fun a' h7 h8 => hoff a' h7 h8 x P m hx
  have h7 : Rim x [] (⌊(palmBlue x : ℝ) * mosaicTime m t⌋₊ + _) _ := ⟨freshCaller x.2.1 pair.1 true, by simp [mosaicCaller, hp], h6⟩
  rw [rimPos_eq h7, show st x P m (reqs c) q.source.1 = ⌊(palmBlue x : ℝ) * mosaicTime m t⌋₊ by rw [st_eq hi]; rfl]
  simp [sourcePos, sgn, hy]

theorem red_value (hq : q.In c) (hon : OnRim c q a) (hoff : ∀ b, b <+: a → b ≠ a → OffRim c q b) {t u} (hi : (reqs c)[q.source.1]? = some (.central t u)) (hy : q.source.2.2 = 1) (hx : c.Realized x P m) :
    innerBefore (centralPanel x) (st x P m (reqs c) q.source.1) + (wit c q x P m).1.2 < (rim x a).length ∧
      rimPos x a (slot c q x P m) = (((rim x a).length - (innerBefore (centralPanel x) (st x P m (reqs c) q.source.1) + (wit c q x P m).1.2)) % (rim x a).length : ℕ) := by
  obtain ⟨pair, hp⟩ := cut_on hon hx
  obtain ⟨h1, h2, -, h3, -⟩ := P1648.central_read (P := P) hi ((adm_of hx.1).valid _ _ hi) (pair := pair) hp
  have h4 := (row_slot hq hx).1
  rw [show q.source = (q.source.1, true, 1) from Prod.ext rfl (Prod.ext (row_slot hq hx).2.2.1 hy)] at h4
  erw [h3] at h4
  have hlen : pair.2.boundary.length = palmRed x := by rw [P656.boundary_length, (P874.central_split x hp).2.2.1]
  have hb : innerBefore (centralPanel x) (palmBlue x) = palmRed x := (P1646.Gap5_of.1 x pair hp).2 (by omega)
  have hw : innerBefore (centralPanel x) ⌊(palmBlue x : ℝ) * mosaicTime m u⌋₊ ≤ palmRed x := hb ▸ P1648.inner_mono _ h2
  obtain ⟨h5, h6⟩ := arc_entry h4 fun r _ h => by rw [hlen]; exact Nat.mod_lt _ (by omega)
  have hr : slot c q x P m ∈ rim x [0] := by rw [(root_caller hp).2]; exact List.mem_of_getElem? h6
  obtain rfl := first_red hr (hon x P m hx) fun a' h7 h8 => hoff a' h7 h8 x P m hx
  rw [(root_caller hp).2, hlen, show st x P m (reqs c) q.source.1 = ⌊(palmBlue x : ℝ) * mosaicTime m t⌋₊ by rw [st_eq hi]; rfl]
  exact ⟨h5.trans_le hw, rimPos_eq ⟨freshCaller x.2.1 pair.2 true, by simp [mosaicCaller, hp, descendMosaicCaller], h6⟩⟩

/-- **Slots of the central ring**, both codes. -/
theorem central_twin (K : Kin c c') (hL2 : Lifts2 c c') (led : Ledger2 c c') (hq : q.In c) (M : Mate c c' a a') (ha : a <+: q.address c) (hon : OnRim c q a) (hoff : ∀ b, b <+: a → b ≠ a → OffRim c q b)
    {t u} (hi : (reqs c)[q.source.1]? = some (.central t u)) :
    TwinOn c c' (fun x P m => rimPos x a (slot c q x P m) - sourcePos c q x P m) fun x P m => rimPos x a' (slot c' q x P m) - sourcePos c' q x P m := by
  obtain ⟨x0, P0, m0, h0⟩ := K.real
  obtain ⟨r', hi', hsr, -⟩ := form_get K.form hi
  cases r' <;> first | exact hsr.elim | skip
  have hon' := on_mate K hL2 hq M ha hon
  have hoff' := before_mate K hL2 hq M ha hoff
  have hq' := K.row_in hq
  obtain ⟨S, hSc, p1, p2⟩ := central_place2 K (mem_centrals.2 ⟨_, _, hi⟩)
  have get : ∀ j ∈ S, ∃ r r', (reqs c)[j]? = some r ∧ (reqs c')[j]? = some r' ∧ r.isChunk = true := fun j hj => by
    obtain ⟨r, h1, h2⟩ := hSc j hj
    obtain ⟨r', h3, -⟩ := form_get K.form h1
    exact ⟨r, r', h1, h3, h2⟩
  rcases (row_slot hq h0).2.2.2.1 with hy | hy
  · refine (TwinOn.sum S (fun j x P m => outerAt x P m (reqs c) j) (fun j x P m => outerAt x P m (reqs c') j) fun j hj => ?_).congr (fun x P m hx => ?_) fun x P m hx => ?_
    · obtain ⟨r, r', h1, h2, h3⟩ := get j hj; exact tw_outer K.form h1 h2 h3
    · rw [blue_value hq hoff hi hy hx (cut_on hon hx)]; exact (p1 x P m hx (cut_on hon hx)).1
    · rw [blue_value hq' hoff' hi' hy hx (cut_on hon' hx)]; exact (p2 x P m hx (cut_on hon' hx)).1
  · refine (wrap2 K (D := fun x P m => (wit c q x P m).1.2) (D' := fun x P m => (wit c' q x P m).1.2) (R := fun x P m => rimPos x a (slot c q x P m)) (R' := fun x P m => rimPos x a' (slot c' q x P m))
      (led.perimeter a a' M) (TwinOn.sum S (fun j x P m => innerAt x P m (reqs c) j) (fun j x P m => innerAt x P m (reqs c') j) fun j hj => ?_) (fun x P m hx => ?_) (fun x P m hx => ?_)
      (fun x P m x' P' m' hx hx' => sum_zero2 K hx hx' (cut_on hon hx) (cut_on hon' hx') hSc) (first_const2 hL2 hq)).congr (fun x P m hx => ?_) fun x P m hx => ?_
    · obtain ⟨r, r', h1, h2, h3⟩ := get j hj; exact tw_inner K.form h1 h2 h3
    · obtain ⟨h1, h2⟩ := red_value hq hon hoff hi hy hx
      exact ⟨_, _, _, rfl, (p1 x P m hx (cut_on hon hx)).2.symm, rfl, h1, h2⟩
    · obtain ⟨h1, h2⟩ := red_value hq' hon' hoff' hi' hy hx
      exact ⟨_, _, _, rfl, (p2 x P m hx (cut_on hon' hx)).2.symm, rfl, h1, h2⟩
    · simp [sourcePos, sgn, hy]
    · simp [sourcePos, sgn, hy]

/-! ### Inner sides -/

/-- **One realization**: the rim of the disk behind a ring is read backwards from the slice. -/
theorem inner_value (hq : q.In c) (ha : a <+: q.address c) (hon : OnRim c q a) (hoff : ∀ b, b <+: a → b ≠ a → OffRim c q b) (hi : (reqs c)[q.source.1]? = some r) (hr : isRing r = true) (hy : q.source.2.2 = 1)
    (hx : c.Realized x P m) : ∃ (e : PeelEvent (ST1.representative x.2.1.1.1)) (s : F14.Side) (runs : List ℕ), (mosaicTrace x r.address)[firstAt x P m (reqs c) q.source.1]? = some e ∧ e.step = .face s runs ∧
      ∃ u : ℕ, ((u : ℤ) = if s = .left then ((runs.take (st x P m (reqs c) q.source.1)).sum : ℤ) else (runs.sum : ℤ) - (runs.take (sp x P m (reqs c) q.source.1)).sum) ∧
        u + (wit c q x P m).1.2 < (rim x a).length ∧ rimPos x a (slot c q x P m) = (((rim x a).length - (u + (wit c q x P m).1.2)) % (rim x a).length : ℕ) := by
  have hju := (ring_jump hr).1
  have hnc : ¬ IsCentral r := by rintro ⟨t, u, rfl⟩; cases hr
  have A : Adm x P (reqs c) m := adm_of hx.1
  have hv := A.valid _ _ hi
  obtain ⟨z, e, s, runs, h1, h2, h3, h4, h5, -, h7, -⟩ := P1648.face_read hi hr hv
  have hf : firstAt x P m (reqs c) q.source.1 = requestStep x P (mosaicRequests c.key.requests) m r.address (.beforeJump q.source.1) := by
    have h9 : designatedStep x P (mosaicRequests c.key.requests) m r.address q.source.1 = _ := (jump_step hi hju hv).1
    simp only [requestStep, h9, Option.getD_some]
  have hz := h1.1
  have he := h1.2
  rw [← hf] at hz he
  obtain ⟨c1, hc1⟩ := (alive_of he).1
  obtain ⟨z', hz', hpe, -, -, -⟩ := step_data hc1 he
  cases hz.symm.trans hz'
  obtain ⟨o1, o2⟩ := P1514.ring_outer hr hv (by rw [← firstAt_eq hi]; exact he) h3
  have hF := ((P1645.step_lengths hz he).2 s runs h3).2.2
  have hR : e.child.boundary.length = runs.sum := by rw [P656.boundary_length, (child_size he).2 s runs h3]
  have i1 : innerBefore (facePanel x.2.1 z e) ⌊(runs.length : ℝ) * (CriticalFK.P1514.cuts m r).1⌋₊ = (runs.take (st x P m (reqs c) q.source.1)).sum := by
    rw [P1681.inner_face h3 hF (by omega), st_eq hi]; erw [o1]
  have i2 : innerBefore (facePanel x.2.1 z e) ⌊(runs.length : ℝ) * (CriticalFK.P1514.cuts m r).2⌋₊ = (runs.take (sp x P m (reqs c) q.source.1)).sum := by
    rw [P1681.inner_face h3 hF h5, sp_eq hi]; erw [o2]
  have hsum : ∀ o, (runs.take o).sum ≤ runs.sum := fun o => by
    conv_rhs => rw [← List.take_append_drop o runs, List.sum_append]
    omega
  have h8 := (row_slot hq hx).1
  rw [show q.source = (q.source.1, true, 1) from Prod.ext rfl (Prod.ext (row_slot hq hx).2.2.1 hy)] at h8
  rw [h7, i1, i2] at h8
  have w1 := hsum (sp x P m (reqs c) q.source.1)
  have w2 := hsum (st x P m (reqs c) q.source.1)
  obtain ⟨h9, h10⟩ := arc_entry h8 fun o g1 g2 => by
    rw [hR]; exact Nat.mod_lt _ (by split_ifs at g2 <;> omega)
  have hm : slot c q x P m ∈ e.child.boundary := List.mem_of_getElem? h10
  have hsl : ∃ s', Under (child r.address s') a := by
    obtain ⟨d, h11, h12⟩ := P1647.slot_of hm
    obtain ⟨z2, e2, g1, -, g2, -⟩ := child_at hc1 he h11
    cases hz.symm.trans g1
    exact strictly A ⟨r, List.mem_of_getElem? hi, hnc, .refl⟩ (occurs_consumer hq hx) ha hz g2 h12
      (P961.face_child_new hpe (oldBoundary_of_subset hpe.1.1 fun t ht => ht) h3 _ hm) (hon x P m hx)
  obtain ⟨s', hs'⟩ := hsl
  obtain ⟨d, hd, hde⟩ := child_of_ring he hm (hon x P m hx) (fun a' h h' => hoff a' h h' x P m hx) hs'
  have hrim : rim x a = e.child.boundary := by rw [rim_eq hd, hde]
  refine ⟨e, s, runs, he, h3, if s = .left then (runs.take (st x P m (reqs c) q.source.1)).sum
    else runs.sum - (runs.take (sp x P m (reqs c) q.source.1)).sum, ?_, ?_, ?_⟩
  · split_ifs with hs
    · rfl
    · rw [Nat.cast_sub w1]
  · rw [hrim, hR]
    refine h9.trans_le ?_
    split_ifs <;> omega
  · rw [hrim, hR]
    exact rimPos_eq ⟨d, hd, by rw [hde]; exact h10⟩

/-- **Slots of inner sides of slices**, both codes. -/
theorem inner_twin (K : Kin c c') (hL2 : Lifts2 c c') (led : Ledger2 c c') (hq : q.In c) (M : Mate c c' a a') (ha : a <+: q.address c) (hon : OnRim c q a) (hoff : ∀ b, b <+: a → b ≠ a → OffRim c q b)
    (hi : (reqs c)[q.source.1]? = some r) (hr : isRing r = true) (hy : q.source.2.2 = 1) :
    TwinOn c c' (fun x P m => rimPos x a (slot c q x P m) - sourcePos c q x P m) fun x P m => rimPos x a' (slot c' q x P m) - sourcePos c' q x P m := by
  obtain ⟨x0, P0, m0, h0⟩ := K.real
  obtain ⟨r', hi', hsr, -⟩ := form_get K.form hi
  have hr' : isRing r' = true := ring_same hsr hr
  have hju := (ring_jump hr).1
  have hju' := (ring_jump hr').1
  have hon' := on_mate K hL2 hq M ha hon
  have hoff' := before_mate K hL2 hq M ha hoff
  have ha' := (prefix_iff K.form (K.adr (consumer_lt hq h0)) M).1 ha
  have hq' := K.row_in hq
  obtain ⟨S, S', hSc, hSc', p1, p2⟩ := ring_place2 K (mate_address K.form hi hi') (mem_rings.2 ⟨r, hi, hr, rfl⟩)
  have V := fun x P m (hx : c.Realized x P m) => inner_value hq ha hon hoff hi hr hy hx
  have V' := fun x P m (hx : c'.Realized x P m) => inner_value hq' ha' hon' hoff' hi' hr' hy hx
  obtain ⟨e0, s0, runs0, he0, hs0, -⟩ := V x0 P0 m0 h0
  let W : Finset ℕ := if s0 = .left then S else S'
  have hW : ∀ i ∈ W, ∃ r, (reqs c)[i]? = some r ∧ r.isChunk = true := by
    intro i h; simp only [W] at h; split_ifs at h
    · exact hSc i h
    · exact hSc' i h
  refine (wrap2 K (D := fun x P m => (wit c q x P m).1.2) (D' := fun x P m => (wit c' q x P m).1.2) (R := fun x P m => rimPos x a (slot c q x P m)) (R' := fun x P m => rimPos x a' (slot c' q x P m))
    (led.perimeter a a' M) (TwinOn.sum W (fun j x P m => innerAt x P m (reqs c) j) (fun j x P m => innerAt x P m (reqs c') j) fun j hj => ?_) (fun x P m hx => ?_) (fun x P m hx => ?_)
    (fun x P m x' P' m' hx hx' => sum_zero2 K hx hx' (cut_on hon hx) (cut_on hon' hx') hW) (first_const2 hL2 hq)).congr (fun x P m hx => ?_) fun x P m hx => ?_
  · obtain ⟨r, h1, h3⟩ := hW j hj
    obtain ⟨r', h2, -⟩ := form_get K.form h1
    exact tw_inner K.form h1 h2 h3
  · obtain ⟨e, s, runs, he, hs, u, h1, h2, h3⟩ := V x P m hx
    have hss := P1804.side_same K.steady hx h0 hi hju he he0
    rw [hs, hs0] at hss
    obtain rfl : s = s0 := hss
    obtain ⟨-, k1, k2⟩ := p1 x P m hx e s runs he hs
    refine ⟨_, u, _, rfl, ?_, rfl, h2, h3⟩
    rw [h1, k1, k2]; simp only [W]; split_ifs <;> rfl
  · obtain ⟨e, s, runs, he, hs, u, h1, h2, h3⟩ := V' x P m hx
    have hss := side_two (K.walk _ _ _ _ _ _ h0 hx) h0 hx hi hi' hju hju' he0 he
    rw [hs, hs0] at hss
    obtain rfl : s0 = s := hss
    obtain ⟨-, k1, k2⟩ := p2 x P m hx e s0 runs he hs
    refine ⟨_, u, _, rfl, ?_, rfl, h2, h3⟩
    rw [h1, k1, k2]; simp only [W]; split_ifs <;> rfl
  · simp [sourcePos, sgn, hy]
  · simp [sourcePos, sgn, hy]

/-- **From the source to the first rim**, both codes. -/
theorem sourceStep : SourceStep := by
  intro c c' K hL hL' hL2 led q hq a a' M ha hon hoff
  obtain ⟨x0, P0, m0, h0⟩ := K.real
  obtain ⟨r, hi⟩ := P1804.source_req hq h0
  obtain ⟨h1, -, ho, hy, -⟩ := row_slot hq h0
  have hpl := K.normal.form.plain r (List.mem_of_getElem? hi)
  have none : (readMosaicPiece x0 P0 (reqs c) m0 q.source.1 r).outputs = [] → False := fun h => by
    rw [show q.source = (q.source.1, true, q.source.2.2) from Prod.ext rfl (Prod.ext ho rfl), P1648.port_read hi, ite_eq_left rfl] at h1
    erw [h] at h1
    simp at h1
  cases r with
  | fresh b => exact ((hpl b).1 rfl).elim
  | face b κ => exact ((hpl b).2 κ rfl).elim
  | bridge b ε => exact (none (by unfold MosaicPiece.outputs; rw [request_eq])).elim
  | terminal b t => exact (none (by unfold MosaicPiece.outputs; rw [request_eq])).elim
  | central t u => exact central_twin K hL2 led hq M ha hon hoff hi
  | sweep n t u => exact sweep_twin K hL2 led hq M ha hon hoff hi
  | chunk n κ t u =>
    rcases hy with hy | hy
    · exact outer_twin K hL2 led hq M ha hon hoff hi rfl hy
    · exact inner_twin K hL2 led hq M ha hon hoff hi rfl hy

end CriticalFK.P2070
#print axioms CriticalFK.P2070.sourceStep
