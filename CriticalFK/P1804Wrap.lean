import CriticalFK.P1804Kept

/-! P1804: the slots on the central ring and on the inner side of a ring slice. The rim is read backwards there, `(l - i) mod l`; the wrap at index 0
happens in all realizations or in none (`wrap`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1804
open I01 S08 S03 P799 P873 P872 P1649 P1514
open P866 hiding sideLen
open P865 hiding reqs
open P965 (arc innerBefore)

variable {x : PalmSample} {P : ℝ} {m : MosaicMarks} {n a : S12.Address} {c : FiniteChartCode}

/-- An entry of an arc of a rim. -/
theorem arc_entry {B : List ℕ} {f : ℕ → ℕ} {u w v δ : ℕ} (h : (v, δ) ∈ (arc B f u w).zipIdx) (hf : ∀ r, u ≤ r → r < w → f r < B.length) :
    u + δ < w ∧ B[f (u + δ)]? = some v := by
  rw [List.mem_zipIdx_iff_getElem?] at h
  dsimp only at h
  unfold arc at h
  rw [List.getElem?_map] at h
  obtain ⟨r, hr, h⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨g1, g2⟩ := List.getElem?_eq_some_iff.1 hr
  rw [List.length_range'] at g1
  rw [List.getElem_range', one_mul] at g2
  subst g2
  have h1 : u + δ < w := by omega
  have h2 := hf (u + δ) (by omega) h1
  rw [List.getElem?_eq_getElem h2] at h ⊢
  exact ⟨h1, congrArg some h⟩

/-- The backward reading of a rim, with the wrap at index 0. -/
theorem wrap {L U D R : Obs} (hL : AffineOn c L) (hU : AffineOn c U)
    (h : ∀ x P m, c.Realized x P m → ∃ l u δ : ℕ, L x P m = l ∧ U x P m = u ∧ D x P m = δ ∧ u + δ < l ∧ R x P m = ((l - (u + δ)) % l : ℕ))
    (h0 : ∀ x P m x' P' m', c.Realized x P m → c.Realized x' P' m' → (U x P m = 0 ↔ U x' P' m' = 0))
    (h1 : ∀ x P m x' P' m', c.Realized x P m → c.Realized x' P' m' → (D x P m = 0 ↔ D x' P' m' = 0)) :
    AffineOn c fun x P m => R x P m + D x P m := by
  by_cases hex : ∃ x P m, c.Realized x P m
  swap
  · exact .empty (fun x P m h => hex ⟨x, P, m, h⟩) _
  obtain ⟨x0, P0, m0, hx0⟩ := hex
  by_cases hz : U x0 P0 m0 = 0 ∧ D x0 P0 m0 = 0
  · refine (AffineOn.const 0).congr fun x P m hx => ?_
    obtain ⟨l, u, δ, h2, h3, h4, h5, h6⟩ := h x P m hx
    have h7 := (h0 _ _ _ _ _ _ hx0 hx).1 hz.1
    have h8 := (h1 _ _ _ _ _ _ hx0 hx).1 hz.2
    have hu : u = 0 := by omega
    have hd : δ = 0 := by omega
    subst hu hd
    rw [h6, h4]; simp
  · refine (hL.sub hU).congr fun x P m hx => ?_
    obtain ⟨l, u, δ, h2, h3, h4, h5, h6⟩ := h x P m hx
    have h7 := h0 _ _ _ _ _ _ hx0 hx
    have h8 := h1 _ _ _ _ _ _ hx0 hx
    have hud : u + δ ≠ 0 := fun h9 => hz ⟨h7.2 (by omega), h8.2 (by omega)⟩
    rw [Nat.mod_eq_of_lt (by omega)] at h6
    rw [h6, h2, h3, h4]
    push_cast [Nat.cast_sub h5.le]
    ring

theorem first_const (hF : Lifts c) {q : Row} (hq : q.In c) : ∀ x P m x' P' m', c.Realized x P m → c.Realized x' P' m' →
    (((wit c q x P m).1.2 : ℤ) = 0 ↔ ((wit c q x' P' m').1.2 : ℤ) = 0) := fun x P m x' P' m' hx hx' => by
  exact_mod_cast (hF q hq x P m x' P' m' hx hx').first

theorem known_of {q : Row} (hq : q.In c) (hx : c.Realized x P m) (ha : a <+: q.address c) : Known c a := by
  obtain ⟨r, h, -, h2⟩ := consumer_req hq hx
  exact ⟨r, List.mem_of_getElem? h, h2 ▸ ha⟩

theorem occurs_consumer {q : Row} (hq : q.In c) (hx : c.Realized x P m) : Occurs (reqs c) (q.address c) := by
  obtain ⟨r, h, h1, h2⟩ := consumer_req hq hx
  exact ⟨r, List.mem_of_getElem? h, h1, h2 ▸ .refl⟩

theorem occurs_of {q : Row} (hq : q.In c) (hx : c.Realized x P m) (ha : a <+: q.address c) (h0 : a ≠ []) : Occurs (reqs c) a :=
  (occurs_consumer hq hx).up (under_of_prefix ha h0)

theorem root_caller {pair} (hp : embeddedCut (markedLoop x) = some pair) :
    rim x [] = pair.1.boundary ∧ rim x [0] = pair.2.boundary :=
  ⟨rim_eq (d := freshCaller x.2.1 pair.1 true) (by simp [mosaicCaller, hp]),
    rim_eq (d := freshCaller x.2.1 pair.2 true) (by simp [mosaicCaller, hp, descendMosaicCaller])⟩

/-- **A slot of the central ring.** -/
theorem gap_central (hS : Steady c) (hF : Lifts c) (hL : Ledger c) {q : Row} (hq : q.In c) (ha : a <+: q.address c) (hon : OnRim c q a)
    (hoff : ∀ a', a' <+: a → a' ≠ a → OffRim c q a') {t u} (hi : (reqs c)[q.source.1]? = some (.central t u)) :
    AffineOn c fun x P m => rimPos x a (slot c q x P m) - sourcePos c q x P m := by
  by_cases hex : ∃ x P m, c.Realized x P m
  swap
  · exact .empty (fun x P m h => hex ⟨x, P, m, h⟩) _
  obtain ⟨x0, P0, m0, hx0⟩ := hex
  have cut : ∀ {x P m}, c.Realized x P m → ∃ pair, embeddedCut (markedLoop x) = some pair := fun hx =>
    let ⟨_, hd, _⟩ := caller_of_rim (hon _ _ _ hx); cut_of hd
  obtain ⟨S, hSc, hpl⟩ := central_place hS (mem_centrals.2 ⟨t, u, hi⟩) hx0
  have cr := fun x P m (hx : c.Realized x P m) pair hp => P1648.central_read (P := P) hi ((adm_of hx.1).valid _ _ hi) (pair := pair) hp
  have lo : ∀ x P m, st x P m (reqs c) q.source.1 = ⌊(palmBlue x : ℝ) * mosaicTime m t⌋₊ := fun x P m => by rw [st_eq hi]; rfl
  obtain ⟨-, -, -, hy, -⟩ := row_slot hq hx0
  have rs := fun x P m (hx : c.Realized x P m) => (row_slot hq hx).1
  obtain ⟨⟨i, o, y⟩, tt, rv, br⟩ := q
  have ho : o = true := (row_slot hq hx0).2.2.1
  subst ho
  dsimp only at hy hi rs hpl cr lo ⊢
  rcases hy with rfl | rfl
  · -- the blue root
    refine (AffineOn.sum S (fun j x P m => outerAt x P m (reqs c) j) fun j hj => ?_).congr fun x P m hx => ?_
    · obtain ⟨r, h1, h2⟩ := hSc j hj; exact aff_outer h1 h2
    obtain ⟨pair, hp⟩ := cut hx
    obtain ⟨h1, h2, h3, -⟩ := cr x P m hx pair hp
    have h4 := rs x P m hx
    erw [h3] at h4
    have hlen : pair.1.boundary.length = palmBlue x := by rw [P656.boundary_length, (P874.central_split x hp).2.1]
    obtain ⟨h5, h6⟩ := arc_entry h4 fun r _ h => by rw [hlen]; exact h.trans_le h2
    have hr := (root_caller hp).1 ▸ List.mem_of_getElem? h6
    obtain rfl := first_blue hr fun a' h7 h8 => hoff a' h7 h8 x P m hx
    have h7 : Rim x [] (⌊(palmBlue x : ℝ) * mosaicTime m t⌋₊ + _) _ := ⟨freshCaller x.2.1 pair.1 true, by simp [mosaicCaller, hp], h6⟩
    rw [rimPos_eq h7, ← (hpl x P m hx ⟨pair, hp⟩).1, lo]
    simp [sourcePos, sgn]
  · -- the red root, read backwards
    have key : ∀ x P m, c.Realized x P m → ∀ pair, embeddedCut (markedLoop x) = some pair → a = [0] ∧
        innerBefore (centralPanel x) (st x P m (reqs c) i) + (wit c ⟨(i, true, 1), tt, rv, br⟩ x P m).1.2 < palmRed x ∧
        rimPos x a (slot c ⟨(i, true, 1), tt, rv, br⟩ x P m) = ((palmRed x - (innerBefore (centralPanel x) (st x P m (reqs c) i) +
          (wit c ⟨(i, true, 1), tt, rv, br⟩ x P m).1.2)) % palmRed x : ℕ) ∧ (rim x a).length = palmRed x := by
      intro x P m hx pair hp
      obtain ⟨h1, h2, -, h3, -⟩ := cr x P m hx pair hp
      have h4 := rs x P m hx
      erw [h3] at h4
      have hlen : pair.2.boundary.length = palmRed x := by rw [P656.boundary_length, (P874.central_split x hp).2.2.1]
      have hb : innerBefore (centralPanel x) (palmBlue x) = palmRed x := (P1646.Gap5_of.1 x pair hp).2 (by omega)
      have hw : innerBefore (centralPanel x) ⌊(palmBlue x : ℝ) * mosaicTime m u⌋₊ ≤ palmRed x := hb ▸ P1648.inner_mono _ h2
      obtain ⟨h5, h6⟩ := arc_entry h4 fun r _ h => by rw [hlen]; exact Nat.mod_lt _ (by omega)
      have hr : slot c ⟨(i, true, 1), tt, rv, br⟩ x P m ∈ rim x [0] := by rw [(root_caller hp).2]; exact List.mem_of_getElem? h6
      obtain rfl := first_red hr (hon x P m hx) fun a' h7 h8 => hoff a' h7 h8 x P m hx
      rw [lo]
      exact ⟨rfl, h5.trans_le hw, rimPos_eq ⟨freshCaller x.2.1 pair.2 true, by simp [mosaicCaller, hp, descendMosaicCaller], h6⟩,
        by rw [(root_caller hp).2, hlen]⟩
    refine (wrap (D := fun x P m => (wit c ⟨(i, true, 1), tt, rv, br⟩ x P m).1.2) (R := fun x P m => rimPos x a (slot c ⟨(i, true, 1), tt, rv, br⟩ x P m))
      (hL.perimeter a (known_of hq hx0 ha))
      (AffineOn.sum S (fun j x P m => innerAt x P m (reqs c) j) fun j hj => ?_) (fun x P m hx => ?_) (fun x P m x' P' m' hx hx' => ?_)
      (first_const hF hq)).congr fun x P m hx => ?_
    · obtain ⟨r, h1, h2⟩ := hSc j hj; exact aff_inner h1 h2
    · obtain ⟨pair, hp⟩ := cut hx
      obtain ⟨-, h1, h2, h3⟩ := key x P m hx pair hp
      exact ⟨_, _, _, congrArg _ h3, (hpl x P m hx ⟨pair, hp⟩).2.symm, rfl, h1, h2⟩
    · exact sum_zero hx hx' (cut hx) (cut hx') hSc
    · simp [sourcePos, sgn]

/-- **A slot on the inner side of a slice of a ring.** -/
theorem gap_inner (hS : Steady c) (hF : Lifts c) (hL : Ledger c) {q : Row} (hq : q.In c) (ha : a <+: q.address c) (hon : OnRim c q a)
    (hoff : ∀ a', a' <+: a → a' ≠ a → OffRim c q a') {r} (hi : (reqs c)[q.source.1]? = some r) (hr : isRing r = true) (hy : q.source.2.2 = 1) :
    AffineOn c fun x P m => rimPos x a (slot c q x P m) - sourcePos c q x P m := by
  by_cases hex : ∃ x P m, c.Realized x P m
  swap
  · exact .empty (fun x P m h => hex ⟨x, P, m, h⟩) _
  obtain ⟨x0, P0, m0, hx0⟩ := hex
  have cut : ∀ {x P m}, c.Realized x P m → ∃ pair, embeddedCut (markedLoop x) = some pair := fun hx =>
    let ⟨_, hd, _⟩ := caller_of_rim (hon _ _ _ hx); cut_of hd
  obtain ⟨S, S', hSc, hSc', hpl⟩ := ring_place hS (mem_rings.2 ⟨r, hi, hr, rfl⟩) hx0
  have hju := (ring_jump hr).1
  have hnc : ¬ IsCentral r := by rintro ⟨t, u, rfl⟩; cases hr
  -- one realization
  have key : ∀ x P m, c.Realized x P m → ∃ e s runs, (mosaicTrace x r.address)[firstAt x P m (reqs c) q.source.1]? = some e ∧ e.step = .face s runs ∧
      ∃ u : ℕ, ((u : ℤ) = if s = .left then ∑ j ∈ S, innerAt x P m (reqs c) j else ∑ j ∈ S', innerAt x P m (reqs c) j) ∧
        u + (wit c q x P m).1.2 < (rim x a).length ∧
        rimPos x a (slot c q x P m) = (((rim x a).length - (u + (wit c q x P m).1.2)) % (rim x a).length : ℕ) := by
    intro x P m hx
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
    have i1 : innerBefore (facePanel x.2.1 z e) ⌊(runs.length : ℝ) * (cuts m r).1⌋₊ = (runs.take (st x P m (reqs c) q.source.1)).sum := by
      rw [P1681.inner_face h3 hF (by omega), st_eq hi]; erw [o1]
    have i2 : innerBefore (facePanel x.2.1 z e) ⌊(runs.length : ℝ) * (cuts m r).2⌋₊ = (runs.take (sp x P m (reqs c) q.source.1)).sum := by
      rw [P1681.inner_face h3 hF h5, sp_eq hi]; erw [o2]
    have hsum : ∀ o, (runs.take o).sum ≤ runs.sum := fun o => by
      conv_rhs => rw [← List.take_append_drop o runs, List.sum_append]
      omega
    have h8 := (row_slot hq hx).1
    rw [show q.source = (q.source.1, true, 1) from Prod.ext rfl (Prod.ext (row_slot hq hx).2.2.1 hy)] at h8
    rw [h7, i1, i2] at h8
    obtain ⟨-, p2, p3⟩ := hpl x P m hx e s runs he h3
    have w1 := hsum (sp x P m (reqs c) q.source.1)
    have w2 := hsum (st x P m (reqs c) q.source.1)
    obtain ⟨h9, h10⟩ := arc_entry h8 fun o g1 g2 => by
      rw [hR]; exact Nat.mod_lt _ (by split_ifs at g2 <;> omega)
    have hm : slot c q x P m ∈ e.child.boundary := List.mem_of_getElem? h10
    -- the disk behind the ring is the disk of `a`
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
      · rw [← p2]
      · rw [← p3, Nat.cast_sub w1]
    · rw [hrim, hR]
      refine h9.trans_le ?_
      split_ifs <;> omega
    · rw [hrim, hR]
      exact rimPos_eq ⟨d, hd, by rw [hde]; exact h10⟩
  -- the side is constant
  obtain ⟨e0, s0, runs0, he0, hs0, -⟩ := key x0 P0 m0 hx0
  have side : ∀ x P m, c.Realized x P m → ∀ (e : PeelEvent (ST1.representative x.2.1.1.1)) s runs,
      (mosaicTrace x r.address)[firstAt x P m (reqs c) q.source.1]? = some e → e.step = .face s runs → s = s0 := by
    intro x P m hx e s runs he hs
    have := side_same hS hx hx0 hi hju he he0
    rw [hs, hs0] at this; exact this
  let V : Finset ℕ := if s0 = .left then S else S'
  have hV : ∀ i ∈ V, ∃ r, (reqs c)[i]? = some r ∧ r.isChunk = true := by
    intro i h; simp only [V] at h; split_ifs at h
    · exact hSc i h
    · exact hSc' i h
  refine (wrap (D := fun x P m => (wit c q x P m).1.2) (R := fun x P m => rimPos x a (slot c q x P m))
    (hL.perimeter a (known_of hq hx0 ha))
    (AffineOn.sum V (fun j x P m => innerAt x P m (reqs c) j) fun j hj => ?_) (fun x P m hx => ?_) (fun x P m x' P' m' hx hx' => ?_)
    (first_const hF hq)).congr fun x P m hx => ?_
  · obtain ⟨r, h1, h2⟩ := hV j hj; exact aff_inner h1 h2
  · obtain ⟨e, s, runs, he, hs, u, h1, h2, h3⟩ := key x P m hx
    obtain rfl := side x P m hx e s runs he hs
    refine ⟨_, u, _, rfl, ?_, rfl, h2, h3⟩
    rw [h1]; simp only [V]; split_ifs <;> rfl
  · exact sum_zero hx hx' (cut hx) (cut hx') hV
  · simp [sourcePos, sgn, hy]

end CriticalFK.P1804
