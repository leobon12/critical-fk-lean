import CriticalFK.P1886

/-! P2070: `P1886.First` with a bound (`first_or2`): if the slot 0 of a source is read after one turn of the ring, all positions in this source are below the perimeter. The three constructions are those of P1886First,
P1886Kinds, P1886Inner (by P1886), with the bound kept. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2070
open I01 S08 S03 P799 P873 P872 P1649 P1514
open P865 hiding reqs
open P866 (rim rimPos sgn Steady reqs)
open P1886 (First Off MadeAt comm_data first_child turn inner_slot ring_child source_kinds made_sweep made_outer kept_place)
open P1801 (Comm Ports adr mem_comm)
open P965 (arc innerBefore rimLen sideLen)
open P1804 (strictly rim_eq dart_of_rim caller_of_rim prefix_of_under rimPos_eq st sp st_eq sp_eq)

variable {c : FiniteChartCode} {s t : BoundaryPort} {x : PalmSample} {P : ℝ} {m : MosaicMarks} {n a : S12.Address}

theorem first_made2 (hp : Ports s t) {n' : S12.Address} (hn' : Occurs (reqs c) n') {T σ₀ A} (B : MadeAt c s t n' T σ₀ A) : (∃ a0, First c s t a0 False) ∨ Off c s t := by
  have F : ∀ x P m, c.Realized x P m → ∀ y ∈ Comm c s t x P m, ((¬ ∃ s, Under (child n' s) (adr c t)) → ∀ a, a <+: adr c t → y.1.1 ∉ rim x a) ∧
      ∀ s, Under (child n' s) (adr c t) → ∀ a, a <+: child n' s → a ≠ child n' s → y.1.1 ∉ rim x a := by
    intro x P m hx y hy
    obtain ⟨H, ⟨l, z, h1, h4, h5⟩, ⟨w, h2, h6⟩, -⟩ := B x P m hx y hy
    obtain ⟨_, _, _, _, b1, _⟩ := comm_data hp hx hy
    obtain ⟨d, h7, h8⟩ := P1647.slot_of h6
    obtain ⟨c1, hc1⟩ := H.1
    exact first_child (adm_of hx.1) hn' b1 h1 ((state_anti hc1 h4 h1 h2).2 h7) h8 h5
  by_cases hs : ∃ s', Under (child n' s') (adr c t)
  swap
  · exact .inr fun x P m hx y hy => (F x P m hx y hy).1 hs
  obtain ⟨s', hs⟩ := hs
  refine .inl ⟨child n' s', prefix_of_under hs, fun x P m hx => ?_⟩
  by_cases hne : ∃ y, y ∈ Comm c s t x P m
  swap
  · exact ⟨0, fun y hy => (hne ⟨y, hy⟩).elim⟩
  obtain ⟨y0, hy0⟩ := hne
  obtain ⟨H, -⟩ := B x P m hx y0 hy0
  obtain ⟨K, hK⟩ := kept_place (s := s') H (T := T x P m) (σ₀ := σ₀ x P m) (A := A x P m)
  refine ⟨K, fun y hy => ?_⟩
  obtain ⟨-, -, h6, h7⟩ := B x P m hx y hy
  obtain ⟨_, _, _, _, b1, ⟨d, hd⟩, b3, _⟩ := comm_data hp hx hy
  have hr := P1793.rim_below H h6 hs hd b3
  refine ⟨hr, (F x P m hx y hy).2 _ hs, ?_⟩
  obtain ⟨d', hd', hsub⟩ := under_some hs hd
  obtain ⟨e, he, h3, -⟩ := child_rel H ⟨d', hd'⟩
  have hl : T x P m ≤ birthStep x n' s' := not_lt.1 fun h => (h3 _ (b3.imp fun _ h => ⟨hsub h.1, h.2⟩)).2 _ h h6
  rw [hK _ _ h6 hr hl h7]; simp

theorem first_central2 (hS : Steady c) (hp : Ports s t) {t' u'} (hi : (reqs c)[s.1]? = some (.central t' u')) : (∃ a0 Z, First c s t a0 Z ∧ (Z → ∀ x P m, c.Realized x P m → ∀ y ∈ Comm c s t x P m, (y.1.2 : ℤ) < rimLen x a0)) ∨ Off c s t := by
  by_cases hex : ∃ x P m, c.Realized x P m ∧ ∃ y, y ∈ Comm c s t x P m
  swap
  · exact .inr fun x P m hx y hy => (hex ⟨x, P, m, hx, y, hy⟩).elim
  obtain ⟨x0, P0, m0, hx0, y0, hy0⟩ := hex
  obtain ⟨S, hSc, hpl⟩ := P1804.central_place hS (mem_centrals.2 ⟨t', u', hi⟩) hx0
  have lo : ∀ x P m, st x P m (reqs c) s.1 = ⌊(palmBlue x : ℝ) * mosaicTime m t'⌋₊ := fun x P m => by rw [st_eq hi]; rfl
  rcases hp.source_kind with hk | hk
  · refine .inl ⟨[], False, ⟨List.nil_prefix, fun x P m hx => ⟨st x P m (reqs c) s.1, fun y hy => ?_⟩⟩, fun h => h.elim⟩
    obtain ⟨_, _, _, _, _, ⟨d, hd⟩, _, _, h9⟩ := comm_data hp hx hy
    obtain ⟨pair, hq⟩ := cut_of hd
    obtain ⟨h1, h2, h3, -⟩ := P1648.central_read (P := P) hi ((adm_of hx.1).valid _ _ hi) (pair := pair) hq
    rw [hk] at h9
    erw [h3] at h9
    have hlen : pair.1.boundary.length = palmBlue x := by rw [P656.boundary_length, (P874.central_split x hq).2.1]
    obtain ⟨h5, h6⟩ := P1804.arc_entry h9 fun r _ h => by rw [hlen]; exact h.trans_le h2
    have h7 : Rim x [] (⌊(palmBlue x : ℝ) * mosaicTime m t'⌋₊ + y.1.2) y.1.1 := ⟨freshCaller x.2.1 pair.1 true, by simp [mosaicCaller, hq], h6⟩
    refine ⟨P1804.rim_mem h7, fun a h h' => (h' (List.prefix_nil.1 h)).elim, ?_⟩
    rw [rimPos_eq h7, lo, hk]; simp [sgn]
  · have key : ∀ x P m, c.Realized x P m → ∀ y ∈ Comm c s t x P m, (∃ pair, embeddedCut (markedLoop x) = some pair) ∧ y.1.1 ∈ rim x [0] ∧ (y.1.2 : ℤ) < rimLen x [0] ∧
        rimPos x [0] y.1.1 = ((rimLen x [0] : ℤ) - innerBefore (centralPanel x) (st x P m (reqs c) s.1)) + -1 * y.1.2 -
          if (innerBefore (centralPanel x) (st x P m (reqs c) s.1) : ℤ) = 0 ∧ y.1.2 = 0 then rimLen x [0] else 0 := by
      intro x P m hx y hy
      obtain ⟨_, _, _, _, _, ⟨d, hd⟩, _, _, h9⟩ := comm_data hp hx hy
      obtain ⟨pair, hq⟩ := cut_of hd
      obtain ⟨h1, h2, -, h3, -⟩ := P1648.central_read (P := P) hi ((adm_of hx.1).valid _ _ hi) (pair := pair) hq
      rw [hk] at h9
      erw [h3] at h9
      have hlen : pair.2.boundary.length = palmRed x := by rw [P656.boundary_length, (P874.central_split x hq).2.2.1]
      have hb : innerBefore (centralPanel x) (palmBlue x) = palmRed x := (P1646.Gap5_of.1 x pair hq).2 (by omega)
      have hw : innerBefore (centralPanel x) ⌊(palmBlue x : ℝ) * mosaicTime m u'⌋₊ ≤ palmRed x := hb ▸ P1648.inner_mono _ h2
      obtain ⟨h5, h6⟩ := P1804.arc_entry h9 fun r _ h => by rw [hlen]; exact Nat.mod_lt _ (by omega)
      have h7 : Rim x [0] _ y.1.1 := ⟨freshCaller x.2.1 pair.2 true, by simp [mosaicCaller, hq, descendMosaicCaller], h6⟩
      have hl : (rimLen x [0] : ℤ) = palmRed x := by rw [← P1805.rim_length, (P1804.root_caller hq).2, hlen]
      refine ⟨⟨pair, hq⟩, P1804.rim_mem h7, ?_, ?_⟩
      · rw [hl]; have := h5.trans_le hw; exact_mod_cast (Nat.le_add_left _ _).trans_lt this
      rw [rimPos_eq h7, hl, lo]
      exact turn (h5.trans_le hw)
    have hn : [0] <+: adr c t := by
      obtain ⟨_, _, _, _, _, ⟨d, hd⟩, ⟨d1, k1, k2⟩, _⟩ := comm_data hp hx0 hy0
      rcases under_root (adr c t) with h | h
      · exact (Set.disjoint_left.1 (P1804.roots_disjoint hd) ((under_some h hd).choose_spec.2 k1) (dart_of_rim (key _ _ _ hx0 _ hy0).2.1 k2)).elim
      · exact prefix_of_under h
    refine .inl ⟨[0], ∑ j ∈ S, innerAt x0 P0 m0 (reqs c) j = 0, ⟨hn, fun x P m hx =>
      ⟨(rimLen x [0] : ℤ) - innerBefore (centralPanel x) (st x P m (reqs c) s.1), fun y hy => ?_⟩⟩, fun _ x P m hx y hy => (key x P m hx y hy).2.2.1⟩
    obtain ⟨hcut, h1, -, h2⟩ := key x P m hx y hy
    refine ⟨h1, fun a h h' h3 => ?_, ?_⟩
    · obtain rfl : a = [] := by
        have h4 := h.length_le
        by_contra h5
        have h6 := List.length_pos_iff.2 h5
        exact h' (h.eq_of_length (by simp only [List.length_cons, List.length_nil] at *; omega))
      obtain ⟨_, _, _, _, _, ⟨d, hd⟩, ⟨d1, k1, k2⟩, _⟩ := comm_data hp hx hy
      exact Set.disjoint_left.1 (P1804.roots_disjoint hd) (dart_of_rim h3 k2) (dart_of_rim h1 k2)
    · rw [h2, hk]
      have e : (innerBefore (centralPanel x) (st x P m (reqs c) s.1) : ℤ) = 0 ↔ ∑ j ∈ S, innerAt x0 P0 m0 (reqs c) j = 0 := by
        rw [(hpl x P m hx hcut).2]
        exact P1804.sum_zero hx hx0 hcut (key _ _ _ hx0 _ hy0).1 hSc
      simp only [e]; simp [sgn]

theorem first_inner2 (hS : Steady c) (hp : Ports s t) {r} (hi : (reqs c)[s.1]? = some r) (hr : isRing r = true) (hk : s.2.2 = 1) :
    (∃ a0 Z, First c s t a0 Z ∧ (Z → ∀ x P m, c.Realized x P m → ∀ y ∈ Comm c s t x P m, (y.1.2 : ℤ) < rimLen x a0)) ∨ Off c s t := by
  by_cases hex : ∃ x P m, c.Realized x P m ∧ ∃ y, y ∈ Comm c s t x P m
  swap
  · exact .inr fun x P m hx y hy => (hex ⟨x, P, m, hx, y, hy⟩).elim
  obtain ⟨x0, P0, m0, hx0, y0, hy0⟩ := hex
  have hju := (ring_jump hr).1
  have hn' : Occurs (reqs c) r.address := ⟨_, List.mem_of_getElem? hi, (by rintro ⟨_, _, rfl⟩; cases hr), .refl⟩
  have B := fun x P m (hx : c.Realized x P m) y (hy : y ∈ Comm c s t x P m) =>
    let ⟨_, _, _, _, _, _, _, _, h9⟩ := comm_data hp hx hy
    inner_slot hx hi hr (hk ▸ h9)
  have F : ∀ x P m, c.Realized x P m → ∀ y ∈ Comm c s t x P m, ((¬ ∃ s, Under (child r.address s) (adr c t)) → ∀ a, a <+: adr c t → y.1.1 ∉ rim x a) ∧
      ∀ s, Under (child r.address s) (adr c t) → ∀ a, a <+: child r.address s → a ≠ child r.address s → y.1.1 ∉ rim x a := by
    intro x P m hx y hy
    obtain ⟨z, e, side, runs, h1, -, -, -, h5, ⟨d, h7, h8⟩, -⟩ := B x P m hx y hy
    obtain ⟨_, _, _, _, b1, _⟩ := comm_data hp hx hy
    exact first_child (adm_of hx.1) hn' b1 h1 h7 h8 h5
  by_cases hs : ∃ s', Under (child r.address s') (adr c t)
  swap
  · exact .inr fun x P m hx y hy => (F x P m hx y hy).1 hs
  obtain ⟨s', hs⟩ := hs
  obtain ⟨S, S', hSc, hSc', hpl⟩ := P1804.ring_place hS (mem_rings.2 ⟨r, hi, hr, rfl⟩) hx0
  obtain ⟨z0, e0, s0, runs0, -, he0, hs0, -⟩ := B x0 P0 m0 hx0 y0 hy0
  let V : Finset ℕ := if s0 = .left then S else S'
  have hV : ∀ i ∈ V, ∃ r, (reqs c)[i]? = some r ∧ r.isChunk = true := by
    intro i h; simp only [V] at h; split_ifs at h
    · exact hSc i h
    · exact hSc' i h
  have cut : ∀ x P m, c.Realized x P m → ∀ y ∈ Comm c s t x P m, ∃ pair, embeddedCut (markedLoop x) = some pair := fun x P m hx y hy =>
    let ⟨_, _, _, _, _, ⟨_, hd⟩, _⟩ := comm_data hp hx hy; cut_of hd
  refine .inl ⟨child r.address s', ∑ j ∈ V, innerAt x0 P0 m0 (reqs c) j = 0, ⟨prefix_of_under hs, fun x P m hx =>
    ⟨(rimLen x (child r.address s') : ℤ) - ∑ j ∈ V, innerAt x P m (reqs c) j, fun y hy => ?_⟩⟩, fun _ x P m hx y hy => ?_⟩
  swap
  · obtain ⟨z, e, side, runs, h1, he, h3, h4, h5, -, u, h6, h7, h8⟩ := B x P m hx y hy
    obtain ⟨_, _, _, _, b1, b2, b3, _⟩ := comm_data hp hx hy
    obtain ⟨d, hd, hde⟩ := ring_child he h4 hs b2 b3
    rw [← P1805.rim_length, rim_eq hd, hde]; omega
  obtain ⟨z, e, side, runs, h1, he, h3, h4, h5, -, u, h6, h7, h8⟩ := B x P m hx y hy
  obtain ⟨_, _, _, _, b1, b2, b3, _⟩ := comm_data hp hx hy
  obtain ⟨d, hd, hde⟩ := ring_child he h4 hs b2 b3
  have hR : Rim x (child r.address s') _ y.1.1 := ⟨d, hd, by rw [hde]; exact h8⟩
  have hl : (rimLen x (child r.address s') : ℤ) = e.child.boundary.length := by rw [← P1805.rim_length, rim_eq hd, hde]
  refine ⟨P1804.rim_mem hR, (F x P m hx y hy).2 _ hs, ?_⟩
  obtain rfl : side = s0 := by
    have := P1804.side_same hS hx hx0 hi hju he he0
    rw [h3, hs0] at this; exact this
  obtain ⟨-, p2, p3⟩ := hpl x P m hx e side runs he h3
  have hu : (u : ℤ) = ∑ j ∈ V, innerAt x P m (reqs c) j := by
    rw [h6, p2, p3]; simp only [V]; split_ifs <;> rfl
  have hz := P1804.sum_zero hx hx0 (cut _ _ _ hx _ hy) (cut _ _ _ hx0 _ hy0) hV
  rw [rimPos_eq hR, hl, turn h7, hk, hu]
  simp only [hz]; simp [sgn]

/-- **Every source.** After `P1886.first_or`; if the slot 0 of the source is read after one turn (`Z`), all positions in the source are below the perimeter. -/
theorem first_or2 (hS : Steady c) (hp : Ports s t) : (∃ a0 Z, First c s t a0 Z ∧ (Z → ∀ x P m, c.Realized x P m → ∀ y ∈ Comm c s t x P m, (y.1.2 : ℤ) < rimLen x a0)) ∨ Off c s t := by
  by_cases hex : ∃ x P m, c.Realized x P m ∧ ∃ y, y ∈ Comm c s t x P m
  swap
  · exact .inr fun x P m hx y hy => (hex ⟨x, P, m, hx, y, hy⟩).elim
  obtain ⟨x0, P0, m0, hx0, y0, hy0⟩ := hex
  have made : (∃ a0, First c s t a0 False) ∨ Off c s t → (∃ a0 Z, First c s t a0 Z ∧ (Z → ∀ x P m, c.Realized x P m → ∀ y ∈ Comm c s t x P m, (y.1.2 : ℤ) < rimLen x a0)) ∨ Off c s t := fun h => h.imp (fun ⟨a0, h⟩ => ⟨a0, False, h, fun h => h.elim⟩) id
  obtain ⟨r, hi, ⟨t', u', rfl⟩ | ⟨n, t', u', rfl⟩ | hr⟩ := source_kinds hp hx0 hy0
  · exact first_central2 hS hp hi
  · exact made (first_made2 hp ⟨_, List.mem_of_getElem? hi, (by rintro ⟨_, _, h⟩; cases h), .refl⟩ (made_sweep hp hi))
  · rcases hp.source_kind with hk | hk
    · exact made (first_made2 hp ⟨_, List.mem_of_getElem? hi, (by rintro ⟨_, _, rfl⟩; cases hr), .refl⟩ (made_outer hp hi hr hk))
    · exact first_inner2 hS hp hi hr hk

end CriticalFK.P2070
