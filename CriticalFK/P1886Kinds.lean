import CriticalFK.P1886First

/-! P1886: `First` for the kinds of sources: sweep, outer side of a slice. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1886
open I01 S08 S03 P799 P873 P872 P1649 P1514
open P865 hiding reqs
open P866 (rim rimPos sgn Steady reqs)
open P1801 (Comm Ports adr mem_comm)
open P965 (arc innerBefore rimLen sideLen)
open P1804 (strictly rim_eq dart_of_rim caller_of_rim prefix_of_under rimPos_eq st sp st_eq sp_eq)

variable {c : FiniteChartCode} {s t : BoundaryPort} {x : PalmSample} {P : ℝ} {m : MosaicMarks} {n a : S12.Address}

theorem made_sweep (hp : Ports s t) {n' : S12.Address} {t' u'} (hi : (reqs c)[s.1]? = some (.sweep n' t' u')) :
    MadeAt c s t n' (fun x P m => (readMosaicPiece x P (reqs c) m s.1 (.sweep n' t' u')).last) (fun _ _ _ => if s.2.2 = 0 then .left else .right)
      fun x P m => sideLen x n' (readMosaicPiece x P (reqs c) m s.1 (.sweep n' t' u')).last (if s.2.2 = 0 then .left else .right) := by
  intro x P m hx y hy
  obtain ⟨_, _, _, _, _, _, _, _, h9⟩ := comm_data hp hx hy
  obtain ⟨H, z, w, h1, h2, h3, h4, h5, h6, h7⟩ := P1804.sweep_slot hi ((adm_of hx.1).valid _ _ hi) hp.source_kind h9
  refine ⟨H, ⟨_, z, h1, h4, h5⟩, ⟨w, h2, h6⟩, fun σ g hO => ?_⟩
  obtain ⟨rfl, h9⟩ := h7 σ g hO
  refine ⟨rfl, h9.trans ?_⟩
  rcases hp.source_kind with h | h <;> simp [h, sgn, sub_eq_add_neg]

theorem made_outer (hp : Ports s t) {r} (hi : (reqs c)[s.1]? = some r) (hr : isRing r = true) (hy0 : s.2.2 = 0) :
    MadeAt c s t r.address (fun x P m => firstAt x P m (reqs c) s.1 + 1)
      (fun x P m => ((mosaicTrace x r.address)[firstAt x P m (reqs c) s.1]?.map (·.step.side)).getD .left)
      fun x P m => if ((mosaicTrace x r.address)[firstAt x P m (reqs c) s.1]?.map (·.step.side)).getD .left = .left then
        (sideLen x r.address (firstAt x P m (reqs c) s.1 + 1) .left : ℤ) + 1 - st x P m (reqs c) s.1 else
        (sideLen x r.address (firstAt x P m (reqs c) s.1 + 1) .right : ℤ) + 1 - sp x P m (reqs c) s.1 := by
  intro x P m hx y hy
  obtain ⟨_, _, _, _, _, _, _, _, h9⟩ := comm_data hp hx hy
  rw [hy0] at h9
  obtain ⟨H, z, e, s1, runs, h1, h2, h3, h4, h5, h6, h7⟩ := P1804.outer_slot hi hr ((adm_of hx.1).valid _ _ hi) h9
  refine ⟨H, ⟨_, z, h1, Nat.le_succ _, h5⟩, ⟨_, h3, h6⟩, fun σ g hO => ?_⟩
  obtain ⟨rfl, h9⟩ := h7 σ g hO
  have e1 : ((mosaicTrace x r.address)[firstAt x P m (reqs c) s.1]?.map (·.step.side)).getD .left = σ := by
    rw [show (mosaicTrace x r.address)[firstAt x P m (reqs c) s.1]? = some e from h2]; simp [h4, F14.Step.side]
  dsimp only
  simp only [e1, true_and]
  refine h9.trans ?_
  cases σ <;> simp [hy0, sgn, sub_eq_add_neg]

theorem turn {l u δ : ℕ} (h : u + δ < l) : (((l - (u + δ)) % l : ℕ) : ℤ) = ((l : ℤ) - u) + -1 * δ - if (u : ℤ) = 0 ∧ δ = 0 then (l : ℤ) else 0 := by
  by_cases h0 : u = 0 ∧ δ = 0
  · obtain ⟨rfl, rfl⟩ := h0; simp
  · have h1 : ¬ ((u : ℤ) = 0 ∧ δ = 0) := by omega
    rw [ite_eq_right h1, Nat.mod_eq_of_lt (by omega)]
    push_cast [Nat.cast_sub h.le]; ring

/-- A slot of the central ring. -/
theorem first_central (hS : Steady c) (hp : Ports s t) {t' u'} (hi : (reqs c)[s.1]? = some (.central t' u')) : (∃ a0 Z, First c s t a0 Z) ∨ Off c s t := by
  by_cases hex : ∃ x P m, c.Realized x P m ∧ ∃ y, y ∈ Comm c s t x P m
  swap
  · exact .inr fun x P m hx y hy => (hex ⟨x, P, m, hx, y, hy⟩).elim
  obtain ⟨x0, P0, m0, hx0, y0, hy0⟩ := hex
  obtain ⟨S, hSc, hpl⟩ := P1804.central_place hS (mem_centrals.2 ⟨t', u', hi⟩) hx0
  have lo : ∀ x P m, st x P m (reqs c) s.1 = ⌊(palmBlue x : ℝ) * mosaicTime m t'⌋₊ := fun x P m => by rw [st_eq hi]; rfl
  rcases hp.source_kind with hk | hk
  · refine .inl ⟨[], False, List.nil_prefix, fun x P m hx => ⟨st x P m (reqs c) s.1, fun y hy => ?_⟩⟩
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
  · have key : ∀ x P m, c.Realized x P m → ∀ y ∈ Comm c s t x P m, (∃ pair, embeddedCut (markedLoop x) = some pair) ∧ y.1.1 ∈ rim x [0] ∧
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
      refine ⟨⟨pair, hq⟩, P1804.rim_mem h7, ?_⟩
      rw [rimPos_eq h7, hl, lo]
      exact turn (h5.trans_le hw)
    have hn : [0] <+: adr c t := by
      obtain ⟨_, _, _, _, _, ⟨d, hd⟩, ⟨d1, k1, k2⟩, _⟩ := comm_data hp hx0 hy0
      rcases under_root (adr c t) with h | h
      · exact (Set.disjoint_left.1 (P1804.roots_disjoint hd) ((under_some h hd).choose_spec.2 k1) (dart_of_rim (key _ _ _ hx0 _ hy0).2.1 k2)).elim
      · exact prefix_of_under h
    refine .inl ⟨[0], ∑ j ∈ S, innerAt x0 P0 m0 (reqs c) j = 0, hn, fun x P m hx =>
      ⟨(rimLen x [0] : ℤ) - innerBefore (centralPanel x) (st x P m (reqs c) s.1), fun y hy => ?_⟩⟩
    obtain ⟨hcut, h1, h2⟩ := key x P m hx y hy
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

end CriticalFK.P1886
