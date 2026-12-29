import CriticalFK.P1338Start

/-! P1338: the start of a caller born at a bridge which is not fresh: its source is 0. The ends 0 and `rimLen` of the rim give the ends of the two sides. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1338
open I01 S08 P799 P965 P1153 P1374 P1645 P1647 P872 P1680 P865 P1514

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n' : S12.Address} {h : ℕ} {S : ℕ → List (ℕ × ℕ)}

section rel
variable (G : Good p ω h m) (hn : Here p ω n) {x y : Sq}
include G hn

/-- Two least lengths of two sides are not in a relation with a reading from above. -/
theorem Good.no_one {s : F14.Side} {f : ℤ} (hf : f = 1 ∨ f = -1) (hy : Above p ω h m n y) :
    ¬ Fixed fun j => f * (sideLen (p.finite j ω) n 0 s : ℤ) + y j := by
  intro hx
  obtain ⟨a, v, hv, hfo⟩ := G.node hn
  have e : ∀ j, lowsAt p ω h m n [(f, s, .start, .start)] j = f * (sideLen (p.finite j ω) n 0 s : ℤ) := fun j => by
    simp only [lowsAt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, start_side]
  obtain ⟨d, hd⟩ := (G.gen hv hfo (c := [(f, s, .start, .start)]) (by simp [IsCut.start]) (f := 0) hy
    (by obtain ⟨b, hb⟩ := hx; exact ⟨b, hb.mono fun j hj => by simp only [e]; rw [← hj]; ring⟩)).2
  have t : ∀ s, sideVal (path v) s 0 ≠ 0 := fun s => by rw [← start_low (h := h) (m := m)]; exact (G.start_pos hv hfo s).ne'
  have k1 := (cancels_iff.1 hd s).2 (t s)
  obtain ⟨s', hs'⟩ : ∃ s' : F14.Side, s ≠ s' := by cases s; exacts [⟨.right, by simp⟩, ⟨.left, by simp⟩]
  have k2 := (cancels_iff.1 hd s').2 (t s')
  simp [start_low, hs'] at k1 k2
  rcases hf with rfl | rfl <;> omega

/-- A least length on the left against the length at the start and a reading from above. -/
theorem Good.left_two {t u : MosaicTime} (ht : IsCut h n t) (hu : IsCut h n u) (hy : Above p ω h m n y)
    (hx : Fixed fun j => lowAt (fun j => p.finite j ω) p.scale h m n t u .left j - sideLen (p.finite j ω) n 0 .left + y j) :
    ∀ᶠ j in atTop, lowAt (fun j => p.finite j ω) p.scale h m n t u .left j = sideLen (p.finite j ω) n 0 .left := by
  obtain ⟨a, v, hv, hfo⟩ := G.node hn
  have e : ∀ j, lowsAt p ω h m n [(1, .left, t, u), (-1, .left, .start, .start)] j =
      lowAt (fun j => p.finite j ω) p.scale h m n t u .left j - sideLen (p.finite j ω) n 0 .left := fun j => by
    simp only [lowsAt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, start_side]; ring
  obtain ⟨d, hd⟩ := (G.gen hv hfo (c := [(1, .left, t, u), (-1, .left, .start, .start)]) (by simp [IsCut.start, ht, hu]) (f := 0) hy
    (by obtain ⟨b, hb⟩ := hx; exact ⟨b, hb.mono fun j hj => by simp only [e]; rw [← hj]; ring⟩)).2
  have t0 : ∀ s, sideVal (path v) s 0 ≠ 0 := fun s => by rw [← start_low (h := h) (m := m)]; exact (G.start_pos hv hfo s).ne'
  have k1 := (cancels_iff.1 hd .left).2 (t0 .left)
  have k2 := (cancels_iff.1 hd .right).2 (t0 .right)
  simp [start_low, Fin.sum_univ_two] at k1 k2
  have k3 : limLow h m (path v) .left t u = sideVal (path v) .left 0 := by
    by_contra hne
    rw [ite_eq_right hne] at k1; omega
  refine (G.low_eq hv hfo ht hu .start .start .left (k3.trans (start_low _ _).symm)).mono fun j hj => ?_
  rw [hj, start_side]

/-- A least length on the right against the length of the left side at the start and a reading from above. -/
theorem Good.right_two {t u : MosaicTime} (ht : IsCut h n t) (hu : IsCut h n u) (hy : Above p ω h m n y)
    (hx : Fixed fun j => lowAt (fun j => p.finite j ω) p.scale h m n t u .right j + sideLen (p.finite j ω) n 0 .left + y j) :
    ∀ᶠ j in atTop, lowAt (fun j => p.finite j ω) p.scale h m n t u .right j = sideLen (p.finite j ω) n 0 .right := by
  obtain ⟨a, v, hv, hfo⟩ := G.node hn
  have e : ∀ j, lowsAt p ω h m n [(1, .right, t, u), (1, .left, .start, .start)] j =
      lowAt (fun j => p.finite j ω) p.scale h m n t u .right j + sideLen (p.finite j ω) n 0 .left := fun j => by
    simp only [lowsAt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, start_side]; ring
  obtain ⟨d, hd⟩ := (G.gen hv hfo (c := [(1, .right, t, u), (1, .left, .start, .start)]) (by simp [IsCut.start, ht, hu]) (f := 0) hy
    (by obtain ⟨b, hb⟩ := hx; exact ⟨b, hb.mono fun j hj => by simp only [e]; rw [← hj]; ring⟩)).2
  have t0 : ∀ s, sideVal (path v) s 0 ≠ 0 := fun s => by rw [← start_low (h := h) (m := m)]; exact (G.start_pos hv hfo s).ne'
  have k1 := (cancels_iff.1 hd .left).2 (t0 .left)
  have k2 := (cancels_iff.1 hd .right).2 (t0 .right)
  simp [start_low, Fin.sum_univ_two] at k1 k2
  have k3 : limLow h m (path v) .right t u = sideVal (path v) .right 0 := by
    by_contra hne
    rw [ite_eq_right hne] at k2; omega
  refine (G.low_eq hv hfo ht hu .start .start .right (k3.trans (start_low _ _).symm)).mono fun j hj => ?_
  rw [hj, start_side]
end rel

/-- **A caller which is not fresh.** -/
theorem FatK.start (G : Good p ω h m) (A : FatK p ω h m S n) (hs0 : ∀ᶠ j in atTop, sourceAt (p.finite j ω) n = 0) : FatS p ω h m S n .start := by
  have hn := A.ok.here
  have rdy := G.line.ready
  obtain ⟨U, hU, F, h0, hN, R⟩ := A.run
  have rim := rim_ev rdy hn
  refine ⟨A.ok.anch G.env.set, fun s => ?_⟩
  -- the ends inside the rim
  let V : Set Sq := {x | ∃ a ∈ U, ¬ (∀ᶠ j in atTop, a j = 0) ∧ ¬ (∀ᶠ j in atTop, a j = rimLen (p.finite j ω) n) ∧ x = edge p ω n s a 0}
  have inner : ∀ a ∈ U, ¬ (∀ᶠ j in atTop, a j = 0) → ¬ Fixed a := fun a ha h1 ⟨d, hd⟩ => by
    rcases (F a ha _ h0).cases with h2 | h2 | h2
    · exact h1 h2
    · obtain ⟨j, r1, r2⟩ := ((h2 (d + 1)).and hd).exists; omega
    · obtain ⟨j, r1, r2⟩ := ((h2 1).and (hU a ha).2.2).exists; omega
  have outer : ∀ a ∈ U, ¬ (∀ᶠ j in atTop, a j = rimLen (p.finite j ω) n) → ¬ Fixed fun j => rimLen (p.finite j ω) n - a j := fun a ha h1 ⟨d, hd⟩ => by
    rcases (F a ha _ hN).cases with h2 | h2 | h2
    · exact h1 h2
    · obtain ⟨j, r1, r2⟩ := ((h2 1).and (hU a ha).2.2).exists; omega
    · obtain ⟨j, r1, r2⟩ := ((h2 (d + 1)).and hd).exists; dsimp only at r2; omega
  have neg : ∀ {y : Sq}, Above p ω h m n y → Above p ω h m n fun j => - y j := fun hy =>
    ((Above.const 0).sub rdy G.env.adm hy).congr (.of_forall fun j => by ring)
  have H : Ends p ω h m n s (lows p ω h m n s ∪ V) := by
    refine G.ends hn s ?_ ?_ ?_
    · rintro x ⟨a, ha, -, -, rfl⟩; exact edge_kk G hn s (hU a ha).1 0
    · rintro x ⟨a, ha, -, -, rfl⟩ y ⟨b, hb, -, -, rfl⟩
      cases s with
      | left => exact (F b hb a ha).of_sub (.of_forall fun j => by simp only [edge]; ring)
      | right => exact (F a ha b hb).of_sub (.of_forall fun j => by simp only [edge]; ring)
    · rintro x ⟨a, ha, a1, a2, rfl⟩ y hy
      refine sp_of_sharp (G.sharp (n := n) (.sub (edge_kk G hn s (hU a ha).1 0) (lows_kk y hy))) fun ⟨d, hd⟩ => ?_
      exfalso
      have aa := (hU a ha).2.1
      cases s with
      | left =>
        rcases hy with rfl | ⟨t, u, ht, hu, rfl⟩
        · refine G.no_one hn (s := .left) (.inl rfl) (neg aa) ⟨d - 1, ?_⟩
          filter_upwards [hd, hs0] with j r1 r2
          simp only [edge, r2] at r1; linarith
        · have key := G.left_two hn ht hu aa ⟨1 - d, by
            filter_upwards [hd, hs0] with j r1 r2
            simp only [edge, r2] at r1; linarith⟩
          refine inner a ha a1 ⟨1 - d, ?_⟩
          filter_upwards [hd, hs0, key] with j r1 r2 r3
          simp only [edge, r2, r3] at r1; linarith
      | right =>
        rcases hy with rfl | ⟨t, u, ht, hu, rfl⟩
        · refine G.no_one hn (s := .left) (.inr rfl) aa ⟨d + 2, ?_⟩
          filter_upwards [hd, hs0] with j r1 r2
          simp only [edge, r2] at r1; linarith
        · have key := G.right_two hn ht hu (neg aa) ⟨- d - 2, by
            filter_upwards [hd, hs0] with j r1 r2
            simp only [edge, r2] at r1; linarith⟩
          refine outer a ha a2 ⟨-d, ?_⟩
          filter_upwards [hd, hs0, key, rim] with j r1 r2 r3 r4
          rw [r4.1]
          simp only [edge, r2, r3] at r1; linarith
  refine ⟨_, H, ?_⟩
  -- every end of the rim gives an end of the side
  have side : ∀ a ∈ U, ∃ x ∈ lows p ω h m n s ∪ V, ∀ᶠ j in atTop, ∀ k : ℤ, 0 ≤ k → k < sideLen (p.finite j ω) n 0 s → (x j ≤ k ↔ edge p ω n s a 0 j ≤ k) := by
    intro a ha
    have c0 := H.zero
    have cL := H.len (.start : IsCut h n .start)
    by_cases a1 : ∀ᶠ j in atTop, a j = 0
    · cases s with
      | left =>
        refine ⟨_, cL, ?_⟩
        filter_upwards [a1, hs0] with j r1 r2 k _ r4
        simp only [edge, r1, r2]
        exact iff_of_false (not_le.2 r4) (by omega)
      | right =>
        refine ⟨_, c0, ?_⟩
        filter_upwards [a1, hs0] with j r1 r2 k r3 _
        simp only [edge, r1, r2]
        exact iff_of_true r3 (by omega)
    by_cases a2 : ∀ᶠ j in atTop, a j = rimLen (p.finite j ω) n
    · cases s with
      | left =>
        refine ⟨_, c0, ?_⟩
        filter_upwards [a2, hs0, rim] with j r1 r2 r5 k r3 _
        simp only [edge, r1, r2]
        exact iff_of_true r3 (by rw [r5.1]; omega)
      | right =>
        refine ⟨_, cL, ?_⟩
        filter_upwards [a2, hs0, rim] with j r1 r2 r5 k _ r4
        simp only [edge, r1, r2]
        exact iff_of_false (not_le.2 r4) (by rw [r5.1]; omega)
    exact ⟨_, .inr ⟨a, ha, a1, a2, rfl⟩, .of_forall fun j k _ _ => Iff.rfl⟩
  refine (R.bind (φ := fun j k => lft (p.finite j ω) n s k % rimLen (p.finite j ω) n)
    (Q := fun j k => 0 ≤ k ∧ k < sideLen (p.finite j ω) n 0 s) (E' := lows p ω h m n s ∪ V) fun a ha b hb => ?_).congr ?_
  · obtain ⟨x, hx, ex⟩ := side a ha
    obtain ⟨y, hy, ey⟩ := side b hb
    have eq : ∀ᶠ j in atTop, ∀ k : ℤ, 0 ≤ k → k < sideLen (p.finite j ω) n 0 s →
        lft (p.finite j ω) n s k % rimLen (p.finite j ω) n = (match s with | .left => (sideLen (p.finite j ω) n 0 .left : ℤ) - k | .right => sideLen (p.finite j ω) n 0 .left + 2 + k) := by
      filter_upwards [hs0, rim] with j r1 r2 k r3 r4
      cases s <;> simp only [lft, r1] <;> rw [Int.emod_eq_of_lt (by omega) (by rw [r2.1]; omega)] <;> ring
    cases s with
    | left =>
      refine H.fam.cut H.zero (H.len .start) hy hx ?_
      filter_upwards [ex, ey, eq, hs0] with j r1 r2 r3 r4 k
      refine and_congr_right fun hk => ?_
      rw [r3 k hk.1 hk.2, r2 k hk.1 hk.2, ← not_le (b := k), r1 k hk.1 hk.2]
      simp only [edge, r4]; omega
    | right =>
      refine H.fam.cut H.zero (H.len .start) hx hy ?_
      filter_upwards [ex, ey, eq, hs0] with j r1 r2 r3 r4 k
      refine and_congr_right fun hk => ?_
      rw [r3 k hk.1 hk.2, r1 k hk.1 hk.2, ← not_le (b := k), r2 k hk.1 hk.2]
      simp only [edge, r4]; omega
  · filter_upwards [start_places G A.ok s] with j r1 k
    exact (r1.2 k).symm

/-- **From the rim to the sides at the start.** -/
theorem FatR.start (G : Good p ω h m) (A : FatR p ω h m S n) (hN : Named (mosaicRequests h) n) : FatS p ω h m S n .start := by
  cases A with
  | fresh A => exact A.start G
  | none A => exact A.start G
  | kid A =>
    obtain ⟨g, hg⟩ := fresh_fixed G.env hN
    have hl := A.ok.live
    by_cases h0 : g
    · refine (A.fresh G ?_).start G
      filter_upwards [hg, hl] with j r1 ⟨c, r2, _⟩
      exact ⟨c, r2, by simpa [r2] using r1.2 h0⟩
    · refine A.start G ?_
      filter_upwards [hg, hl] with j r1 ⟨c, r2, _⟩
      have : c.fresh = false := by simpa [r2, h0] using r1
      simp [sourceAt, r2, P1345.source_old n r2 this]

end CriticalFK.P1338
