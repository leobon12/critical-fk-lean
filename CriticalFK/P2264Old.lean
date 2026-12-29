import CriticalFK.P2264Near

/-! P2264, part 3: a place on the rim of a caller which was fixed before this caller began to work (`Old`; ring cuts are allowed) is not near the source of the caller (`src_far`),
nor near a least length of one of its sides (`low_far`), except for the places at the start. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2264
open I01 S08 P965 P1645 P1647 P1680 P2254
open P1681 (numSum Piece Legit)
open P1153 (path)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n₁ : S12.Address} {h : ℕ}

/-- Fixed before the caller `n` begins: a constant or a reading at its mother, and ring cuts and whole turns. -/
def Old (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (n : S12.Address) (A : ℕ → ℤ) : Prop :=
  KK p ω h m n A ∧ ∃ (q : ℤ) (y : ℕ → ℤ) (l : List Piece), (Fixed y ∨ ∃ n₁, Parent p ω h m n₁ n ∧ K0 p ω h m n₁ y) ∧ (∀ a ∈ l, Legit p ω h n a) ∧
    ∀ᶠ j in atTop, A j = y j + q * rimLen (p.finite j ω) n + numSum (p.finite j ω) (p.scale j) h m l

section
variable {A : ℕ → ℤ} (Z : Sure p ω h m) (hn : Here p ω n)
include Z hn

theorem Old.shift (H : Old p ω h m n A) (q c : ℤ) : Old p ω h m n fun j => A j + q * rimLen (p.finite j ω) n + c := by
  obtain ⟨h1, q', y, l, h2, h3, h4⟩ := H
  refine ⟨(h1.add ((seen_rim Z.gen.env.set hn).zsmul q)).addc c, q' + q, fun j => y j + c, l, ?_, h3, h4.mono fun j hj => by dsimp only; rw [hj]; ring⟩
  rcases h2 with ⟨c', h2⟩ | ⟨n₁, h2, h5⟩
  · exact .inl ⟨c' + c, h2.mono fun j hj => by dsimp only; rw [hj]⟩
  · exact .inr ⟨n₁, h2, h5.addc c⟩

omit Z hn in
theorem Old.neg (H : Old p ω h m n A) : Old p ω h m n fun j => - A j := by
  obtain ⟨h1, q', y, l, h2, h3, h4⟩ := H
  refine ⟨((Seen.const n 0).sub h1).congr (.of_forall fun j => by ring), -q', fun j => - y j, l.map fun a => (-a.1, a.2), ?_, ?_, h4.mono fun j hj => by dsimp only; rw [hj, P1681.num_neg]; ring⟩
  · rcases h2 with ⟨c', h2⟩ | ⟨n₁, h2, h5⟩
    · exact .inl ⟨-c', h2.mono fun j hj => by dsimp only; rw [hj]⟩
    · exact .inr ⟨n₁, h2, ((Seen.const n₁ 0).sub h5).congr (.of_forall fun j => by ring)⟩
  · intro a ha
    obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha; exact h3 a' ha'

/-- The ring cuts of an old place drop out of a relation at the caller. -/
theorem Old.bare (H : Old p ω h m n A) {y : ℕ → ℤ} (hy : K0 p ω h m n y) (h0 : Fixed fun j => y j - A j) :
    ∃ (q : ℤ) (y₀ : ℕ → ℤ), (Fixed y₀ ∨ ∃ n₁, Parent p ω h m n₁ n ∧ K0 p ω h m n₁ y₀) ∧ ∀ᶠ j in atTop, A j = y₀ j + q * rimLen (p.finite j ω) n := by
  obtain ⟨-, q, y₀, l, h2, h3, h4⟩ := H
  refine ⟨q, y₀, h2, ?_⟩
  have hR : K0 p ω h m n fun j => rimLen (p.finite j ω) n :=
    (((Seen.side n .left).add (Seen.side n .right)).addc 2).congr ((rim_ev Z.gen.site.ready hn).mono fun j hj => hj.1.symm)
  have hy₀ : K0 p ω h m n y₀ := by
    rcases h2 with ⟨c, h2⟩ | ⟨n₁, ⟨i, r, h5, h6, h7, h8⟩, h9⟩
    · exact (Seen.const n c).congr (h2.mono fun j hj => hj.symm)
    · exact .up h5 h6 h7 h9 h8
  have key := marks_off Z.ring ((hy.sub hy₀).sub (hR.zsmul q)) _ (l.map fun a => (-a.1, a.2)) le_rfl (fun a ha => by
    obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha; exact h3 a' ha') (by
      obtain ⟨c, hc⟩ := h0
      refine ⟨c, ?_⟩
      filter_upwards [hc, h4] with j a b
      rw [P1681.num_neg, ← a, b]; ring)
  filter_upwards [key, h4] with j a b
  rw [P1681.num_neg] at a
  rw [b]; omega

/-- **The source is 0 or far from every old place.** -/
theorem src_far (H : Old p ω h m n A) (h0 : Fixed fun j => sourceAt (p.finite j ω) n - A j) : ∀ᶠ j in atTop, sourceAt (p.finite j ω) n = 0 := by
  obtain ⟨q, y₀, h1, h2⟩ := H.bare Z hn (.source n) h0
  have Q : Parts p ω h m n (fun j => sourceAt (p.finite j ω) n - A j) [(-q, .left, .start, .start), (-q, .right, .start, .start)] 1 fun j => - 2 * q - y₀ j := by
    refine ⟨by simp [IsCut.start], ?_, ?_⟩
    · filter_upwards [h2, rim_ev Z.gen.site.ready hn] with j a b
      simp only [lowsAt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, start_side]
      rw [a, b.1]; ring
    · rcases h1 with ⟨c, h1⟩ | ⟨n₁, h3, h4⟩
      · exact .inl ⟨-2 * q - c, h1.mono fun j hj => by dsimp only; rw [hj]⟩
      · exact .inr ⟨n₁, h3, (Seen.const n₁ (-2 * q)).sub h4⟩
  exact (no_rel Z.gen hn Q h0).1.resolve_left one_ne_zero

/-- **A least length of a side is the starting length, or far from every old place**, also after a multiple of the target is added. -/
theorem low_far (H : Old p ω h m n A) {s : F14.Side} {t u : MosaicTime} (W : Wn p ω h m n t u) (ρ : ℤ)
    (h0 : Fixed fun j => lw p ω h m n s t u j + ρ * targetAt (p.finite j ω) n - A j) : ∀ᶠ j in atTop, lw p ω h m n s t u j = lw p ω h m n s .start .start j := by
  obtain ⟨q', hq'⟩ := tgt_eq Z.gen hn
  have hy : K0 p ω h m n fun j => lw p ω h m n s t u j + ρ * targetAt (p.finite j ω) n := by
    refine (Seen.low W.fst W.lst).add (Seen.zsmul ?_ ρ)
    have hR : K0 p ω h m n fun j => rimLen (p.finite j ω) n :=
      (((Seen.side n .left).add (Seen.side n .right)).addc 2).congr ((rim_ev Z.gen.site.ready hn).mono fun j hj => hj.1.symm)
    exact ((((Seen.source n).add (.low .start .start)).addc 1).sub (hR.zsmul q')).congr (hq'.mono fun j hj => hj.symm)
  obtain ⟨q, y₀, h1, h2⟩ := H.bare Z hn hy h0
  have Q : Parts p ω h m n (fun j => lw p ω h m n s t u j + ρ * targetAt (p.finite j ω) n - A j)
      [(1, s, t, u), (ρ - ρ * q' - q, .left, .start, .start), (- ρ * q' - q, .right, .start, .start)] ρ fun j => ρ - 2 * ρ * q' - 2 * q - y₀ j := by
    refine ⟨by simp [IsCut.start, W.fst, W.lst], ?_, ?_⟩
    · filter_upwards [h2, rim_ev Z.gen.site.ready hn, hq'] with j a b c
      rw [c, a, b.1]
      simp only [lowsAt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, start_side, lw]; ring
    · rcases h1 with ⟨c, h1⟩ | ⟨n₁, h3, h4⟩
      · exact .inl ⟨ρ - 2 * ρ * q' - 2 * q - c, h1.mono fun j hj => by dsimp only; rw [hj]⟩
      · exact .inr ⟨n₁, h3, (Seen.const n₁ _).sub h4⟩
  obtain ⟨-, v, d, hs, hc⟩ := no_rel Z.gen hn Q h0
  by_cases he : limLow h m (path v) s t u = limLow h m (path v) s .start .start
  · exact Z.gen.eqv n s t u .start .start hn W (.one .start) _ (hs s t u W).2 (he ▸ (hs s .start .start (.one .start)).2)
  · exfalso
    have h1 := hc s _ (hs s t u W).1.ne'
    rw [start_low] at he
    have h2 : ∀ s', ¬ (s' = s ∧ sideVal (path v) s' 0 = limLow h m (path v) s t u) := by rintro s' ⟨rfl, h⟩; exact he h.symm
    rw [Finset.sum_filter, ite_eq_right he] at h1
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Fin.sum_univ_three] at h1
    simp [start_low, h2] at h1
end

end CriticalFK.P2264
