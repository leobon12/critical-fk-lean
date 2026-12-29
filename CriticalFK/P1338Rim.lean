import CriticalFK.P1338Runs
import CriticalFK.P1345Cov

/-! P1338: runs on the rim of a caller. A caller born inside a ring, or at a root, is fresh: its source is free, so no end on its rim comes near a least length
of its sides. A caller born at a bridge has the ends of its parent. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1338
open I01 S08 P799 P965 P1645 P1647 P872 P1680

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n' : S12.Address} {h : ℕ} {S : ℕ → List (ℕ × ℕ)}

/-- A reading without the source: least lengths of the caller and a reading from above it. -/
def Flat (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (n : S12.Address) (x : Sq) : Prop :=
  ∃ (c : List (ℤ × F14.Side × MosaicTime × MosaicTime)) (y : Sq), (∀ q ∈ c, IsCut h n q.2.2.1 ∧ IsCut h n q.2.2.2) ∧ Above p ω h m n y ∧
    ∀ᶠ j in atTop, x j = lowsAt p ω h m n c j + y j

section flat
variable {x y : Sq}

theorem Flat.congr (H : Flat p ω h m n x) (e : ∀ᶠ j in atTop, x j = y j) : Flat p ω h m n y := by
  obtain ⟨c, u, h1, h2, h3⟩ := H
  exact ⟨c, u, h1, h2, by filter_upwards [h3, e] with j a b; rw [← b, a]⟩

theorem Flat.above (H : Above p ω h m n x) : Flat p ω h m n x := ⟨[], x, by simp, H, .of_forall fun j => by simp [lowsAt]⟩

theorem Flat.const (c : ℤ) : Flat p ω h m n fun _ => c := .above (.const c)

theorem Flat.low {t u : MosaicTime} (ht : IsCut h n t) (hu : IsCut h n u) (s : F14.Side) : Flat p ω h m n (lowAt (fun j => p.finite j ω) p.scale h m n t u s) :=
  ⟨[(1, s, t, u)], fun _ => 0, by simp [ht, hu], .const 0, .of_forall fun j => by simp [lowsAt]⟩

theorem Flat.sub (G : Good p ω h m) (H : Flat p ω h m n x) (H' : Flat p ω h m n y) : Flat p ω h m n fun j => x j - y j := by
  obtain ⟨c, u, h1, h2, h3⟩ := H
  obtain ⟨c', u', h1', h2', h3'⟩ := H'
  refine ⟨c ++ c'.map fun q => (-q.1, q.2), _, ?_, h2.sub G.line.ready G.env.adm h2', ?_⟩
  · intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · exact h1 q hq
    · obtain ⟨q', h4, rfl⟩ := List.mem_map.1 hq; exact h1' q' h4
  · have neg : ∀ (c : List (ℤ × F14.Side × MosaicTime × MosaicTime)) j, lowsAt p ω h m n (c.map fun q => (-q.1, q.2)) j = - lowsAt p ω h m n c j := fun c j => by
      induction c with
      | nil => simp [lowsAt]
      | cons q c ih => simp only [lowsAt, List.map_cons, List.sum_cons] at ih ⊢; rw [ih]; ring
    filter_upwards [h3, h3'] with j a b
    have h5 : lowsAt p ω h m n (c ++ c'.map fun q => (-q.1, q.2)) j = lowsAt p ω h m n c j - lowsAt p ω h m n c' j := by
      rw [sub_eq_add_neg, ← neg]; simp only [lowsAt, List.map_append, List.sum_append]
    rw [a, b, h5]; ring

theorem Flat.add (G : Good p ω h m) (H : Flat p ω h m n x) (H' : Flat p ω h m n y) : Flat p ω h m n fun j => x j + y j :=
  (H.sub G ((Flat.const 0).sub G H')).congr (.of_forall fun j => by ring)

theorem Flat.len {t : MosaicTime} (ht : IsCut h n t) (s : F14.Side) : Flat p ω h m n fun j => sideLen (p.finite j ω) n (stp p ω h m n t j) s :=
  (Flat.low ht ht s).congr (.of_forall fun j => by simp only [lowAt]; rw [low_self])

theorem Flat.start (s : F14.Side) : Flat p ω h m n fun j => sideLen (p.finite j ω) n 0 s := (Flat.len .start s).congr (.of_forall fun _ => rfl)

theorem Flat.rim (G : Good p ω h m) (hn : Here p ω n) : Flat p ω h m n fun j => rimLen (p.finite j ω) n :=
  (((Flat.start .left).add G (Flat.start .right)).add G (.const 2)).congr ((rim_ev G.line.ready hn).mono fun _ hj => hj.1.symm)

theorem Flat.zsmul (G : Good p ω h m) (H : Flat p ω h m n x) (i : ℤ) : Flat p ω h m n fun j => i * x j := by
  have key : ∀ k : ℕ, Flat p ω h m n fun j => (k : ℤ) * x j := fun k => by
    induction k with
    | zero => exact (Flat.const 0).congr (.of_forall fun j => by simp)
    | succ k ih => exact (ih.add G H).congr (.of_forall fun j => by push_cast; ring)
  obtain ⟨k, rfl | rfl⟩ := i.eq_nat_or_neg
  · exact key k
  · exact ((Flat.const 0).sub G (key k)).congr (.of_forall fun j => by ring)

/-- **The source of a fresh caller is free.** -/
theorem Good.free (G : Good p ω h m) (hn : Here p ω n) (hfr : ∀ᶠ j in atTop, ∃ d, mosaicCaller (p.finite j ω) n = some d ∧ d.fresh = true) {f : ℤ} (hf : f ≠ 0)
    {x y z : Sq} (hx : KK p ω h m n x) (hy : KK p ω h m n y) (hz : Flat p ω h m n z)
    (e : ∀ᶠ j in atTop, x j - y j = f * sourceAt (p.finite j ω) n + z j) : Sp x y := by
  refine sp_of_sharp (G.sharp (n := n) (.sub hx hy)) fun ⟨d, hd⟩ => ?_
  obtain ⟨a, v, hv, hfo⟩ := G.node hn
  obtain ⟨c, u, h1, h2, h3⟩ := hz
  exact absurd ((G.gen hv hfo h1 (f := f) h2 ⟨d, by filter_upwards [hd, e, h3] with j r1 r2 r3; rw [← r1, r2, r3]; ring⟩).1 hfr) hf
end flat

/-- The label with the place `k` on the rim has the number `d`. -/
def OnRim (p : PrimaryData Ω) (ω : Ω) (S : ℕ → List (ℕ × ℕ)) (n : S12.Address) (j : ℕ) (k d : ℤ) : Prop :=
  ∃ c, mosaicCaller (p.finite j ω) n = some c ∧ Rel c.disk.boundary (S j) k d

/-- Runs on the unrolled rim of a fresh caller. -/
structure FatF (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (S : ℕ → List (ℕ × ℕ)) (n : S12.Address) : Prop where
  ok : RimOK p ω h m S n
  fresh : ∀ᶠ j in atTop, ∃ d, mosaicCaller (p.finite j ω) n = some d ∧ d.fresh = true
  run : ∃ U : Set Sq, (∀ x ∈ U, KK p ω h m n x ∧ Flat p ω h m n x) ∧
    (∀ x ∈ U, ∀ y ∈ U, ∀ i : ℤ, Sp (fun j => x j + i * rimLen (p.finite j ω) n) y) ∧
    ∃ L : List (Sq × Sq), (∀ a ∈ L, a.1 ∈ U ∧ a.2 ∈ U) ∧ ∀ᶠ j in atTop, (∀ a ∈ L, 0 ≤ a.1 j ∧ a.2 j ≤ 2 * rimLen (p.finite j ω) n) ∧
      ∀ k, (∃ d, OnRim p ω S n j (k % rimLen (p.finite j ω) n) d) ↔ ∃ a ∈ L, ∃ i : ℤ, a.1 j ≤ k + i * rimLen (p.finite j ω) n ∧ k + i * rimLen (p.finite j ω) n < a.2 j

/-- Runs on the rim of a caller born at a bridge. -/
structure FatK (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (S : ℕ → List (ℕ × ℕ)) (n : S12.Address) : Prop where
  ok : RimOK p ω h m S n
  run : ∃ U : Set Sq, (∀ x ∈ U, KK p ω h m n x ∧ Above p ω h m n x ∧ ∀ᶠ j in atTop, 0 ≤ x j ∧ x j ≤ rimLen (p.finite j ω) n) ∧ Fam U ∧
    (fun _ => 0) ∈ U ∧ (fun j => rimLen (p.finite j ω) n) ∈ U ∧ Runs U fun j k => ∃ d, OnRim p ω S n j k d

/-- No common label on the rim. -/
structure FatN (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (S : ℕ → List (ℕ × ℕ)) (n : S12.Address) : Prop where
  ok : RimOK p ω h m S n
  run : ∀ᶠ j in atTop, ∀ k d, ¬ OnRim p ω S n j k d

inductive FatR (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (S : ℕ → List (ℕ × ℕ)) (n : S12.Address) : Prop
  | fresh (H : FatF p ω h m S n)
  | kid (H : FatK p ω h m S n)
  | none (H : FatN p ω h m S n)

theorem FatR.ok (H : FatR p ω h m S n) : RimOK p ω h m S n := by cases H <;> rename_i H <;> exact H.ok

theorem FatN.of (hl : ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) n = some c ∧ 0 < (mosaicTrace (p.finite j ω) n).length ∧
    ∀ d ∈ range c.disk.dart, sideNumber d ∉ Lb (S j)) : FatN p ω h m S n := by
  refine ⟨.none hl, ?_⟩
  filter_upwards [hl] with j ⟨c, h1, h2, h3⟩ k d ⟨c', h4, q, v, e, _, _, h5, h6⟩
  cases h1.symm.trans h4
  obtain ⟨d', h7, h8⟩ := slot_of (List.mem_of_getElem? h5)
  exact h3 d' h7 (h8 ▸ List.mem_map.2 ⟨_, h6, rfl⟩)

/-- The rim is infinitely long. -/
theorem Good.rim_top (G : Good p ω h m) (hn : Here p ω n) (N : ℤ) : ∀ᶠ j in atTop, N ≤ rimLen (p.finite j ω) n := by
  obtain ⟨l, hl, hlim⟩ := rim_limit G.line.ready hn
  have h1 := top_of G.line.ready.base.scale hl hlim
  filter_upwards [h1.eventually_ge_atTop (N : ℝ)] with j hj
  exact_mod_cast hj

/-- Place on the unrolled rim of the height `k` on the side `s`. -/
def lft (x : PalmSample) (n : S12.Address) (s : F14.Side) (k : ℤ) : ℤ := match s with
  | .left => sourceAt x n + sideLen x n 0 .left - k
  | .right => sourceAt x n + sideLen x n 0 .left + 2 + k

/-- **The sides at the start in places of the rim.** -/
theorem start_places (G : Good p ω h m) (A : RimOK p ω h m S n) (s : F14.Side) : ∀ᶠ j in atTop,
    (0 ≤ sourceAt (p.finite j ω) n ∧ sourceAt (p.finite j ω) n < rimLen (p.finite j ω) n ∧
      rimLen (p.finite j ω) n = sideLen (p.finite j ω) n 0 .left + sideLen (p.finite j ω) n 0 .right + 2) ∧ ∀ k,
    (∃ d, AtS p ω h m n .start j fun z => Rel (z.frame.sideList s) (S j) k d) ↔
      (0 ≤ k ∧ k < sideLen (p.finite j ω) n 0 s) ∧ ∃ d, OnRim p ω S n j (lft (p.finite j ω) n s k % rimLen (p.finite j ω) n) d := by
  filter_upwards [A.live, rim_ev G.line.ready A.here] with j ⟨c, h1, h2, h3⟩ hrim
  obtain ⟨e1, e2⟩ := hrim
  obtain ⟨z, R, h4⟩ := rim_of h1 h2
  obtain ⟨o1, o2, -⟩ := R.source
  obtain ⟨t1, t2, -⟩ := R.target
  have hB := R.len
  refine ⟨⟨o1, o2, e1⟩, fun k => ?_⟩
  set N := rimLen (p.finite j ω) n
  set X := sourceAt (p.finite j ω) n + sideLen (p.finite j ω) n 0 .left + 1 with hX
  set T := targetAt (p.finite j ω) n
  have hst : mosaicState (p.finite j ω) n (stp p ω h m n .start j) = some z := R.state
  have some_iff : ∀ {k d : ℤ}, OnRim p ω S n j k d ↔ Rel c.disk.boundary (S j) k d := by
    intro k d
    constructor
    · rintro ⟨c', h1', h2⟩; cases h1.symm.trans h1'; exact h2
    · exact fun h2 => ⟨c, h1, h2⟩
  have hdiv : T = X - N * (X / N) := by have := Int.emod_add_mul_ediv X N; omega
  have key : 0 ≤ k → k < sideLen (p.finite j ω) n 0 s → ∃ i : ℤ, (i = 0 ∨ i = 1 ∨ i = -1) ∧ lft (p.finite j ω) n s k % N = pos T s k + i * N := by
    intro k0 k1
    have hm : lft (p.finite j ω) n s k % N = pos T s k % N := by
      have : lft (p.finite j ω) n s k = pos T s k + N * (X / N) := by cases s <;> simp only [lft, pos] <;> omega
      rw [this, Int.add_mul_emod_self_left]
    have b1 : -N < pos T s k ∧ pos T s k < 2 * N := by cases s <;> simp only [pos] <;> constructor <;> omega
    rw [hm]
    rcases lt_or_ge (pos T s k) 0 with g | g
    · exact ⟨1, .inr (.inl rfl), by rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]; ring⟩
    · rcases lt_or_ge (pos T s k) N with g' | g'
      · exact ⟨0, .inl rfl, by rw [Int.emod_eq_of_lt g g']; ring⟩
      · exact ⟨-1, .inr (.inr rfl), by rw [← Int.sub_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]; ring⟩
  constructor
  · rintro ⟨d, hd⟩
    rw [AtS.iff hst, R.start_side] at hd
    obtain ⟨⟨hd, k0⟩, k1⟩ := hd
    refine ⟨⟨k0, k1⟩, d, some_iff.2 ?_⟩
    obtain ⟨i, -, hi⟩ := key k0 k1
    have b := Int.emod_nonneg (lft (p.finite j ω) n s k) (show N ≠ 0 by omega)
    have b' := Int.emod_lt_of_pos (lft (p.finite j ω) n s k) (show 0 < N by omega)
    have uni : ∀ i' : ℤ, Rel c.disk.boundary (S j) (pos T s k + i' * N) d → Rel c.disk.boundary (S j) (lft (p.finite j ω) n s k % N) d := by
      intro i' hr
      have hr' := hr
      obtain ⟨q, v, e, g1, -, g2, -⟩ := hr'
      have g3 := (List.getElem?_eq_some_iff.1 g2).1
      have g4 : (q : ℤ) < N := by rw [← hB]; exact_mod_cast g3
      have : i' = i := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with g | g
        · have : (i' + 1) * N ≤ i * N := mul_le_mul_of_nonneg_right (by omega) (by omega)
          rw [add_mul, one_mul] at this; omega
        · have : (i + 1) * N ≤ i' * N := mul_le_mul_of_nonneg_right (by omega) (by omega)
          rw [add_mul, one_mul] at this; omega
      rw [hi, ← this]; exact hr
    rcases hd with hd | hd | hd
    · exact uni 0 (by simpa using hd)
    · exact uni 1 (by simpa using hd)
    · exact uni (-1) (by simpa [sub_eq_add_neg] using hd)
  · rintro ⟨⟨k0, k1⟩, d, hd⟩
    refine ⟨d, ?_⟩
    rw [AtS.iff hst, R.start_side]
    refine ⟨⟨?_, k0⟩, k1⟩
    have hd := some_iff.1 hd
    obtain ⟨i, hi, e⟩ := key k0 k1
    rw [e] at hd
    rcases hi with rfl | rfl | rfl
    · exact .inl (by simpa using hd)
    · exact .inr (.inl (by simpa using hd))
    · exact .inr (.inr (by simpa [sub_eq_add_neg] using hd))

/-- Nothing in common. -/
theorem FatN.start (G : Good p ω h m) (A : FatN p ω h m S n) : FatS p ω h m S n .start := by
  refine ⟨A.ok.anch G.env.set, fun s => ⟨_, G.ends A.ok.here s (V := ∅) (by simp) (by intro x hx; cases hx) (by simp), .none ?_⟩⟩
  filter_upwards [start_places G A.ok s, A.run] with j h1 h2 k h3
  replace h1 := h1.2
  obtain ⟨-, d, h4⟩ := (h1 k).1 h3
  exact h2 _ _ h4

end CriticalFK.P1338
