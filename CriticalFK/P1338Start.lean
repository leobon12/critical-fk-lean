import CriticalFK.P1338Rim

/-! P1338: from runs on the rim of a caller to runs on its two sides at the start. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1338
open I01 S08 P799 P965 P1645 P1647 P872 P1680

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n' : S12.Address} {h : ℕ} {S : ℕ → List (ℕ × ℕ)}

/-- The end on the side `s` which belongs to the end `x` on the unrolled rim, for the lift `i`. -/
def edge (p : PrimaryData Ω) (ω : Ω) (n : S12.Address) (s : F14.Side) (x : Sq) (i : ℤ) : Sq := fun j => match s with
  | .left => sourceAt (p.finite j ω) n + sideLen (p.finite j ω) n 0 .left + 1 + i * rimLen (p.finite j ω) n - x j
  | .right => x j - sourceAt (p.finite j ω) n - sideLen (p.finite j ω) n 0 .left - 2 - i * rimLen (p.finite j ω) n

theorem edge_kk (G : Good p ω h m) (hn : Here p ω n) (s : F14.Side) {x : Sq} (hx : KK p ω h m n x) (i : ℤ) : KK p ω h m n (edge p ω n s x i) := by
  have kN := (seen_rim G.env.set hn).zsmul i
  have kS : KK p ω h m n fun j => sourceAt (p.finite j ω) n := .source n
  have kL : KK p ω h m n fun j => sideLen (p.finite j ω) n 0 .left := .side n .left
  cases s with
  | left => exact (((kS.add kL).addc 1).add kN).sub hx
  | right => exact (((hx.sub kS).sub kL).subc 2).sub kN

/-- **A fresh caller.** -/
theorem FatF.start (G : Good p ω h m) (A : FatF p ω h m S n) : FatS p ω h m S n .start := by
  have hn := A.ok.here
  obtain ⟨U, hU, cyc, L, hL, hr⟩ := A.run
  refine ⟨A.ok.anch G.env.set, fun s => ?_⟩
  let V : Set Sq := {x | ∃ a ∈ U, ∃ i : ℤ, x = edge p ω n s a i}
  have H : Ends p ω h m n s (lows p ω h m n s ∪ V) := by
    refine G.ends hn s ?_ ?_ ?_
    · rintro x ⟨a, ha, i, rfl⟩; exact edge_kk G hn s (hU a ha).1 i
    · rintro x ⟨a, ha, i, rfl⟩ y ⟨b, hb, i', rfl⟩
      cases s with
      | left => exact (cyc b hb a ha (i - i')).of_sub (.of_forall fun j => by simp only [edge]; ring)
      | right => exact (cyc a ha b hb (i' - i)).of_sub (.of_forall fun j => by simp only [edge]; ring)
    · rintro x ⟨a, ha, i, rfl⟩ y hy
      have ky := lows_kk y hy
      have fy : Flat p ω h m n y := by
        rcases hy with rfl | ⟨t, u, ht, hu, rfl⟩
        exacts [.const 0, .low ht hu s]
      have fN := (Flat.rim G hn).zsmul G i
      have fL : Flat p ω h m n fun j => sideLen (p.finite j ω) n 0 .left := .start .left
      cases s with
      | left =>
        exact G.free hn A.fresh (f := 1) one_ne_zero (edge_kk G hn .left (hU a ha).1 i) ky (((((fL.add G (.const 1)).add G fN).sub G (hU a ha).2)).sub G fy)
          (.of_forall fun j => by simp only [edge]; ring)
      | right =>
        exact G.free hn A.fresh (f := -1) (by norm_num) (edge_kk G hn .right (hU a ha).1 i) ky
          (((((hU a ha).2.sub G fL).sub G (.const 2)).sub G fN).sub G fy) (.of_forall fun j => by simp only [edge]; ring)
  refine ⟨_, H, ?_⟩
  have R : Runs (lows p ω h m n s ∪ V) fun j k => ∃ a ∈ L, ∃ i ∈ [(-2 : ℤ), -1, 0, 1, 2],
      (0 ≤ k ∧ k < sideLen (p.finite j ω) n 0 s) ∧ a.1 j ≤ lft (p.finite j ω) n s k + i * rimLen (p.finite j ω) n ∧ lft (p.finite j ω) n s k + i * rimLen (p.finite j ω) n < a.2 j := by
    refine .any L fun a ha => .any _ fun i _ => ?_
    obtain ⟨h1, h2⟩ := hL a ha
    have v1 : ∀ i, edge p ω n s a.1 i ∈ lows p ω h m n s ∪ V := fun i => .inr ⟨_, h1, i, rfl⟩
    have v2 : ∀ i, edge p ω n s a.2 i ∈ lows p ω h m n s ∪ V := fun i => .inr ⟨_, h2, i, rfl⟩
    cases s with
    | left => exact H.fam.cut H.zero (H.len .start) (v2 i) (v1 i) (.of_forall fun j k => and_congr_right fun _ => by simp only [edge, lft]; omega)
    | right => exact H.fam.cut H.zero (H.len .start) (v1 i) (v2 i) (.of_forall fun j k => and_congr_right fun _ => by simp only [edge, lft]; omega)
  refine R.congr ?_
  filter_upwards [start_places G A.ok s, hr] with j h1 ⟨h2, h3⟩ k
  obtain ⟨⟨o1, o2, o3⟩, h1⟩ := h1
  rw [h1, h3]
  constructor
  · rintro ⟨a, ha, i, -, h4, h5⟩; exact ⟨h4, a, ha, i, h5⟩
  · rintro ⟨h4, a, ha, i, h5, h6⟩
    refine ⟨a, ha, i, ?_, h4, h5, h6⟩
    obtain ⟨b1, b2⟩ := h2 a ha
    have q : 0 ≤ lft (p.finite j ω) n s k ∧ lft (p.finite j ω) n s k < 2 * rimLen (p.finite j ω) n := by
      cases s <;> simp only [lft] <;> omega
    have i1 : -3 < i := by
      by_contra hne
      have : i * rimLen (p.finite j ω) n ≤ (-3) * rimLen (p.finite j ω) n := mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
    have i2 : i < 3 := by
      by_contra hne
      have : 3 * rimLen (p.finite j ω) n ≤ i * rimLen (p.finite j ω) n := mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

/-- A caller born at a bridge which is fresh. -/
theorem FatK.fresh (G : Good p ω h m) (A : FatK p ω h m S n) (hfr : ∀ᶠ j in atTop, ∃ d, mosaicCaller (p.finite j ω) n = some d ∧ d.fresh = true) :
    FatF p ω h m S n := by
  have hn := A.ok.here
  obtain ⟨U, hU, F, h0, hN, L, hL, hr⟩ := A.run
  have top := G.rim_top hn
  refine ⟨A.ok, hfr, U, fun x hx => ⟨(hU x hx).1, .above (hU x hx).2.1⟩, fun x hx y hy i => ?_, L, hL, ?_⟩
  · -- the ends 0 and the length close up the rim
    have bx := (hU x hx).2.2
    have by' := (hU y hy).2.2
    have pos : ∀ {x y : Sq}, x ∈ U → y ∈ U → Sp (fun j => x j + 1 * rimLen (p.finite j ω) n) y := by
      intro x y hx hy
      have bx := (hU x hx).2.2
      have by' := (hU y hy).2.2
      have far : ∀ {z w : Sq}, (∀ N : ℤ, ∀ᶠ j in atTop, w j + N ≤ z j) → Tendsto (fun j => z j - w j) atTop atTop := fun hz =>
        tendsto_atTop.2 fun N => (hz N).mono fun j hj => by omega
      rcases (F x hx _ h0).cases with h1 | h1 | h1
      · rcases (F y hy _ hN).cases with h2 | h2 | h2
        · exact .inl (by filter_upwards [h1, h2] with j a b; omega)
        · obtain ⟨j, a, b⟩ := ((h2 1).and by').exists; omega
        · exact .inr (.inl (far fun N => by filter_upwards [h2 N, bx] with j a b; omega))
      · exact .inr (.inl (far fun N => by filter_upwards [h1 N, by'] with j a b; omega))
      · obtain ⟨j, a, b⟩ := ((h1 1).and bx).exists; omega
    have far : ∀ {x y : Sq}, x ∈ U → y ∈ U → ∀ i : ℤ, 2 ≤ i → Sp (fun j => x j + i * rimLen (p.finite j ω) n) y := by
      intro x y hx hy i hi
      refine .inr (.inl (tendsto_atTop.2 fun N => ?_))
      filter_upwards [(hU x hx).2.2, (hU y hy).2.2, top (max N 0)] with j b1 b2 b3
      have : 2 * rimLen (p.finite j ω) n ≤ i * rimLen (p.finite j ω) n := mul_le_mul_of_nonneg_right hi (by omega)
      omega
    have ge : ∀ {x y : Sq}, x ∈ U → y ∈ U → ∀ i : ℤ, 0 ≤ i → Sp (fun j => x j + i * rimLen (p.finite j ω) n) y := by
      intro x y hx hy i hi
      rcases lt_or_ge i 2 with h2 | h2
      · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · simpa using F x hx y hy
        · exact pos hx hy
      · exact far hx hy i h2
    rcases le_total 0 i with hi | hi
    · exact ge hx hy i hi
    · exact (ge hy hx (-i) (by omega)).of_neg (.of_forall fun j => by ring)
  · have bd : ∀ᶠ j in atTop, ∀ a ∈ L, (0 ≤ a.1 j ∧ a.1 j ≤ rimLen (p.finite j ω) n) ∧ (0 ≤ a.2 j ∧ a.2 j ≤ rimLen (p.finite j ω) n) := by
      have : ∀ L : List (Sq × Sq), (∀ a ∈ L, a.1 ∈ U ∧ a.2 ∈ U) →
          ∀ᶠ j in atTop, ∀ a ∈ L, (0 ≤ a.1 j ∧ a.1 j ≤ rimLen (p.finite j ω) n) ∧ (0 ≤ a.2 j ∧ a.2 j ≤ rimLen (p.finite j ω) n) := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons a L ih =>
          intro h
          filter_upwards [ih fun a ha => h a (List.mem_cons_of_mem _ ha), (hU _ (h a List.mem_cons_self).1).2.2, (hU _ (h a List.mem_cons_self).2).2.2] with j r1 r2 r3 a' ha'
          rcases List.mem_cons.1 ha' with rfl | ha'
          exacts [⟨r2, r3⟩, r1 a' ha']
      exact this L hL
    filter_upwards [bd, hr, top 1] with j r1 r2 r3
    refine ⟨fun a ha => ⟨(r1 a ha).1.1, by have := (r1 a ha).2.2; omega⟩, fun k => ?_⟩
    rw [r2]
    have e := Int.emod_add_mul_ediv k (rimLen (p.finite j ω) n)
    constructor
    · rintro ⟨a, ha, h1, h2⟩
      have e' : k + -(k / rimLen (p.finite j ω) n) * rimLen (p.finite j ω) n = k % rimLen (p.finite j ω) n := by
        rw [neg_mul, mul_comm (k / _)]; omega
      exact ⟨a, ha, -(k / rimLen (p.finite j ω) n), by rw [e']; exact h1, by rw [e']; exact h2⟩
    · rintro ⟨a, ha, i, h1, h2⟩
      refine ⟨a, ha, ?_⟩
      have e' : k % rimLen (p.finite j ω) n = k + i * rimLen (p.finite j ω) n := by
        rw [← Int.add_mul_emod_self_right k i, Int.emod_eq_of_lt]
        · have := (r1 a ha).1.1; omega
        · have := (r1 a ha).2.2; omega
      rw [e']; exact ⟨h1, h2⟩

end CriticalFK.P1338
