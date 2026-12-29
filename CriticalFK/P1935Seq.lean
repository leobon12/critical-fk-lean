import CriticalFK.P1935Finite

/-! P1935 (`P1885.Gap4`), sequences at one good sample. A place `y` on the rim of a caller is of one of three kinds (`Kd`): a constant from the begin, a constant from the end, or
far from both and read above the caller. Read as a height at the step 0 it differs from a least length by a constant only if this is the length at the step 0, the caller is not fresh, and
the place is a constant on this side (`key`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1935
open I01 S08 P799 P965 P1153 P1374 P1645 P1647 P1338 P1680 P1885
open P1884 (Smp Op)
open P1801 (Work)
open P865 (firstAt firstAt_eq isRing Under Occurs)
open P1514 (lastAt lastAt_eq Named)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {c : FiniteChartCode} {n b : S12.Address} {h i : ℕ}

theorem freq_ex {α : Type*} [Finite α] {P : α → ℕ → Prop} (h : ∃ᶠ j in atTop, ∃ a, P a j) : ∃ a, ∃ᶠ j in atTop, P a j := by
  by_contra hn
  push Not at hn
  exact h ((eventually_all.2 hn).mono fun j hj ⟨a, ha⟩ => hj a ha)

/-- Kinds of a place on the rim. -/
def Kd (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (n : S12.Address) (y : Sq) : Option Bool → Prop
  | some false => ∃ q : ℕ, ∀ᶠ j in atTop, y j = q
  | some true => ∃ q : ℕ, ∀ᶠ j in atTop, y j + 1 + q = rimLen (p.finite j ω) n
  | none => Above p ω h m n y ∧ Tendsto y atTop atTop ∧ Tendsto (fun j => rimLen (p.finite j ω) n - y j) atTop atTop

/-- `edg` along the samples. -/
def Edg (p : PrimaryData Ω) (ω : Ω) (n : S12.Address) (σ : F14.Side) (ε : Bool) (y : Sq) : Sq := fun j => edg (p.finite j ω) n σ ε (y j)

section one
variable (G : Good p ω h m) (hn : Here p ω n)
include G hn

/-- A side at the step 0 is long. -/
theorem side_top (σ : F14.Side) (N : ℤ) : ∀ᶠ j in atTop, N ≤ sideLen (p.finite j ω) n 0 σ :=
  (low_top G hn (.start : IsCut h n .start) .start σ (.of_forall fun _ => le_rfl) N).mono fun j hj => by rwa [start_side] at hj

theorem Edg_kk (σ : F14.Side) (ε : Bool) {y : Sq} (hy : KK p ω h m n y) : KK p ω h m n (Edg p ω n σ ε y) := by
  have K := cls G.env.set n
  have kN : KK p ω h m n fun j => if ε then rimLen (p.finite j ω) n else 0 := by
    cases ε
    · simpa using K.const 0
    · simpa using seen_rim G.env.set hn
  have kS : KK p ω h m n fun j => sourceAt (p.finite j ω) n := .source n
  have kL : KK p ω h m n fun j => sideLen (p.finite j ω) n 0 .left := .side n .left
  cases σ with
  | left => exact K.sub (K.sub (K.addc (K.add kS kL) 1) kN) hy
  | right => exact K.add (K.congr (K.addc (K.sub (K.sub hy kS) kL) (-2)) (.of_forall fun j => by ring)) kN

theorem Kd.flat {y : Sq} {o : Option Bool} (hy : Kd p ω h m n y o) : Flat p ω h m n y := by
  match o, hy with
  | some false, ⟨q, hq⟩ => exact (Flat.const q).congr (hq.mono fun j hj => hj.symm)
  | some true, ⟨q, hq⟩ => exact ((Flat.rim G hn).sub G (.const (1 + q))).congr (hq.mono fun j hj => by omega)
  | none, hy => exact .above hy.1

omit G hn in
theorem lows_nonneg {σ : F14.Side} {x : Sq} (hx : x ∈ lows p ω h m n σ) (j : ℕ) : 0 ≤ x j := by
  rcases hx with rfl | ⟨t, u, -, -, rfl⟩
  · exact le_rfl
  · simp [lowAt]

omit G hn in
theorem lows_flat {σ : F14.Side} {x : Sq} (hx : x ∈ lows p ω h m n σ) : Flat p ω h m n x := by
  rcases hx with rfl | ⟨t, u, ht, hu, rfl⟩
  exacts [.const 0, .low ht hu σ]

/-- A fresh caller: the source is free. -/
theorem fresh_no (hfr : ∀ᶠ j in atTop, ∃ d, mosaicCaller (p.finite j ω) n = some d ∧ d.fresh = true) (σ : F14.Side) (ε : Bool) {x y : Sq} (hy : Flat p ω h m n y)
    (hx : x ∈ lows p ω h m n σ) : ¬ P965.Fixed fun j => Edg p ω n σ ε y j - x j := by
  rintro ⟨d, hd⟩
  obtain ⟨a, v, hv, hfo⟩ := G.node hn
  have fN : Flat p ω h m n fun j => if ε then rimLen (p.finite j ω) n else 0 := by
    cases ε
    · simpa using Flat.const (p := p) (ω := ω) (h := h) (m := m) (n := n) 0
    · simpa using Flat.rim G hn
  have fL : Flat p ω h m n fun j => sideLen (p.finite j ω) n 0 .left := .start .left
  have key : ∀ {f : ℤ} {z : Sq}, f ≠ 0 → Flat p ω h m n z → ¬ ∀ᶠ j in atTop, f * sourceAt (p.finite j ω) n + z j = d := by
    rintro f z hf ⟨c, u, h1, h2, h3⟩ e
    exact hf ((G.gen hv hfo h1 (f := f) h2 ⟨d, by filter_upwards [e, h3] with j r1 r2; rw [← r1, r2]; ring⟩).1 hfr)
  cases σ with
  | left => exact key (f := 1) one_ne_zero ((((fL.add G (.const 1)).sub G fN).sub G hy).sub G (lows_flat hx)) (hd.mono fun j hj => by
      simp only [Edg, edg] at hj; linarith)
  | right => exact key (f := -1) (by norm_num) ((((hy.sub G fL).sub G (.const 2)).add G fN).sub G (lows_flat hx)) (hd.mono fun j hj => by
      simp only [Edg, edg] at hj; linarith)

/-- **When a place meets a least length.** -/
theorem key (hN : Named (P865.reqs c) n) (hh : h = c.key.requests) {o : Option Bool} {y : Sq} (hy : Kd p ω h m n y o) (σ : F14.Side) (ε : Bool)
    (hε : (∀ᶠ j in atTop, sourceAt (p.finite j ω) n = 0) → ε = false) {x : Sq} (hx : x ∈ lows p ω h m n σ) (hd : P965.Fixed fun j => Edg p ω n σ ε y j - x j) :
    (∀ᶠ j in atTop, x j = sideLen (p.finite j ω) n 0 σ) ∧ (∀ᶠ j in atTop, sourceAt (p.finite j ω) n = 0 ∧ P866.freshAt (p.finite j ω) n = some false) ∧ ε = false ∧
      (σ = .left ∧ o = some false ∨ σ = .right ∧ o = some true) := by
  subst hh
  obtain ⟨g, hg⟩ := fresh_fixed G.env hN
  by_cases h0 : g
  · refine (fresh_no G hn ?_ σ ε (Kd.flat G hn hy) hx hd).elim
    filter_upwards [hg, hn] with j r1 ⟨d, r2⟩
    exact ⟨d, r2, by simpa [r2] using r1.2 h0⟩
  have hs : ∀ᶠ j in atTop, sourceAt (p.finite j ω) n = 0 ∧ P866.freshAt (p.finite j ω) n = some false := by
    filter_upwards [hg, hn] with j r1 ⟨d, r2⟩
    have : d.fresh = false := by simpa [r2, h0] using r1
    exact ⟨by simp [sourceAt, r2, P1345.source_old n r2 this], by simp [P866.freshAt, r2, this]⟩
  obtain rfl := hε (hs.mono fun _ h => h.1)
  obtain ⟨d, hd⟩ := hd
  have rim := rim_ev G.line.ready hn
  have sL := side_top G hn .left
  have sR := side_top G hn .right
  have x0 := lows_nonneg hx
  have near : ∀ {σ : F14.Side}, x ∈ lows p ω c.key.requests m n σ → (∃ d : ℤ, ∀ᶠ j in atTop, x j - sideLen (p.finite j ω) n 0 σ = d) → ∀ᶠ j in atTop, x j = sideLen (p.finite j ω) n 0 σ := by
    rintro σ hx ⟨d, hd⟩
    have := G.lows_fam hn σ x hx _ (.inr ⟨.start, .start, .start, .start, rfl⟩)
    refine (sp_near this |d| (hd.mono fun j hj => ?_).frequently).mono fun j hj => by rw [hj, start_side]
    rw [start_side]
    have := neg_abs_le d; have := le_abs_self d; omega
  have neg : ∀ {y : Sq}, Above p ω c.key.requests m n y → Above p ω c.key.requests m n fun j => - y j := fun hy =>
    ((Above.const 0).sub G.line.ready G.env.adm hy).congr (.of_forall fun j => by ring)
  suffices H : (∀ᶠ j in atTop, x j = sideLen (p.finite j ω) n 0 σ) ∧ (σ = .left ∧ o = some false ∨ σ = .right ∧ o = some true) from ⟨H.1, hs, rfl, H.2⟩
  cases σ with
  | left =>
    have e : ∀ᶠ j in atTop, sideLen (p.finite j ω) n 0 .left + 1 - y j - x j = d := by
      filter_upwards [hd, hs] with j r1 r2
      simp only [Edg, edg, r2.1] at r1; simp at r1; linarith
    match o, hy with
    | some false, ⟨q, hq⟩ =>
      exact ⟨near hx ⟨1 - q - d, by filter_upwards [e, hq] with j r1 r2; rw [r2] at r1; linarith⟩, .inl ⟨rfl, rfl⟩⟩
    | some true, ⟨q, hq⟩ =>
      obtain ⟨j, r1, r2, r3, r4⟩ := (e.and (hq.and (rim.and (sR (1 + q - d))))).exists
      have := x0 j; omega
    | none, ⟨a1, a2, a3⟩ =>
      exfalso
      rcases hx with rfl | ⟨t, u, ht, hu, rfl⟩
      · exact G.no_one hn (s := .left) (.inl rfl) (neg a1) ⟨d - 1, e.mono fun j hj => by dsimp only at hj; linarith⟩
      · have k := G.left_two hn ht hu a1 ⟨1 - d, e.mono fun j hj => by linarith⟩
        obtain ⟨j, r1, r2, r3⟩ := (e.and (k.and (a2.eventually_gt_atTop (1 - d)))).exists
        omega
  | right =>
    have e : ∀ᶠ j in atTop, y j - sideLen (p.finite j ω) n 0 .left - 2 - x j = d := by
      filter_upwards [hd, hs] with j r1 r2
      simp only [Edg, edg, r2.1] at r1; simp at r1; linarith
    match o, hy with
    | some false, ⟨q, hq⟩ =>
      obtain ⟨j, r1, r2, r4⟩ := (e.and (hq.and (sL (q - d)))).exists
      have := x0 j; omega
    | some true, ⟨q, hq⟩ =>
      exact ⟨near hx ⟨-1 - q - d, by filter_upwards [e, hq, rim] with j r1 r2 r3; omega⟩, .inr ⟨rfl, rfl⟩⟩
    | none, ⟨a1, a2, a3⟩ =>
      exfalso
      rcases hx with rfl | ⟨t, u, ht, hu, rfl⟩
      · exact G.no_one hn (s := .left) (.inr rfl) a1 ⟨d + 2, e.mono fun j hj => by dsimp only at hj; linarith⟩
      · have k := G.right_two hn ht hu (neg a1) ⟨- d - 2, e.mono fun j hj => by linarith⟩
        obtain ⟨j, r1, r2, r3, r4⟩ := (e.and (k.and (rim.and (a3.eventually_gt_atTop (- d))))).exists
        omega
end one

end CriticalFK.P1935
#print axioms CriticalFK.P1935.key
