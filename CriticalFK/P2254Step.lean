import CriticalFK.P2254Clear

/-! P2254, for `P2180.Gap1`: the ends of an arc of labels on a side (`QS`) and on a rim (`QR`) of a caller, and how they pass on: to a later cut, from the rim
to the two sides at the start, from a side to the rim of a child, and at the end of a sweep. Every new arc is empty or long. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2254
open I01 S08 P799 P965 P1153 P1374 P1645 P1647 P1680

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n₁ n' : S12.Address} {h : ℕ} {lo hi : ℕ → ℤ}

/-- Ends of an arc on the side `s`, in places: the target has the place 0, the height `k` the place `k + 1`. -/
structure QS (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (n : S12.Address) (s : F14.Side) (lo hi : ℕ → ℤ) : Prop where
  klo : K0 p ω h m n lo
  khi : K0 p ω h m n hi
  len : Clear p.scale fun j => hi j - lo j
  top : Clear p.scale hi
  above : ∀ t u, Wn p ω h m n t u → Clear p.scale fun j => lw p ω h m n s t u j + 1 - lo j
  below : ∀ t u, Wn p ω h m n t u → Clear p.scale fun j => hi j - lw p ω h m n s t u j - 1

/-- Ends of an arc on the rim of a bridge child. -/
structure QR (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (n₁ n : S12.Address) (lo hi : ℕ → ℤ) : Prop where
  klo : K0 p ω h m n₁ lo
  khi : K0 p ω h m n₁ hi
  lo0 : ∀ᶠ j in atTop, 0 ≤ lo j
  hiN : ∀ᶠ j in atTop, hi j ≤ rimLen (p.finite j ω) n
  len : Clear p.scale fun j => hi j - lo j
  top : Clear p.scale hi
  bot : Clear p.scale fun j => rimLen (p.finite j ω) n - lo j

theorem up_of (H : Parent p ω h m n₁ n) {y : ℕ → ℤ} (hy : K0 p ω h m n₁ y) : K0 p ω h m n y := by
  obtain ⟨i, r, hr, ha, hj, hb⟩ := H
  exact .up hr ha hj hy hb

variable (E : Gen p ω h m)
include E

theorem cls0 (n : S12.Address) : Cls (K0 p ω h m n) :=
  ⟨fun c => .const n c, fun a b => .sub a b, fun a b => .congr a b, fun a => (E.tame n _ a).sharp E.scale⟩

theorem lw_top (hn : Here p ω n) (s : F14.Side) {t u : MosaicTime} (W : Wn p ω h m n t u) (a : ℤ) : Clear p.scale fun j => lw p ω h m n s t u j + a := by
  obtain ⟨c, hc, h⟩ := E.pos n s t u hn W
  exact .addc E.scale hc h a

/-- **Later cuts.** -/
theorem QS.move (hn : Here p ω n) {s : F14.Side} (A : QS p ω h m n s lo hi) {t t' : MosaicTime} (W : Wn p ω h m n t t') :
    QS p ω h m n s lo fun j => min (hi j) (lw p ω h m n s t t' j + 1) := by
  have C := cls0 E n
  refine ⟨A.klo, C.min A.khi (C.addc (.low W.fst W.lst) 1), ?_, A.top.min E.scale (lw_top E hn s W 1), A.above, fun t₁ u₁ W₁ => ?_⟩
  · exact (A.len.min E.scale (A.above _ _ W)).congr (.of_forall fun j => by omega)
  · exact ((A.below _ _ W₁).min E.scale (lows_clear (s := s) E hn W W₁)).congr (.of_forall fun j => by omega)

/-- **The end of a sweep.** -/
theorem QS.sweep (hn : Here p ω n) (s : F14.Side) {t u : MosaicTime} (W : Wn p ω h m n t u) :
    QS p ω h m n s (fun j => lw p ω h m n s t u j + 1) fun j => lw p ω h m n s u u j + 1 := by
  have C := cls0 E n
  have U : Wn p ω h m n u u := .one W.lst
  refine ⟨C.addc (.low W.fst W.lst) 1, C.addc (.low W.lst W.lst) 1, ?_, lw_top E hn s U 1, fun t₁ u₁ W₁ => ?_, fun t₁ u₁ W₁ => ?_⟩
  · exact (lows_clear (s := s) E hn U W).congr (.of_forall fun j => by omega)
  · exact (lows_clear (s := s) E hn W₁ W).congr (.of_forall fun j => by omega)
  · exact (lows_clear (s := s) E hn U W₁).congr (.of_forall fun j => by omega)

/-- **The rim of a child** which is cut off from the side `s`; `H`, `a` are the lengths of this side before and after the jump. -/
theorem QS.child {s : F14.Side} (A : QS p ω h m n s lo hi) (hn' : Here p ω n') (H : Parent p ω h m n n') {b a : MosaicTime} (hb : IsCut h n b) (ha : IsCut h n a)
    (e : ∀ᶠ j in atTop, rimLen (p.finite j ω) n' = lw p ω h m n s b b j - lw p ω h m n s a a j - 2) :
    QR p ω h m n n' (fun j => max (lw p ω h m n s b b j - hi j + 1) 0) (fun j => min (lw p ω h m n s b b j - lo j + 1) (rimLen (p.finite j ω) n')) ∧
    QR p ω h m n n' (fun j => max (lo j - (lw p ω h m n s b b j - rimLen (p.finite j ω) n' + 1)) 0)
      (fun j => min (hi j - (lw p ω h m n s b b j - rimLen (p.finite j ω) n' + 1)) (rimLen (p.finite j ω) n')) := by
  have C := cls0 E n
  have P := E.scale
  have kb : K0 p ω h m n fun j => lw p ω h m n s b b j := .low hb hb
  have kN : K0 p ω h m n fun j => rimLen (p.finite j ω) n' := H.rim E.site.ready
  obtain ⟨l, hl, hlim⟩ := rim_limit E.site.ready hn'
  have cN : Clear p.scale fun j => rimLen (p.finite j ω) n' := .inr ⟨l, hl, hlim⟩
  have c1 := A.above _ _ (.one hb)
  have c2 : Clear p.scale fun j => hi j - lw p ω h m n s a a j - 3 := ((A.below _ _ (.one ha)).subc P (a := 2) (by omega)).congr (.of_forall fun j => by ring)
  constructor
  · refine ⟨C.max (C.addc (C.sub kb A.khi) 1) (C.const 0), C.min (C.addc (C.sub kb A.klo) 1) kN, .of_forall fun j => le_max_right _ _, .of_forall fun j => min_le_right _ _, ?_, ?_, ?_⟩
    · exact ((A.len.min P c1).min P (c2.min P cN)).congr (e.mono fun j hj => by omega)
    · exact (c1.min P cN).congr (.of_forall fun j => by omega)
    · exact (c2.min P cN).congr (e.mono fun j hj => by omega)
  · have ku := C.addc (C.sub kb kN) 1
    refine ⟨C.max (C.sub A.klo ku) (C.const 0), C.min (C.sub A.khi ku) kN, .of_forall fun j => le_max_right _ _, .of_forall fun j => min_le_right _ _, ?_, ?_, ?_⟩
    · exact ((A.len.min P c1).min P (c2.min P cN)).congr (e.mono fun j hj => by omega)
    · exact (c2.min P cN).congr (e.mono fun j hj => by omega)
    · exact (c1.min P cN).congr (.of_forall fun j => by omega)

section start
variable (H : Parent p ω h m n₁ n)
include H

theorem gT {A : ℕ → ℤ} (hA : K0 p ω h m n₁ A) : Clear p.scale (fun j => targetAt (p.finite j ω) n - A j) ∧ Clear p.scale fun j => A j - targetAt (p.finite j ω) n := by
  have C := cls0 E n
  obtain ⟨q, hq⟩ := tgt_eq E H.here.2
  have kT : K0 p ω h m n fun j => targetAt (p.finite j ω) n :=
    C.congr (C.sub (C.addc (C.add (.source n) (.low .start .start)) 1) (up_of H ((H.rim E.site.ready).zsmul q))) (hq.mono fun j hj => hj.symm)
  have k := tgt_near E H hA
  refine ⟨.of_not E.scale (E.tame n _ (C.sub kT (up_of H hA))) k, .of_not E.scale (E.tame n _ (C.sub (up_of H hA) kT)) fun ⟨c, hc⟩ => k ⟨-c, hc.mono fun j hj => ?_⟩⟩
  dsimp only at hj ⊢; omega

theorem gS (h0 : ¬ ∀ᶠ j in atTop, sourceAt (p.finite j ω) n = 0) {A : ℕ → ℤ} (hA : K0 p ω h m n₁ A) :
    Clear p.scale (fun j => sourceAt (p.finite j ω) n - A j) ∧ Clear p.scale fun j => A j - sourceAt (p.finite j ω) n := by
  have C := cls0 E n
  have k := fun h => h0 (src_near E H hA h)
  refine ⟨.of_not E.scale (E.tame n _ (C.sub (.source n) (up_of H hA))) k, .of_not E.scale (E.tame n _ (C.sub (up_of H hA) (.source n))) fun ⟨c, hc⟩ => k ⟨-c, hc.mono fun j hj => ?_⟩⟩
  dsimp only at hj ⊢; omega

theorem gL {s : F14.Side} {t u : MosaicTime} (W : Wn p ω h m n t u) (h0 : ¬ ∀ᶠ j in atTop, lw p ω h m n s t u j = lw p ω h m n s .start .start j) {A : ℕ → ℤ} (hA : K0 p ω h m n₁ A) (ρ : ℤ) :
    Clear p.scale (fun j => lw p ω h m n s t u j + ρ * targetAt (p.finite j ω) n - A j) ∧ Clear p.scale fun j => A j - ρ * targetAt (p.finite j ω) n - lw p ω h m n s t u j := by
  have C := cls0 E n
  obtain ⟨q, hq⟩ := tgt_eq E H.here.2
  have kT : K0 p ω h m n fun j => ρ * targetAt (p.finite j ω) n := Seen.zsmul
    (C.congr (C.sub (C.addc (C.add (.source n) (.low .start .start)) 1) (up_of H ((H.rim E.site.ready).zsmul q))) (hq.mono fun j hj => hj.symm)) ρ
  have kL : K0 p ω h m n fun j => lw p ω h m n s t u j := .low W.fst W.lst
  have k := fun h => h0 (low_near E H hA W ρ h)
  refine ⟨.of_not E.scale (E.tame n _ (C.sub (C.add kL kT) (up_of H hA))) k, .of_not E.scale (E.tame n _ (C.sub (C.sub (up_of H hA) kT) kL)) fun ⟨c, hc⟩ => k ⟨-c, hc.mono fun j hj => ?_⟩⟩
  dsimp only at hj ⊢; omega

/-- Numbers at the start: length of the rim, source, target. -/
theorem start_ev : ∃ q : ℤ, ∀ᶠ j in atTop,
    targetAt (p.finite j ω) n = sourceAt (p.finite j ω) n + lw p ω h m n .left .start .start j + 1 - q * rimLen (p.finite j ω) n ∧
    rimLen (p.finite j ω) n = lw p ω h m n .left .start .start j + lw p ω h m n .right .start .start j + 2 ∧
    0 ≤ lw p ω h m n .left .start .start j ∧ 0 ≤ lw p ω h m n .right .start .start j ∧ (sourceAt (p.finite j ω) n = 0 → q = 0) := by
  obtain ⟨q, hq⟩ := tgt_eq E H.here.2
  refine ⟨q, ?_⟩
  filter_upwards [hq, rim_ev E.site.ready H.here.2] with j h1 h2
  simp only [lw, start_side] at h1 ⊢
  refine ⟨h1, h2.1, Int.natCast_nonneg _, Int.natCast_nonneg _, fun h3 => ?_⟩
  have h4 : 0 < rimLen (p.finite j ω) n := by omega
  have h5 := Int.emod_nonneg (sourceAt (p.finite j ω) n + sideLen (p.finite j ω) n 0 .left + 1) h4.ne'
  have h6 := Int.emod_lt_of_pos (sourceAt (p.finite j ω) n + sideLen (p.finite j ω) n 0 .left + 1) h4
  rw [← h2.2, h1, h3] at h5 h6
  rcases lt_trichotomy q 0 with h7 | h7 | h7
  · nlinarith
  · exact h7
  · nlinarith

/-- An arc of the rim seen from the source, on its two sides. -/
theorem src_clear (A : QR p ω h m n₁ n lo hi) {q ε : ℤ} (hε : ε = 0 ∨ ε = 1) (hq : (∀ᶠ j in atTop, sourceAt (p.finite j ω) n = 0) → q = 0) :
    Clear p.scale (fun j => sourceAt (p.finite j ω) n - (lo j + (q + ε - 1) * rimLen (p.finite j ω) n)) ∧
    Clear p.scale fun j => hi j + (q - ε) * rimLen (p.finite j ω) n - 1 - sourceAt (p.finite j ω) n := by
  have C₁ := cls0 E n₁
  have kN : K0 p ω h m n₁ fun j => rimLen (p.finite j ω) n := H.rim E.site.ready
  by_cases h0 : ∀ᶠ j in atTop, sourceAt (p.finite j ω) n = 0
  · obtain rfl := hq h0
    rcases hε with rfl | rfl
    · exact ⟨A.bot.congr (h0.mono fun j hj => by rw [hj]; ring), (A.top.subc E.scale (a := 1) (by omega)).congr (h0.mono fun j hj => by rw [hj]; ring)⟩
    · refine ⟨.inl ?_, .inl ?_⟩
      · filter_upwards [h0, A.lo0] with j h1 h2; rw [h1]; linarith
      · filter_upwards [h0, A.hiN] with j h1 h2; rw [h1]; linarith
  · exact ⟨(gS E H h0 (C₁.add A.klo (kN.zsmul _))).1, (gS E H h0 (C₁.addc (C₁.add A.khi (kN.zsmul (q - ε))) (-1))).2.congr (.of_forall fun j => by ring)⟩

/-- **From the rim to the two sides at the start.** -/
theorem QR.start (A : QR p ω h m n₁ n lo hi) {ε : ℤ} (hε : ε = 0 ∨ ε = 1) :
    QS p ω h m n .right (fun j => max (lo j - (targetAt (p.finite j ω) n - ε * rimLen (p.finite j ω) n)) 0)
      (fun j => min (hi j - (targetAt (p.finite j ω) n - ε * rimLen (p.finite j ω) n)) (lw p ω h m n .right .start .start j + 1)) ∧
    QS p ω h m n .left (fun j => max (targetAt (p.finite j ω) n + ε * rimLen (p.finite j ω) n - hi j + 1) 0)
      fun j => min (targetAt (p.finite j ω) n + ε * rimLen (p.finite j ω) n - lo j + 1) (lw p ω h m n .left .start .start j + 1) := by
  have C := cls0 E n
  have C₁ := cls0 E n₁
  have P := E.scale
  have hn := H.here.2
  have S0 : Wn p ω h m n .start .start := .one .start
  have kN : K0 p ω h m n₁ fun j => ε * rimLen (p.finite j ω) n := (H.rim E.site.ready).zsmul ε
  obtain ⟨q, hq⟩ := start_ev E H
  have kT : K0 p ω h m n fun j => targetAt (p.finite j ω) n :=
    C.congr (C.sub (C.addc (C.add (.source n) (.low .start .start)) 1) (up_of H ((H.rim E.site.ready).zsmul q))) (hq.mono fun j hj => hj.1.symm)
  obtain ⟨x1, x2⟩ := src_clear E H A hε (q := q) fun h0 => by obtain ⟨j, h1, h2⟩ := (h0.and hq).exists; exact h2.2.2.2.2 h1
  constructor
  · -- the right side
    have ku := C.sub kT (up_of H kN)
    have kR : K0 p ω h m n fun j => lw p ω h m n .right .start .start j := .low .start .start
    have y1 := (gT E H (C₁.add A.khi kN)).2
    have y2 := lw_top E hn .right S0 1
    have y3 : Clear p.scale fun j => lw p ω h m n .right .start .start j + 1 - (lo j - (targetAt (p.finite j ω) n - ε * rimLen (p.finite j ω) n)) :=
      x1.congr (hq.mono fun j hj => by linarith [hj.1, hj.2.1])
    refine ⟨C.max (C.sub (up_of H A.klo) ku) (C.const 0), C.min (C.sub (up_of H A.khi) ku) (C.addc kR 1), ?_, ?_, fun t u W => ?_, fun t u W => ?_⟩
    · exact ((A.len.min P y1).min P (y3.min P y2)).congr (.of_forall fun j => by omega)
    · exact (y1.min P y2).congr (.of_forall fun j => by omega)
    · refine Clear.congr (Clear.min P (y := fun j => lw p ω h m n .right t u j + 1 - (lo j - (targetAt (p.finite j ω) n - ε * rimLen (p.finite j ω) n))) ?_ (lw_top E hn .right W 1))
        (.of_forall fun j => by omega)
      by_cases h0 : ∀ᶠ j in atTop, lw p ω h m n .right t u j = lw p ω h m n .right .start .start j
      · exact y3.congr (h0.mono fun j hj => by rw [hj])
      · exact (gL E H W h0 (C₁.addc (C₁.add A.klo kN) (-1)) 1).1.congr (.of_forall fun j => by ring)
    · by_cases h0 : ∀ᶠ j in atTop, lw p ω h m n .right t u j = lw p ω h m n .right .start .start j
      · exact .inl (h0.mono fun j hj => by dsimp only; omega)
      · refine (Clear.min P ((gL E H W h0 (C₁.addc (C₁.add A.khi kN) (-1)) 1).2) (lows_clear (s := .right) E hn S0 W)).congr (.of_forall fun j => ?_)
        rw [one_mul]; omega
  · -- the left side
    have ku := C.add kT (up_of H kN)
    have kL : K0 p ω h m n fun j => lw p ω h m n .left .start .start j := .low .start .start
    have y1 : Clear p.scale fun j => targetAt (p.finite j ω) n + ε * rimLen (p.finite j ω) n - lo j + 1 :=
      (gT E H (C₁.addc (C₁.sub A.klo kN) (-1))).1.congr (.of_forall fun j => by ring)
    have y2 := lw_top E hn .left S0 1
    have y3 : Clear p.scale fun j => lw p ω h m n .left .start .start j + 1 - (targetAt (p.finite j ω) n + ε * rimLen (p.finite j ω) n - hi j + 1) :=
      x2.congr (hq.mono fun j hj => by linarith [hj.1])
    refine ⟨C.max (C.addc (C.sub ku (up_of H A.khi)) 1) (C.const 0), C.min (C.addc (C.sub ku (up_of H A.klo)) 1) (C.addc kL 1), ?_, ?_, fun t u W => ?_, fun t u W => ?_⟩
    · exact ((A.len.min P y1).min P (y3.min P y2)).congr (.of_forall fun j => by omega)
    · exact (y1.min P y2).congr (.of_forall fun j => by omega)
    · refine Clear.congr (Clear.min P (y := fun j => lw p ω h m n .left t u j + 1 - (targetAt (p.finite j ω) n + ε * rimLen (p.finite j ω) n - hi j + 1)) ?_ (lw_top E hn .left W 1))
        (.of_forall fun j => by omega)
      by_cases h0 : ∀ᶠ j in atTop, lw p ω h m n .left t u j = lw p ω h m n .left .start .start j
      · exact y3.congr (h0.mono fun j hj => by rw [hj])
      · exact (gL E H W h0 (C₁.sub kN A.khi) (-1)).1.congr (.of_forall fun j => by ring)
    · by_cases h0 : ∀ᶠ j in atTop, lw p ω h m n .left t u j = lw p ω h m n .left .start .start j
      · exact .inl (h0.mono fun j hj => by dsimp only; omega)
      · refine (Clear.min P ((gL E H W h0 (C₁.sub kN A.klo) (-1)).2) (lows_clear (s := .left) E hn S0 W)).congr (.of_forall fun j => ?_)
        rw [neg_one_mul]; omega
end start

end CriticalFK.P2254
