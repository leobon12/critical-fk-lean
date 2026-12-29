import CriticalFK.P2256Cuts

/-! P2256, part 3: sharper ends of the arcs of `P2254Step`. The two ends of an arc on a side are equal to a least length of the side or far from it, on either side of it (`QA`; `P2254.QS` has one half), and never the length to which a later jump of this side leads; an arc on a rim begins at 0 or far from 0,
and ends at the length of the rim or far from it (`QB`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2256
open I01 S08 P799 P965 P1153 P1374 P1645 P1647 P1680 P2254

section clear
variable {P : ℕ → ℝ} {y y' : ℕ → ℤ}

theorem clear_max (hP : Tendsto P atTop atTop) (h : Clear P y) (h' : Clear P y') : Clear P fun j => max (y j) (y' j) := by
  have mix : ∀ {y y' : ℕ → ℤ}, (∀ᶠ j in atTop, y j ≤ 0) → (∃ c : ℝ, 0 < c ∧ Tendsto (fun j => (y' j : ℝ) / P j) atTop (𝓝 c)) → Clear P fun j => max (y j) (y' j) := by
    rintro y y' h1 ⟨c, hc, h2⟩
    refine .inr ⟨c, hc, h2.congr' ?_⟩
    filter_upwards [h1, h2.eventually_const_lt hc, hP.eventually_gt_atTop 0] with j k1 k2 k3
    have : (0:ℝ) < y' j := by rwa [lt_div_iff₀ k3, zero_mul] at k2
    have : 0 < y' j := by exact_mod_cast this
    rw [max_eq_right (by omega)]
  rcases h with h | ⟨c, hc, h⟩ <;> rcases h' with h' | ⟨c', hc', h'⟩
  · exact .inl (by filter_upwards [h, h'] with j a b using max_le a b)
  · exact mix h ⟨c', hc', h'⟩
  · exact (mix h' ⟨c, hc, h⟩).congr (.of_forall fun j => max_comm _ _)
  · refine .inr ⟨_, lt_max_of_lt_left hc, (h.max h').congr' ((hP.eventually_gt_atTop 0).mono fun j hj => ?_)⟩
    rw [max_div_div_right hj.le]; push_cast; rfl

theorem clear_const {c : ℤ} (hc : c ≤ 0) : Clear P fun _ => c := .inl (.of_forall fun _ => hc)

/-- If the reading is never 0, one more does not matter. -/
theorem clear_succ (hP : Tendsto P atTop atTop) (h : Clear P y) (h0 : ∀ᶠ j in atTop, y j ≠ 0) : Clear P fun j => y j + 1 := by
  rcases h with h | ⟨c, hc, h⟩
  · exact .inl (by filter_upwards [h, h0] with j a b; omega)
  · exact .addc hP hc h 1

theorem clear_or (hP : Tendsto P atTop atTop) (h : Clear P y) : (∀ᶠ j in atTop, y j ≤ 0) ∨ ∀ᶠ j in atTop, 0 < y j := by
  refine h.imp id fun ⟨c, hc, h⟩ => ?_
  filter_upwards [h.eventually_const_lt hc, hP.eventually_gt_atTop 0] with j k2 k3
  have : (0:ℝ) < y j := by rwa [lt_div_iff₀ k3, zero_mul] at k2
  exact_mod_cast this

theorem ne_zero_of (hP : Tendsto P atTop atTop) (h : Tame P y) (h0 : ¬ Fixed y) : ∀ᶠ j in atTop, y j ≠ 0 := by
  rcases h with h | ⟨c, hc, h⟩
  · exact (h0 h).elim
  · filter_upwards [h.eventually_ne hc, hP.eventually_gt_atTop 0] with j k1 k2 k3
    rw [k3] at k1; simp at k1
end clear

/-- Arcs which are empty from some size on may be left out. -/
theorem runs_trim {Q Q' : (ℕ → ℤ) → (ℕ → ℤ) → Prop} {τ : ℤ} {R : ℕ → ℤ → ℤ → Prop} (H : Runs Q τ R) (hQ : ∀ lo hi, Q lo hi → (∀ᶠ j in atTop, hi j ≤ lo j) ∨ Q' lo hi) : Runs Q' τ R := by
  obtain ⟨L, h1, h2⟩ := H
  refine ⟨L.filter fun a => Q' a.1 a.2.1, fun a ha => by simpa using (List.mem_filter.1 ha).2, ?_⟩
  have h3 : ∀ᶠ j in atTop, ∀ a ∈ L, ¬ Q' a.1 a.2.1 → a.2.1 j ≤ a.1 j := by
    clear h2
    induction L with
    | nil => simp
    | cons a L ih =>
      have h4 : ∀ᶠ j in atTop, ¬ Q' a.1 a.2.1 → a.2.1 j ≤ a.1 j := by
        rcases hQ _ _ (h1 a List.mem_cons_self) with h | h
        · exact h.mono fun j hj _ => hj
        · exact .of_forall fun j hj => (hj h).elim
      filter_upwards [h4, ih fun b hb => h1 b (List.mem_cons_of_mem _ hb)] with j k1 k2 b hb
      rcases List.mem_cons.1 hb with rfl | hb
      exacts [k1, k2 b hb]
  filter_upwards [h2, h3] with j k1 k2 h d
  rw [k1]
  constructor
  · rintro ⟨a, ha, u1, u2, u3⟩
    refine ⟨a, List.mem_filter.2 ⟨ha, ?_⟩, u1, u2, u3⟩
    simp only [decide_eq_true_eq]
    by_contra hn
    have := k2 a ha hn
    omega
  · rintro ⟨a, ha, u⟩
    exact ⟨a, (List.mem_filter.1 ha).1, u⟩

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n₁ n' : S12.Address} {h : ℕ} {lo hi : ℕ → ℤ}

/-- Ends of an arc on the side `s` at the cut `t`. -/
structure QA (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (n : S12.Address) (s : F14.Side) (t : MosaicTime) (lo hi : ℕ → ℤ) : Prop where
  base : QS p ω h m n s lo hi
  up : ∀ t u, Wn p ω h m n t u → Clear p.scale fun j => lo j - lw p ω h m n s t u j - 1
  dn : ∀ t u, Wn p ω h m n t u → Clear p.scale fun j => lw p ω h m n s t u j + 1 - hi j
  land : ∀ i, Turn p ω h m n s i → (∀ᶠ j in atTop, stp p ω h m n t j ≤ stp p ω h m n (.beforeJump i) j) →
    ∀ᶠ j in atTop, lo j ≠ lw p ω h m n s (.afterJump i) (.afterJump i) j + 1 ∧ hi j ≠ lw p ω h m n s (.afterJump i) (.afterJump i) j + 1

/-- Ends of an arc on the rim of a bridge child. -/
structure QB (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (n₁ n : S12.Address) (lo hi : ℕ → ℤ) : Prop where
  base : QR p ω h m n₁ n lo hi
  low : Clear p.scale lo
  up : Clear p.scale fun j => rimLen (p.finite j ω) n - hi j
  ne : ∀ᶠ j in atTop, lo j < hi j

variable (E : Gem p ω h m)
include E

/-- **Later cuts.** -/
theorem QA.move (hn : Here p ω n) {s : F14.Side} {t t' : MosaicTime} (A : QA p ω h m n s t lo hi) (W : Wn p ω h m n t t') :
    QA p ω h m n s t' lo fun j => min (hi j) (lw p ω h m n s t t' j + 1) := by
  have P := E.gen.scale
  refine ⟨A.base.move E.gen hn W, A.up, fun t₁ u₁ W₁ => ?_, fun i J hle => ?_⟩
  · exact (clear_max P (A.dn _ _ W₁) (lows_clear (s := s) E.gen hn W₁ W)).congr (.of_forall fun j => by omega)
  · filter_upwards [A.land i J (by filter_upwards [W.le, hle] with j a b using a.trans b), land_ne E hn W J hle] with j k1 k2
    exact ⟨k1.1, by omega⟩

/-- **The end of a sweep.** -/
theorem QA.sweep (hn : Here p ω n) (s : F14.Side) {t u : MosaicTime} (W : Wn p ω h m n t u) :
    QA p ω h m n s u (fun j => lw p ω h m n s t u j + 1) fun j => lw p ω h m n s u u j + 1 := by
  have U : Wn p ω h m n u u := .one W.lst
  refine ⟨QS.sweep E.gen hn s W, fun t₁ u₁ W₁ => ?_, fun t₁ u₁ W₁ => ?_, fun i J hle => ?_⟩
  · exact (lows_clear (s := s) E.gen hn W W₁).congr (.of_forall fun j => by ring)
  · exact (lows_clear (s := s) E.gen hn W₁ U).congr (.of_forall fun j => by ring)
  · filter_upwards [land_ne E hn W J hle, land_ne E hn U J hle] with j k1 k2
    omega

/-- **The rim of a child.** -/
theorem QA.child {s : F14.Side} {t : MosaicTime} (A : QA p ω h m n s t lo hi) (hn' : Here p ω n') (H : Parent p ω h m n n') {b a : MosaicTime} (hb : IsCut h n b) (ha : IsCut h n a)
    (e : ∀ᶠ j in atTop, rimLen (p.finite j ω) n' = lw p ω h m n s b b j - lw p ω h m n s a a j - 2) :
    ((∀ᶠ j in atTop, min (lw p ω h m n s b b j - lo j + 1) (rimLen (p.finite j ω) n') ≤ max (lw p ω h m n s b b j - hi j + 1) 0) ∨
      QB p ω h m n n' (fun j => max (lw p ω h m n s b b j - hi j + 1) 0) (fun j => min (lw p ω h m n s b b j - lo j + 1) (rimLen (p.finite j ω) n'))) ∧
    ((∀ᶠ j in atTop, min (hi j - (lw p ω h m n s b b j - rimLen (p.finite j ω) n' + 1)) (rimLen (p.finite j ω) n') ≤ max (lo j - (lw p ω h m n s b b j - rimLen (p.finite j ω) n' + 1)) 0) ∨
      QB p ω h m n n' (fun j => max (lo j - (lw p ω h m n s b b j - rimLen (p.finite j ω) n' + 1)) 0)
      (fun j => min (hi j - (lw p ω h m n s b b j - rimLen (p.finite j ω) n' + 1)) (rimLen (p.finite j ω) n'))) := by
  have P := E.gen.scale
  obtain ⟨k1, k2⟩ := A.base.child E.gen hn' H hb ha e
  have c0 : Clear p.scale fun _ => (0:ℤ) := clear_const le_rfl
  have x1 := clear_max P (A.dn _ _ (.one hb)) c0
  have x2 := clear_max P ((A.up _ _ (.one ha)).subc P (a := 2) (by omega)) c0
  constructor
  · rcases clear_or P k1.len with h1 | h1
    · exact .inl (h1.mono fun j hj => by omega)
    · refine .inr ⟨k1, x1.congr (.of_forall fun j => by omega), x2.congr (e.mono fun j hj => by omega), h1.mono fun j hj => by omega⟩
  · rcases clear_or P k2.len with h1 | h1
    · exact .inl (h1.mono fun j hj => by omega)
    · refine .inr ⟨k2, x2.congr (e.mono fun j hj => by omega), x1.congr (.of_forall fun j => by omega), h1.mono fun j hj => by omega⟩

section start
variable (H : Parent p ω h m n₁ n)
include H

/-- An end of an arc of the rim and the source, up to the length of the rim. -/
theorem src_two {A : ℕ → ℤ} (hA : K0 p ω h m n₁ A) (z c : ℤ) (h1 : (∀ᶠ j in atTop, sourceAt (p.finite j ω) n = 0) → Clear p.scale fun j => A j + z * rimLen (p.finite j ω) n + c) :
    Clear p.scale fun j => A j + z * rimLen (p.finite j ω) n + c - sourceAt (p.finite j ω) n := by
  have C₁ := cls0 E.gen n₁
  by_cases h0 : ∀ᶠ j in atTop, sourceAt (p.finite j ω) n = 0
  · exact (h1 h0).congr (h0.mono fun j hj => by rw [hj]; ring)
  · exact (gS E.gen H h0 (C₁.addc (C₁.add hA ((H.rim E.gen.site.ready).zsmul z)) c)).2

theorem src_two' {A : ℕ → ℤ} (hA : K0 p ω h m n₁ A) (z c : ℤ) (h1 : (∀ᶠ j in atTop, sourceAt (p.finite j ω) n = 0) → Clear p.scale fun j => c + z * rimLen (p.finite j ω) n - A j) :
    Clear p.scale fun j => sourceAt (p.finite j ω) n + c + z * rimLen (p.finite j ω) n - A j := by
  have C₁ := cls0 E.gen n₁
  by_cases h0 : ∀ᶠ j in atTop, sourceAt (p.finite j ω) n = 0
  · exact (h1 h0).congr (h0.mono fun j hj => by rw [hj]; ring)
  · exact (gS E.gen H h0 (C₁.addc (C₁.add hA ((H.rim E.gen.site.ready).zsmul (-z))) (-c))).1.congr (.of_forall fun j => by ring)

/-- The length after a jump is not a place which was fixed before. -/
theorem land_off {s : F14.Side} {i : ℕ} (J : Turn p ω h m n s i) {A : ℕ → ℤ} (hA : K0 p ω h m n₁ A) (ρ : ℤ) :
    ∀ᶠ j in atTop, lw p ω h m n s (.afterJump i) (.afterJump i) j + ρ * targetAt (p.finite j ω) n - A j ≠ 0 := by
  have hn := H.here.2
  have C := cls0 E.gen n
  have h0 : ¬ ∀ᶠ j in atTop, lw p ω h m n s (.afterJump i) (.afterJump i) j = lw p ω h m n s .start .start j := fun he => by
    obtain ⟨j, q1, q2⟩ := (he.and (land_ne E hn (.one .start) J ((before_pos E hn J.before).mono fun j h => h.le))).exists
    exact q2 q1.symm
  obtain ⟨q, hq⟩ := tgt_eq E.gen hn
  have kT : K0 p ω h m n fun j => ρ * targetAt (p.finite j ω) n := Seen.zsmul
    (C.congr (C.sub (C.addc (C.add (.source n) (.low .start .start)) 1) (up_of H ((H.rim E.gen.site.ready).zsmul q))) (hq.mono fun j hj => hj.symm)) ρ
  have kL : K0 p ω h m n fun j => lw p ω h m n s (.afterJump i) (.afterJump i) j := .low J.after J.after
  exact ne_zero_of E.gen.scale (E.gen.tame n _ (C.sub (C.add kL kT) (up_of H hA))) fun h => h0 (low_near E.gen H hA (.one J.after) ρ h)

/-- **From the rim to the two sides at the start**, for arcs which are not empty. -/
theorem QB.start (A : QB p ω h m n₁ n lo hi) {ε : ℤ} (hε : ε = 0 ∨ ε = 1) :
    ((∀ᶠ j in atTop, max (lo j - (targetAt (p.finite j ω) n - ε * rimLen (p.finite j ω) n)) 0 < min (hi j - (targetAt (p.finite j ω) n - ε * rimLen (p.finite j ω) n)) (lw p ω h m n .right .start .start j + 1)) →
      QA p ω h m n .right .start (fun j => max (lo j - (targetAt (p.finite j ω) n - ε * rimLen (p.finite j ω) n)) 0)
        (fun j => min (hi j - (targetAt (p.finite j ω) n - ε * rimLen (p.finite j ω) n)) (lw p ω h m n .right .start .start j + 1))) ∧
    ((∀ᶠ j in atTop, max (targetAt (p.finite j ω) n + ε * rimLen (p.finite j ω) n - hi j + 1) 0 < min (targetAt (p.finite j ω) n + ε * rimLen (p.finite j ω) n - lo j + 1) (lw p ω h m n .left .start .start j + 1)) →
      QA p ω h m n .left .start (fun j => max (targetAt (p.finite j ω) n + ε * rimLen (p.finite j ω) n - hi j + 1) 0)
        fun j => min (targetAt (p.finite j ω) n + ε * rimLen (p.finite j ω) n - lo j + 1) (lw p ω h m n .left .start .start j + 1)) := by
  have C := cls0 E.gen n
  have C₁ := cls0 E.gen n₁
  have P := E.gen.scale
  have hn := H.here.2
  have S0 : Wn p ω h m n .start .start := .one .start
  have kN : K0 p ω h m n₁ fun j => ε * rimLen (p.finite j ω) n := (H.rim E.gen.site.ready).zsmul ε
  obtain ⟨q, hq⟩ := start_ev E.gen H
  have q0 : (∀ᶠ j in atTop, sourceAt (p.finite j ω) n = 0) → q = 0 := fun h0 => by obtain ⟨j, h1, h2⟩ := (h0.and hq).exists; exact h2.2.2.2.2 h1
  have pos : ∀ {s t u}, Wn p ω h m n t u → ∀ᶠ j in atTop, 0 < lw p ω h m n s t u j := fun {s t u} W => by
    obtain ⟨c, hc, k⟩ := E.gen.pos n s t u hn W
    filter_upwards [k.eventually_const_lt hc, P.eventually_gt_atTop 0] with j k2 k3
    have : (0:ℝ) < lw p ω h m n s t u j := by rwa [lt_div_iff₀ k3, zero_mul] at k2
    exact_mod_cast this
  have rng : ∀ᶠ j in atTop, 0 ≤ lo j ∧ lo j < hi j ∧ hi j ≤ rimLen (p.finite j ω) n := by filter_upwards [A.base.lo0, A.ne, A.base.hiN] with j a b c using ⟨a, b, c⟩
  obtain ⟨k1, k2⟩ := A.base.start E.gen H hε
  constructor
  · intro ne
    refine ⟨k1, fun t u W => ?_, fun t u W => ?_, fun i J hle => ?_⟩
    · refine (clear_max P (y := fun j => lo j - (targetAt (p.finite j ω) n - ε * rimLen (p.finite j ω) n) - lw p ω h m n .right t u j - 1) (y' := fun j => - lw p ω h m n .right t u j - 1) ?_ (.inl ((pos (s := .right) W).mono fun j hj => by dsimp only; omega))).congr (.of_forall fun j => by omega)
      by_cases h0 : ∀ᶠ j in atTop, lw p ω h m n .right t u j = lw p ω h m n .right .start .start j
      · refine (src_two E H A.base.klo (q + ε - 1) 0 fun hs => ?_).congr (by filter_upwards [h0, hq] with j a b; rw [a, b.1]; linear_combination (-1 : ℤ) * b.2.1)
        rcases hε with rfl | rfl
        · exact .inl (rng.mono fun j hj => by rw [q0 hs]; linarith [hj.1, hj.2.1, hj.2.2])
        · exact A.low.congr (.of_forall fun j => by rw [q0 hs]; ring)
      · exact (gL E.gen H W h0 (C₁.addc (C₁.add A.base.klo kN) (-1)) 1).2.congr (.of_forall fun j => by ring)
    · refine (clear_max P (y := fun j => lw p ω h m n .right t u j + 1 - (hi j - (targetAt (p.finite j ω) n - ε * rimLen (p.finite j ω) n))) ?_ (lows_clear (s := .right) E.gen hn W S0)).congr (.of_forall fun j => by omega)
      by_cases h0 : ∀ᶠ j in atTop, lw p ω h m n .right t u j = lw p ω h m n .right .start .start j
      · refine (src_two' E H A.base.khi (1 - q - ε) 0 fun hs => ?_).congr (by filter_upwards [h0, hq] with j a b; rw [a, b.1]; linear_combination b.2.1)
        rcases hε with rfl | rfl
        · exact A.up.congr (.of_forall fun j => by rw [q0 hs]; ring)
        · exact .inl (rng.mono fun j hj => by rw [q0 hs]; linarith [hj.1, hj.2.1, hj.2.2])
      · exact (gL E.gen H W h0 (C₁.addc (C₁.add A.base.khi kN) (-1)) 1).1.congr (.of_forall fun j => by ring)
    · filter_upwards [land_off E H J (C₁.addc (C₁.add A.base.klo kN) (-1)) 1, land_off E H J (C₁.addc (C₁.add A.base.khi kN) (-1)) 1, pos (s := .right) (.one J.after),
        land_ne E hn S0 J hle] with j a b c d
      rw [one_mul] at a b
      constructor <;> omega
  · intro ne
    refine ⟨k2, fun t u W => ?_, fun t u W => ?_, fun i J hle => ?_⟩
    · refine (clear_max P (y := fun j => targetAt (p.finite j ω) n + ε * rimLen (p.finite j ω) n - hi j - lw p ω h m n .left t u j) (y' := fun j => - lw p ω h m n .left t u j - 1) ?_ (.inl ((pos (s := .left) W).mono fun j hj => by dsimp only; omega))).congr (.of_forall fun j => by omega)
      by_cases h0 : ∀ᶠ j in atTop, lw p ω h m n .left t u j = lw p ω h m n .left .start .start j
      · refine (src_two' E H A.base.khi (ε - q) 1 fun hs => ?_).congr (by filter_upwards [h0, hq] with j a b; rw [a, b.1]; ring)
        rcases hε with rfl | rfl
        · exact .inl (rng.mono fun j hj => by rw [q0 hs]; linarith [hj.1, hj.2.1, hj.2.2])
        · exfalso
          obtain ⟨j, r1, r2, r3, r4⟩ := (ne.and (rng.and (hq.and hs))).exists
          have := r3.1
          rw [q0 hs, r4] at this
          omega
      · exact (gL E.gen H W h0 (C₁.sub kN A.base.khi) (-1)).2.congr (.of_forall fun j => by ring)
    · refine (clear_max P (y := fun j => lw p ω h m n .left t u j - targetAt (p.finite j ω) n - ε * rimLen (p.finite j ω) n + lo j) ?_ (lows_clear (s := .left) E.gen hn W S0)).congr (.of_forall fun j => by omega)
      by_cases h0 : ∀ᶠ j in atTop, lw p ω h m n .left t u j = lw p ω h m n .left .start .start j
      · refine (src_two E H A.base.klo (q - ε) (-1) fun hs => ?_).congr (by filter_upwards [h0, hq] with j a b; rw [a, b.1]; ring)
        rcases hε with rfl | rfl
        · exact (A.low.subc P (a := 1) (by omega)).congr (.of_forall fun j => by rw [q0 hs]; ring)
        · exact .inl (rng.mono fun j hj => by rw [q0 hs]; linarith [hj.1, hj.2.1, hj.2.2])
      · exact (gL E.gen H W h0 (C₁.sub kN A.base.klo) (-1)).1.congr (.of_forall fun j => by ring)
    · filter_upwards [land_off E H J (C₁.sub kN A.base.klo) (-1), land_off E H J (C₁.sub kN A.base.khi) (-1), pos (s := .left) (.one J.after),
        land_ne E hn S0 J hle] with j a b c d
      constructor <;> omega
end start

end CriticalFK.P2256
