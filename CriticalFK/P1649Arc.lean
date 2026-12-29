import CriticalFK.P1649Own
import CriticalFK.P1649Num

/-! P1649: which labels lie on an arc of the rim between two marked places, and in which order. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P1649
open I01 S08 P965 P873 P1514

/-- `v` stands at the place `y` of the rim, taken modulo the length. -/
def RimZ (x : PalmSample) (n : S12.Address) (y : ℤ) (v : ℕ) : Prop := ∃ p : ℕ, (p : ℤ) = y % rimLen x n ∧ Rim x n p v

def Lab6 (c : Fin 6) (x : PalmSample) (n : S12.Address) (v : ℕ) (g : ℤ) : Prop :=
  match c with
  | 0 => IsT x n 0 v
  | 1 => IsA x n 0 v
  | 2 | 3 => ∃ k : ℕ, (k : ℤ) = g ∧ On x n 0 .left k v
  | 4 | 5 => ∃ k : ℕ, (k : ℤ) = g ∧ On x n 0 .right k v

theorem Start.num {x : PalmSample} {n : S12.Address} {R T S v : ℕ} (F : Start x n R T S) {y : ℤ} (h0 : 0 ≤ y) (h1 : y ≤ R) (hT : 0 < T)
    (hS : y < R ∨ 0 < S) (h : RimZ x n y v) :
    ∃ c g, Num c R T S (sideLen x n 0 .left) (sideLen x n 0 .right) g y ∧ Lab6 c x n v g := by
  obtain ⟨p, hp, h⟩ := h
  rw [F.rim_eq] at hp
  have hp' := F.lt h
  have e : (p : ℤ) = y ∨ (p = 0 ∧ y = R) := by
    rcases h1.lt_or_eq with h1 | h1
    · rw [Int.emod_eq_of_lt h0 h1] at hp; exact .inl hp
    · rw [h1, Int.emod_self] at hp; exact .inr ⟨by omega, h1⟩
  rcases F.place h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨g, a, b, c | c⟩ | ⟨g, a, b, c | c⟩
  · exact ⟨0, 0, by simp only [Num]; omega, b⟩
  · exact ⟨1, 0, by simp only [Num]; omega, b⟩
  · rcases e with e | e
    · exact ⟨2, g, by simp only [Num]; omega, g, rfl, a⟩
    · exact ⟨3, g, by simp only [Num]; omega, g, rfl, a⟩
  · exact ⟨3, g, by simp only [Num]; omega, g, rfl, a⟩
  · exact ⟨4, g, by simp only [Num]; omega, g, rfl, a⟩
  · rcases e with e | e
    · exact ⟨5, g, by simp only [Num]; omega, g, rfl, a⟩
    · exact ⟨4, g, by simp only [Num]; omega, g, rfl, a⟩

theorem Start.zed {x : PalmSample} {n : S12.Address} {R T S v : ℕ} (F : Start x n R T S) {y g : ℤ} (h0 : 0 ≤ y) (h1 : y ≤ R) {c : Fin 6}
    (hn : Num c R T S (sideLen x n 0 .left) (sideLen x n 0 .right) g y) (h : Lab6 c x n v g) : RimZ x n y v := by
  have key : ∀ q : ℕ, Rim x n (q % R) v → (q : ℤ) % R = y % R → RimZ x n y v := fun q a b =>
    ⟨q % R, by rw [F.rim_eq, ← b]; push_cast; rfl, a⟩
  have hT := F.hT; have hS := F.hS
  fin_cases c
  · change y = T at hn
    exact key T (by rw [Nat.mod_eq_of_lt F.hT]; exact (F.tgt v).1 h) (by rw [hn])
  · change y = S at hn
    exact key S (by rw [Nat.mod_eq_of_lt F.hS]; exact (F.act v).1 h) (by rw [hn])
  · obtain ⟨a, b, e⟩ : 0 ≤ g ∧ g < _ ∧ g + y + 1 = T := hn
    obtain ⟨k, rfl, h⟩ : ∃ k : ℕ, (k : ℤ) = g ∧ On x n 0 .left k v := h
    refine key _ ((F.left _ _).1 h).2 ?_
    rw [show ((T + R - 1 - k : ℕ) : ℤ) = y + R by omega, Int.add_emod_right]
  · obtain ⟨a, b, e⟩ : 0 ≤ g ∧ g < _ ∧ g + y + 1 = R + T := hn
    obtain ⟨k, rfl, h⟩ : ∃ k : ℕ, (k : ℤ) = g ∧ On x n 0 .left k v := h
    refine key _ ((F.left _ _).1 h).2 ?_
    rw [show ((T + R - 1 - k : ℕ) : ℤ) = y by omega]
  · obtain ⟨a, b, e⟩ : 0 ≤ g ∧ g < _ ∧ y = T + 1 + g := hn
    obtain ⟨k, rfl, h⟩ : ∃ k : ℕ, (k : ℤ) = g ∧ On x n 0 .right k v := h
    refine key _ ((F.right _ _).1 h).2 ?_
    rw [show ((T + 1 + k : ℕ) : ℤ) = y by omega]
  · obtain ⟨a, b, e⟩ : 0 ≤ g ∧ g < _ ∧ y + R = T + 1 + g := hn
    obtain ⟨k, rfl, h⟩ : ∃ k : ℕ, (k : ℤ) = g ∧ On x n 0 .right k v := h
    refine key _ ((F.right _ _).1 h).2 ?_
    rw [show ((T + 1 + k : ℕ) : ℤ) = y + R by omega, Int.add_emod_right]

theorem Start.zuniq {x : PalmSample} {n : S12.Address} {R T S v : ℕ} (F : Start x n R T S) {y y' : ℤ} (h : RimZ x n y v) (h' : RimZ x n y' v)
    (h1 : y - y' < R) (h2 : y' - y < R) : y = y' := by
  obtain ⟨p, hp, h⟩ := h; obtain ⟨p', hp', h'⟩ := h'
  obtain rfl := F.inj h h'
  rw [F.rim_eq] at hp hp'
  have h3 : (y - y') % R = 0 := Int.emod_eq_zero_of_dvd (Int.ModEq.dvd (show y' % R = y % R by rw [← hp, ← hp']))
  obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h3
  have hR : (0 : ℤ) < R := by have := F.hT; omega
  have : k = 0 := by
    have a1 : (R : ℤ) * k < R * 1 := by rw [← hk]; linarith
    have a2 : (R : ℤ) * (-1) < R * k := by rw [← hk]; linarith
    have := lt_of_mul_lt_mul_left a1 hR.le; have := lt_of_mul_lt_mul_left a2 hR.le; omega
  rw [this, mul_zero] at hk; omega

variable {X : ℕ → PalmSample} {P : ℕ → ℝ} {h : ℕ} {m : MosaicMarks} {N : Set S12.Address} {n : S12.Address} {A B : ℕ → ℤ} {v v' : ℕ → ℕ}

/-- Bounds of an arc of the rim which has every slot at most once. -/
structure Arc (X : ℕ → PalmSample) (P : ℕ → ℝ) (h : ℕ) (m : MosaicMarks) (n : S12.Address) (A B : ℕ → ℤ) : Prop where
  first : RimM X P h m n A
  last : RimM X P h m n B
  num : ∀ᶠ j in atTop, 0 ≤ A j ∧ B j ≤ rimLen (X j) n + 1 ∧ B j ≤ A j + rimLen (X j) n ∧ (B j ≤ rimLen (X j) n ∨ 0 < sourceAt (X j) n)

/-- `v` is at a place of the arc, in the class `c`. -/
def InC (X : ℕ → PalmSample) (n : S12.Address) (A B : ℕ → ℤ) (c : Fin 6) (v : ℕ → ℕ) (j : ℕ) : Prop :=
  ∃ y g, A j ≤ y ∧ y < B j ∧ Num c (rimLen (X j) n) (targetAt (X j) n) (sourceAt (X j) n) (sideLen (X j) n 0 .left) (sideLen (X j) n 0 .right) g y ∧
    Lab6 c (X j) n (v j) g

theorem inC_settles (C : Ctx X P h m N) (hn : n ∈ N) (Q : Arc X P h m n A B) (L : Loc X P h m n .start v) (c : Fin 6) :
    Settles (InC X n A B c v) := by
  have F := C.start hn
  -- heights in front of a marked place
  have l0 : ∀ {Y}, RimM X P h m n Y → Settles fun j => ∃ g : ℕ, (g : ℤ) < targetAt (X j) n - Y j ∧ On (X j) n 0 .left g (v j) := fun {Y} H => by
    rcases H.lt C (C.target hn) with q | q
    · exact (L.on .left _ (((H.fall C hn).1 q).1.add 1)).congr (.of_forall fun j => by
        rw [show targetAt (X j) n - 1 - Y j + 1 = targetAt (X j) n - Y j by ring]; exact .rfl)
    · exact .inr (q.mono fun j q ⟨g, a, _⟩ => by omega)
  have l1 : ∀ {Y}, RimM X P h m n Y → Settles fun j => ∃ g : ℕ, (g : ℤ) < rimLen (X j) n + targetAt (X j) n - Y j ∧ On (X j) n 0 .left g (v j) := fun {Y} H => by
    rcases (C.target hn).lt C H with q | q
    · exact (L.on .left _ (((H.fall C hn).2 q).1.add 1)).congr (.of_forall fun j => by
        rw [show rimLen (X j) n + targetAt (X j) n - 1 - Y j + 1 = rimLen (X j) n + targetAt (X j) n - Y j by ring]; exact .rfl)
    · refine (L.side C hn isCut_start .left).congr ((F.and q).mono fun j ⟨⟨_, R, T, S, F⟩, q⟩ => ⟨fun ⟨g, _, a⟩ => ⟨g, a⟩, fun ⟨g, a⟩ => ⟨g, ?_, a⟩⟩)
      have a1 : g < sideLen (X j) n 0 .left := a.len
      have := F.len; have := F.rim_eq; omega
  have r0 : ∀ {Y}, RimM X P h m n Y → Settles fun j => ∃ g : ℕ, (g : ℤ) < Y j - targetAt (X j) n - 1 ∧ On (X j) n 0 .right g (v j) := fun {Y} H => by
    rcases (C.target hn).lt C H with q | q
    · exact L.on .right _ ((H.fall C hn).2 q).2
    · exact .inr (q.mono fun j q ⟨g, a, _⟩ => by omega)
  have r1 : ∀ {Y}, RimM X P h m n Y → Settles fun j => ∃ g : ℕ, (g : ℤ) < rimLen (X j) n + Y j - targetAt (X j) n - 1 ∧ On (X j) n 0 .right g (v j) := fun {Y} H => by
    rcases H.lt C (C.target hn) with q | q
    · exact L.on .right _ ((H.fall C hn).1 q).2
    · refine (L.side C hn isCut_start .right).congr ((F.and q).mono fun j ⟨⟨_, R, T, S, F⟩, q⟩ => ⟨fun ⟨g, _, a⟩ => ⟨g, a⟩, fun ⟨g, a⟩ => ⟨g, ?_, a⟩⟩)
      have a1 : g < sideLen (X j) n 0 .right := a.len
      have := F.len; have := F.rim_eq; omega
  fin_cases c
  · refine (L.tgt.and ((Q.first.lt C ((C.target hn).add 1)).and ((C.target hn).lt C Q.last))).congr (.of_forall fun j => ?_)
    constructor
    · rintro ⟨y, g, a, b, c, d⟩
      change y = targetAt (X j) n at c
      exact ⟨d, by omega, by omega⟩
    · rintro ⟨d, a, b⟩; exact ⟨targetAt (X j) n, 0, by omega, b, rfl, d⟩
  · refine (L.act.and ((Q.first.lt C ((C.source hn).add 1)).and ((C.source hn).lt C Q.last))).congr (.of_forall fun j => ?_)
    constructor
    · rintro ⟨y, g, a, b, c, d⟩
      change y = sourceAt (X j) n at c
      exact ⟨d, by omega, by omega⟩
    · rintro ⟨d, a, b⟩; exact ⟨sourceAt (X j) n, 0, by omega, b, rfl, d⟩
  · refine ((l0 Q.first).and (l0 Q.last).not).congr (F.mono fun j ⟨H, _⟩ => ?_)
    constructor
    · rintro ⟨y, g, a, b, ⟨c1, c2, c3⟩, k, rfl, d⟩
      exact ⟨⟨k, by omega, d⟩, fun ⟨g', e, f⟩ => by have := (d.uniq H f).2; omega⟩
    · rintro ⟨⟨g, a, b⟩, c⟩
      have a1 : g < sideLen (X j) n 0 .left := b.len
      exact ⟨targetAt (X j) n - 1 - g, g, by omega, by by_contra hh; exact c ⟨g, by omega, b⟩, ⟨by omega, by omega, by omega⟩, g, rfl, b⟩
  · refine ((l1 Q.first).and (l1 Q.last).not).congr (F.mono fun j ⟨H, _⟩ => ?_)
    constructor
    · rintro ⟨y, g, a, b, ⟨c1, c2, c3⟩, k, rfl, d⟩
      exact ⟨⟨k, by omega, d⟩, fun ⟨g', e, f⟩ => by have := (d.uniq H f).2; omega⟩
    · rintro ⟨⟨g, a, b⟩, c⟩
      have a1 : g < sideLen (X j) n 0 .left := b.len
      exact ⟨rimLen (X j) n + targetAt (X j) n - 1 - g, g, by omega, by by_contra hh; exact c ⟨g, by omega, b⟩, ⟨by omega, by omega, by omega⟩, g, rfl, b⟩
  · refine ((r0 Q.last).and (r0 Q.first).not).congr (F.mono fun j ⟨H, _⟩ => ?_)
    constructor
    · rintro ⟨y, g, a, b, ⟨c1, c2, c3⟩, k, rfl, d⟩
      exact ⟨⟨k, by omega, d⟩, fun ⟨g', e, f⟩ => by have := (d.uniq H f).2; omega⟩
    · rintro ⟨⟨g, a, b⟩, c⟩
      have a1 : g < sideLen (X j) n 0 .right := b.len
      exact ⟨targetAt (X j) n + 1 + g, g, by by_contra hh; exact c ⟨g, by omega, b⟩, by omega, ⟨by omega, by omega, by omega⟩, g, rfl, b⟩
  · refine ((r1 Q.last).and (r1 Q.first).not).congr (F.mono fun j ⟨H, _⟩ => ?_)
    constructor
    · rintro ⟨y, g, a, b, ⟨c1, c2, c3⟩, k, rfl, d⟩
      exact ⟨⟨k, by omega, d⟩, fun ⟨g', e, f⟩ => by have := (d.uniq H f).2; omega⟩
    · rintro ⟨⟨g, a, b⟩, c⟩
      have a1 : g < sideLen (X j) n 0 .right := b.len
      exact ⟨targetAt (X j) n + 1 + g - rimLen (X j) n, g, by by_contra hh; exact c ⟨g, by omega, b⟩, by omega, ⟨by omega, by omega, by omega⟩, g, rfl, b⟩

/-- Facts at a late stage for an arc. -/
theorem Arc.late (C : Ctx X P h m N) (hn : n ∈ N) (Q : Arc X P h m n A B) : ∀ᶠ j in atTop, Alive (X j) n ∧ ∃ R T S, Start (X j) n R T S ∧
    0 < T ∧ 0 ≤ A j ∧ B j ≤ R + 1 ∧ B j ≤ A j + R ∧ (B j ≤ R ∨ 0 < S) := by
  filter_upwards [C.start hn, Q.num, (C.tgt n hn).1.eventually_gt_atTop 0] with j ⟨H, R, T, S, F⟩ a b
  rw [F.rim_eq, F.src_eq] at a; rw [F.tgt_eq] at b
  exact ⟨H, R, T, S, F, by omega, a.1, a.2.1, a.2.2.1, by omega⟩

/-- The class of a label on an arc settles. -/
theorem Arc.cls (C : Ctx X P h m N) (hn : n ∈ N) (Q : Arc X P h m n A B) (L : Loc X P h m n .start v) :
    (∀ᶠ j in atTop, ¬ ∃ y, A j ≤ y ∧ y < B j ∧ RimZ (X j) n y (v j)) ∨ ∃ c, ∀ᶠ j in atTop, InC X n A B c v j := by
  by_cases hc : ∃ c, ∀ᶠ j in atTop, InC X n A B c v j
  · exact .inr hc
  · refine .inl ?_
    have : ∀ᶠ j in atTop, ∀ c, ¬ InC X n A B c v j := eventually_all.2 fun c =>
      (inC_settles C hn Q L c).resolve_left fun h => hc ⟨c, h⟩
    filter_upwards [this, Q.late C hn] with j a ⟨H, R, T, S, F, b1, b2, b3, b4, b5⟩ ⟨y, c1, c2, c3⟩
    obtain ⟨c, g, d1, d2⟩ := F.num (by omega) (by omega) b1 (by omega) c3
    exact a c ⟨y, g, c1, c2, by rw [F.rim_eq, F.tgt_eq, F.src_eq]; exact d1, d2⟩

theorem Arc.mem (C : Ctx X P h m N) (hn : n ∈ N) (Q : Arc X P h m n A B) (L : Loc X P h m n .start v) :
    Settles fun j => ∃ y, A j ≤ y ∧ y < B j ∧ RimZ (X j) n y (v j) := by
  rcases Q.cls C hn L with H | ⟨c, H⟩
  · exact .inr H
  · refine .inl ?_
    filter_upwards [H, Q.late C hn] with j ⟨y, g, a1, a2, a3, a4⟩ ⟨H, R, T, S, F, b1, b2, b3, b4, b5⟩
    rw [F.rim_eq, F.tgt_eq, F.src_eq] at a3
    exact ⟨y, a1, a2, F.zed (by omega) (by omega) a3 a4⟩

/-- **The order of two labels on an arc settles.** -/
theorem Arc.order (C : Ctx X P h m N) (hn : n ∈ N) (Q : Arc X P h m n A B) (L : Loc X P h m n .start v) (L' : Loc X P h m n .start v')
    (p1 : Pair X P h m n .start v v') (p2 : Pair X P h m n .start v' v) :
    Settles fun j => ∃ y y', A j ≤ y ∧ y < B j ∧ A j ≤ y' ∧ y' < B j ∧ y < y' ∧ RimZ (X j) n y (v j) ∧ RimZ (X j) n y' (v' j) := by
  rcases Q.cls C hn L with H | ⟨c, H⟩
  · exact .inr (H.mono fun j h ⟨y, y', a, b, _, _, _, c, _⟩ => h ⟨y, a, b, c⟩)
  rcases Q.cls C hn L' with H' | ⟨c', H'⟩
  · exact .inr (H'.mono fun j h ⟨y, y', _, _, a, b, _, _, c⟩ => h ⟨y', a, b, c⟩)
  -- the two places are unique
  have key : ∀ (o : ℕ → Prop), Settles o → (∀ᶠ j in atTop, ∀ y g y' g', A j ≤ y → y < B j → A j ≤ y' → y' < B j →
      Num c (rimLen (X j) n) (targetAt (X j) n) (sourceAt (X j) n) (sideLen (X j) n 0 .left) (sideLen (X j) n 0 .right) g y → Lab6 c (X j) n (v j) g →
      Num c' (rimLen (X j) n) (targetAt (X j) n) (sourceAt (X j) n) (sideLen (X j) n 0 .left) (sideLen (X j) n 0 .right) g' y' → Lab6 c' (X j) n (v' j) g' →
      (y < y' ↔ o j)) → Settles fun j => ∃ y y', A j ≤ y ∧ y < B j ∧ A j ≤ y' ∧ y' < B j ∧ y < y' ∧ RimZ (X j) n y (v j) ∧ RimZ (X j) n y' (v' j) := by
    intro o ho hk
    refine ho.congr ?_
    filter_upwards [hk, H, H', Q.late C hn] with j hk ⟨y, g, a1, a2, a3, a4⟩ ⟨y', g', a1', a2', a3', a4'⟩ ⟨H, R, T, S, F, b1, b2, b3, b4, b5⟩
    rw [← hk y g y' g' a1 a2 a1' a2' a3 a4 a3' a4']
    rw [F.rim_eq, F.tgt_eq, F.src_eq] at a3 a3'
    have z := F.zed (by omega) (by omega) a3 a4
    have z' := F.zed (by omega) (by omega) a3' a4'
    constructor
    · rintro ⟨w, w', c1, c2, c3, c4, c5, c6, c7⟩
      rw [F.zuniq z c6 (by omega) (by omega), F.zuniq z' c7 (by omega) (by omega)]; exact c5
    · intro hh; exact ⟨y, y', a1, a2, a1', a2', hh, z, z'⟩
  by_cases hc : c = c'
  swap
  · have ho := (C.source hn).lt C (C.target hn)
    have : ∃ e : Bool, ∀ᶠ j in atTop, ∀ g y g' y' : ℤ, A j ≤ y → y < B j → A j ≤ y' → y' < B j →
        Num c (rimLen (X j) n) (targetAt (X j) n) (sourceAt (X j) n) (sideLen (X j) n 0 .left) (sideLen (X j) n 0 .right) g y →
        Num c' (rimLen (X j) n) (targetAt (X j) n) (sourceAt (X j) n) (sideLen (X j) n 0 .left) (sideLen (X j) n 0 .right) g' y' →
        (y < y' ↔ e = true) := by
      have : ∀ o : Prop, (∀ᶠ j in atTop, (sourceAt (X j) n < targetAt (X j) n ↔ o)) → ∃ e : Bool, ∀ᶠ j in atTop, ∀ g y g' y' : ℤ, A j ≤ y → y < B j → A j ≤ y' → y' < B j →
        Num c (rimLen (X j) n) (targetAt (X j) n) (sourceAt (X j) n) (sideLen (X j) n 0 .left) (sideLen (X j) n 0 .right) g y →
        Num c' (rimLen (X j) n) (targetAt (X j) n) (sourceAt (X j) n) (sideLen (X j) n 0 .left) (sideLen (X j) n 0 .right) g' y' →
        (y < y' ↔ e = true) := by
        intro o ho
        obtain ⟨e, he⟩ := num_order c c' hc o (em o)
        refine ⟨e, ?_⟩
        filter_upwards [ho, Q.late C hn] with j ho ⟨H, R, T, S, F, b1, b2, b3, b4, b5⟩ g y g' y' a1 a2 a1' a2' a3 a3'
        rw [F.rim_eq, F.tgt_eq, F.src_eq] at a3 a3'
        rw [F.tgt_eq, F.src_eq] at ho
        have := F.hT; have := F.hS; have := F.len; have := F.cyc
        exact he _ _ _ _ _ g y g' y' ho (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) a3 a3'
      rcases ho with ho | ho
      · exact this True (ho.mono fun _ h => iff_true_intro h)
      · exact this False (ho.mono fun _ h => iff_false_intro h)
    obtain ⟨e, he⟩ := this
    exact key (fun _ => e = true) (.const _) (he.mono fun j h y g y' g' a1 a2 a3 a4 a5 _ a6 _ => h g y g' y' a1 a2 a3 a4 a5 a6)
  subst hc
  have A0 := C.alive n hn
  fin_cases c
  · exact key (fun _ => False) (.const _) (.of_forall fun j y g y' g' _ _ _ _ a _ b _ => by
      change y = _ at a; change y' = _ at b; exact iff_false_intro (by omega))
  · exact key (fun _ => False) (.const _) (.of_forall fun j y g y' g' _ _ _ _ a _ b _ => by
      change y = _ at a; change y' = _ at b; exact iff_false_intro (by omega))
  · refine key _ (p2 .left) (A0.mono fun j H => ?_)
    rintro y g y' g' - - - - ⟨a1, a2, a3⟩ ⟨k, rfl, a4⟩ ⟨b1, b2, b3⟩ ⟨k', rfl, b4⟩
    exact ⟨fun _ => ⟨k', k, by omega, b4, a4⟩, fun ⟨i, i', c1, c2, c3⟩ => by have := (b4.uniq H c2).2; have := (a4.uniq H c3).2; omega⟩
  · refine key _ (p2 .left) (A0.mono fun j H => ?_)
    rintro y g y' g' - - - - ⟨a1, a2, a3⟩ ⟨k, rfl, a4⟩ ⟨b1, b2, b3⟩ ⟨k', rfl, b4⟩
    exact ⟨fun _ => ⟨k', k, by omega, b4, a4⟩, fun ⟨i, i', c1, c2, c3⟩ => by have := (b4.uniq H c2).2; have := (a4.uniq H c3).2; omega⟩
  · refine key _ (p1 .right) (A0.mono fun j H => ?_)
    rintro y g y' g' - - - - ⟨a1, a2, a3⟩ ⟨k, rfl, a4⟩ ⟨b1, b2, b3⟩ ⟨k', rfl, b4⟩
    exact ⟨fun _ => ⟨k, k', by omega, a4, b4⟩, fun ⟨i, i', c1, c2, c3⟩ => by have := (a4.uniq H c2).2; have := (b4.uniq H c3).2; omega⟩
  · refine key _ (p1 .right) (A0.mono fun j H => ?_)
    rintro y g y' g' - - - - ⟨a1, a2, a3⟩ ⟨k, rfl, a4⟩ ⟨b1, b2, b3⟩ ⟨k', rfl, b4⟩
    exact ⟨fun _ => ⟨k, k', by omega, a4, b4⟩, fun ⟨i, i', c1, c2, c3⟩ => by have := (a4.uniq H c2).2; have := (b4.uniq H c3).2; omega⟩

end CriticalFK.P1649
