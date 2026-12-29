import CriticalFK.P1738Marks

/-! P1738: **the cuts of one caller**, at one admissible sample. `V s t u` stands for the limit of a side minimum. If different times have different values and all
values cancel except the starting ones, then no item of the caller has a coefficient: take the one which ends last. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1738
open I01 S08 P965 P1645 P1681 P1682

variable {x : PalmSample} {P : ℝ} {h : ℕ} {m : MosaicMarks} {n : S12.Address} {V : F14.Side → MosaicTime → MosaicTime → ℝ}

/-- One admissible sample and the limits of the side values at the cuts of `n`. -/
structure Snap (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks) (n : S12.Address) (V : F14.Side → MosaicTime → MosaicTime → ℝ) : Prop where
  adm : finiteMosaicAdmissible x P h m
  pos : ∀ s t, IsCut h n t → V s t t ≠ 0
  same : ∀ s t t', IsCut h n t → IsCut h n t' → V s t t = V s t' t' → base x P h m n t = base x P h m n t' ∧ t.isJumpCut = t'.isJumpCut
  jump : ∀ (i : ℕ) r, (mosaicRequests h)[i]? = some r → r.address = n → r.isJump = true → ∃ s, ∀ (i' : ℕ) r', (mosaicRequests h)[i']? = some r' →
    r'.address = n → r'.isJump = true → base x P h m n (.beforeJump i') = base x P h m n (.beforeJump i) →
      V s (.beforeJump i') (.beforeJump i') ≠ V s (.afterJump i) (.afterJump i)

/-- Sum of the coefficients of the side readings on the side `s` with the value `X`. -/
def hit (V : F14.Side → MosaicTime → MosaicTime → ℝ) (s : F14.Side) (X : ℝ) (c : Lows) : ℤ :=
  (c.map fun q => if q.2.1 = s ∧ V q.2.1 q.2.2.1 q.2.2.2 = X then q.1 else 0).sum

theorem hit_append (s X) (c c' : Lows) : hit V s X (c ++ c') = hit V s X c + hit V s X c' := by simp [hit]

theorem hit_flat (s X) (l : List (ℤ × Item)) (f : ℤ × Item → Lows) : hit V s X (l.flatMap f) = (l.map fun q => hit V s X (f q)).sum := by
  induction l with
  | nil => rfl
  | cons q l ih => rw [List.flatMap_cons, hit_append, ih, List.map_cons, List.sum_cons]

theorem hit_both (s X) (a : ℤ) (t : MosaicTime) : hit V s X (atBoth a t) = if V s t t = X then a else 0 := by
  cases s <;> simp [hit, atBoth, at1]

/-- Coefficient of the values after the jump. -/
def after (h : ℕ) (e : ℤ) : Item → ℤ
  | .bridge _ => -e
  | .ring i => match (mosaicRequests h)[i]? with
    | some (.chunk _ _ t u) => e * stopCoeff t u
    | _ => e
  | _ => 0

/-- The items on the path of `n`: sweeps and jumps. -/
def Jumps (h : ℕ) (n : S12.Address) (y : Item) (i : ℕ) (r : MosaicRequest) : Prop :=
  (mosaicRequests h)[i]? = some r ∧ r.address = n ∧ (y = .bridge i ∧ (∃ ε, r = .bridge n ε) ∨ y = .ring i ∧ P865.isRing r = true)

theorem Jumps.isJump {y i r} (H : Jumps h n y i r) : r.isJump = true := by
  obtain ⟨-, -, ⟨-, ε, rfl⟩ | ⟨-, h1⟩⟩ := H
  · rfl
  · cases r <;> first | rfl | cases h1

theorem Jumps.on {y i r} (H : Jumps h n y i r) : y.On h n := by
  obtain ⟨hr, ha, ⟨rfl, -⟩ | ⟨rfl, h1⟩⟩ := H
  · exact ⟨r, hr, ha⟩
  · cases r <;> first | (cases h1; done) | (cases ha; first | exact .inl ⟨_, hr⟩ | exact .inr ⟨_, _, _, hr⟩)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {z : Ω × MosaicMarks}

theorem kinds {y : Item} (hok : y.Ok p z h) (hon : y.On h n) :
    (∃ i s t u, y = .sweep i s ∧ (mosaicRequests h)[i]? = some (.sweep n t u)) ∨ ∃ i r, Jumps h n y i r := by
  cases y with
  | sweep i s =>
    obtain ⟨n', t, u, hr⟩ := hok
    obtain ⟨r, hr', hn⟩ := hon
    cases hr.symm.trans hr'
    obtain rfl : n' = n := hn
    exact .inl ⟨i, s, t, u, rfl, hr⟩
  | bridge i =>
    obtain ⟨n', ε, hr⟩ := hok
    obtain ⟨r, hr', hn⟩ := hon
    cases hr.symm.trans hr'
    obtain rfl : n' = n := hn
    exact .inr ⟨i, _, hr, rfl, .inl ⟨rfl, ε, rfl⟩⟩
  | ring i =>
    rcases hon with ⟨ε, hr⟩ | ⟨ε, t, u, hr⟩
    · exact .inr ⟨i, _, hr, rfl, .inr ⟨rfl, rfl⟩⟩
    · exact .inr ⟨i, _, hr, rfl, .inr ⟨rfl, rfl⟩⟩
  | _ => exact hon.elim

theorem hit_sweep {i : ℕ} {t u : MosaicTime} (hr : (mosaicRequests h)[i]? = some (.sweep n t u)) (s s' X) (e : ℤ) : hit V s X (ownOf h n e (.sweep i s')) =
    (if s' = s ∧ V s' u u = X then e else 0) + if s' = s ∧ V s' t t = X then -e else 0 := by
  simp only [ownOf, hr, ite_true]
  simp [hit, at1]

theorem hit_jump {y i r} (H : Jumps h n y i r) (s X) (e : ℤ) : hit V s X (ownOf h n e y) =
    (if V s (.afterJump i) (.afterJump i) = X then after h e y else 0) + if V s (.beforeJump i) (.beforeJump i) = X then -after h e y else 0 := by
  obtain ⟨hr, ha, ⟨rfl, ε, rfl⟩ | ⟨rfl, h1⟩⟩ := H
  · simp only [ownOf, hr, ite_true, hit_append, hit_both, after, neg_neg]; rw [add_comm]
  · cases r <;> first | (cases h1; done) | (cases ha; simp only [ownOf, hr, MosaicRequest.address, ite_true, hit_append, hit_both, after])

theorem hit_zero (s X) (y : Item) : hit V s X (ownOf h n 0 y) = 0 := by
  have b : ∀ (e : ℤ) t, e = 0 → hit V s X (atBoth e t) = 0 := fun e t he => by rw [hit_both, he, ite_self]
  cases y with
  | sweep i s' =>
    simp only [ownOf]; split
    · split_ifs <;> simp [hit, at1]
    · rfl
  | bridge i =>
    simp only [ownOf]; split
    · split_ifs
      · rw [hit_append, b _ _ rfl, b _ _ (by simp), add_zero]
      · rfl
    · rfl
  | ring i =>
    simp only [ownOf]; split
    · split_ifs
      · rw [hit_append, b _ _ rfl, b _ _ (by simp), add_zero]
      · rfl
    · split_ifs
      · rw [hit_append, b _ _ (by simp), b _ _ (by simp), add_zero]
      · rfl
    · rfl
  | _ => rfl

/-- The step at which an item ends. -/
def endOf (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks) : Item → ℕ
  | .sweep i _ | .bridge i | .ring i => match (mosaicRequests h)[i]? with
    | some r => (readMosaicPiece x P (mosaicRequests h) m i r).last
    | none => 0
  | _ => 0

/-- The item `q₀` ends last among those with a coefficient. -/
structure Last (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks) (n : S12.Address) (l : List (ℤ × Item)) (q₀ : ℤ × Item) : Prop where
  mem : q₀ ∈ l
  ne : q₀.1 ≠ 0
  on : q₀.2.On h n
  max : ∀ q ∈ l, q.1 ≠ 0 → q.2.On h n → endOf x P h m q.2 ≤ endOf x P h m q₀.2

theorem end_sweep {i : ℕ} {s t u} (hr : (mosaicRequests h)[i]? = some (.sweep n t u)) : endOf x P h m (.sweep i s) = requestStep x P (mosaicRequests h) m n u := by
  simp only [endOf, hr]; rfl

theorem end_jump (A : P865.Fine x P (mosaicRequests h) m) {y i r} (H : Jumps h n y i r) : endOf x P h m y = base x P h m n (.beforeJump i) + 1 := by
  have h1 := (jump_step H.1 H.2.1 H.isJump (A.valid _ _ H.1)).2.1
  obtain ⟨hr, ha, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := H <;> simp only [endOf, hr] <;> exact h1

theorem cuts_sweep {i : ℕ} {t u} (hr : (mosaicRequests h)[i]? = some (.sweep n t u)) : IsCut h n t ∧ IsCut h n u :=
  ⟨.sweep_first (List.mem_of_getElem? hr), .sweep_last (List.mem_of_getElem? hr)⟩

variable {l : List (ℤ × Item)} {c : F14.Side → ℤ} {d : ℤ}

/-- The sum over all readings of the caller at a value which is no starting value. -/
theorem sum_items (S : Snap x P h m n V) (hG : ∀ s X, X ≠ 0 → hit V s X (own h n c l) = if X = V s .start .start then d else 0) {s : F14.Side} {t : MosaicTime}
    (ht : IsCut h n t) (h0 : base x P h m n t ≠ 0 ∨ t.isJumpCut = true) : (l.map fun q => hit V s (V s t t) (ownOf h n q.1 q.2)).sum = 0 := by
  have hne : ∀ s, V s t t ≠ V s .start .start := fun s e => by
    obtain ⟨h1, h2⟩ := S.same s t .start ht .start e
    rcases h0 with h0 | h0
    · exact h0 h1
    · rw [h0] at h2; cases h2
  have h1 := hG s _ (S.pos s t ht)
  rw [ite_eq_right (hne s), own, hit_append, hit_flat] at h1
  have h2 : hit V s (V s t t) [at1 (c .left) .left .start, at1 (c .right) .right .start] = 0 := by
    have := fun s => (hne s).symm
    cases s <;> simp [hit, at1, this]
  rwa [h2, zero_add] at h1

/-- The last item is no sweep. -/
theorem last_sweep (S : Snap x P h m n V) (hl : (l.map Prod.snd).Nodup) (hok : ∀ q ∈ l, q.2.Ok p z h)
    (hG : ∀ s X, X ≠ 0 → hit V s X (own h n c l) = if X = V s .start .start then d else 0) {e : ℤ} {i : ℕ} {s t u}
    (L : Last x P h m n l (e, .sweep i s)) (hr : (mosaicRequests h)[i]? = some (.sweep n t u)) : False := by
  have A := P865.fine_of S.adm
  obtain ⟨h1, h2, -⟩ := sweep_cuts A hr
  obtain ⟨-, hu⟩ := cuts_sweep hr
  have h3 := sum_items S hG (s := s) hu (.inl (by omega))
  have key : ∀ q ∈ l, hit V s (V s u u) (ownOf h n q.1 q.2) = if q.2 = .sweep i s then q.1 else 0 := by
    rintro ⟨e', y⟩ hq
    dsimp only
    by_cases he : e' = 0
    · rw [he, hit_zero, ite_self]
    by_cases hon : y.On h n
    swap
    · rw [own_nil hon, ite_eq_right fun e => hon (by rw [e]; exact ⟨_, hr, rfl⟩)]; rfl
    have hmax := L.max _ hq he hon
    rw [end_sweep hr] at hmax
    rcases kinds (hok _ hq) hon with ⟨i', s', t', u', rfl, hr'⟩ | ⟨i', r', H⟩
    · obtain ⟨g1, g2, g3⟩ := sweep_cuts A hr'
      obtain ⟨ht', hu'⟩ := cuts_sweep hr'
      rw [end_sweep hr'] at hmax
      rw [hit_sweep hr', ite_eq_right (t := -e'), add_zero]
      · refine ite_congr (propext ⟨fun ⟨g4, g5⟩ => ?_, fun g4 => ?_⟩) (fun _ => rfl) fun _ => rfl
        · subst g4
          have g6 := (S.same _ _ _ hu' hu g5).1
          by_cases hi : i' = i
          · rw [hi]
          · exfalso
            rcases apart_own A hr' hr hi rfl (.inr rfl) (.inr rfl) with g7 | g7 | ⟨g7, -⟩
            · have g7 : requestStep x P (mosaicRequests h) m n u' ≤ requestStep x P (mosaicRequests h) m n t := g7
              omega
            · have g7 : requestStep x P (mosaicRequests h) m n u ≤ requestStep x P (mosaicRequests h) m n t' := g7
              omega
            · cases g7
        · cases g4
          cases hr.symm.trans hr'
          exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, g5⟩
        obtain ⟨g6, g7⟩ := S.same _ _ _ ht' hu g5
        omega
    · have g1 := end_jump A H
      dsimp only at hmax
      rw [g1] at hmax
      obtain ⟨hr', ha', -⟩ := id H
      have no : ∀ t', (t' = .beforeJump i' ∨ t' = .afterJump i') → V s t' t' ≠ V s u u := fun t' ht' g5 => by
        rcases ht' with rfl | rfl
        · have := (S.same _ _ _ (.before hr' ha' H.isJump) hu g5).1; omega
        · have := (S.same _ _ _ (.after hr' ha' H.isJump) hu g5).1
          change base x P h m n (.beforeJump i') = _ at this; omega
      rw [hit_jump H, ite_eq_right (no _ (.inr rfl)), ite_eq_right (no _ (.inl rfl)), ite_eq_right, add_zero]
      rintro rfl
      rcases H.2.2 with ⟨g, -⟩ | ⟨g, -⟩ <;> cases g
  rw [List.map_congr_left key] at h3
  exact L.ne ((sum_one hl L.mem fun z => z).symm.trans h3)

/-- The last item is a jump: if nothing else is read after this jump, its own coefficient there is 0. -/
theorem last_jump (S : Snap x P h m n V) (hl : (l.map Prod.snd).Nodup) (hok : ∀ q ∈ l, q.2.Ok p z h)
    (hG : ∀ s X, X ≠ 0 → hit V s X (own h n c l) = if X = V s .start .start then d else 0) {q₀ : ℤ × Item} {i : ℕ} {r}
    (L : Last x P h m n l q₀) (H : Jumps h n q₀.2 i r)
    (ho : ∀ q ∈ l, q.1 ≠ 0 → ∀ i' r', Jumps h n q.2 i' r' → i' ≠ i → base x P h m n (.beforeJump i') = base x P h m n (.beforeJump i) → after h q.1 q.2 = 0) :
    after h q₀.1 q₀.2 = 0 := by
  have A := P865.fine_of S.adm
  obtain ⟨hr, ha, -⟩ := id H
  have hj := H.isJump
  obtain ⟨s, hs⟩ := S.jump i r hr ha hj
  have hc : IsCut h n (.afterJump i) := .after hr ha hj
  have h3 := sum_items S hG (s := s) hc (.inr rfl)
  have key : ∀ q ∈ l, hit V s (V s (.afterJump i) (.afterJump i)) (ownOf h n q.1 q.2) = if q.2 = q₀.2 then after h q.1 q₀.2 else 0 := by
    rintro ⟨e', y⟩ hq
    dsimp only
    by_cases he : e' = 0
    · have h0 : ∀ y, after h 0 y = 0 := fun y => by
        cases y <;> simp only [after, neg_zero]
        split <;> simp
      rw [he, hit_zero, h0, ite_self]
    by_cases hon : y.On h n
    swap
    · rw [own_nil hon, ite_eq_right fun e => hon (by rw [e]; exact L.on)]; rfl
    have hmax := L.max _ hq he hon
    rw [end_jump A H] at hmax
    rcases kinds (hok _ hq) hon with ⟨i', s', t', u', rfl, hr'⟩ | ⟨i', r', H'⟩
    · obtain ⟨g1, g2, g3⟩ := sweep_cuts A hr'
      obtain ⟨ht', hu'⟩ := cuts_sweep hr'
      rw [end_sweep hr'] at hmax
      rw [hit_sweep hr', ite_eq_right, ite_eq_right, ite_eq_right, add_zero]
      · intro g
        rcases H.2.2 with ⟨g', -⟩ | ⟨g', -⟩ <;> rw [g'] at g <;> cases g
      · rintro ⟨rfl, g5⟩
        obtain ⟨g6, g7⟩ := S.same _ _ _ ht' hc g5
        change _ = base x P h m n (.beforeJump i) at g6
        rcases g3 with ⟨g8, -⟩ | ⟨-, g8⟩
        · rw [g8] at g7; cases g7
        · omega
      · rintro ⟨rfl, g5⟩
        obtain ⟨g6, g7⟩ := S.same _ _ _ hu' hc g5
        change _ = base x P h m n (.beforeJump i) at g6
        cases u' with
        | beforeJump i'' =>
          obtain ⟨r'', q1, q2, q3⟩ := designated_request ((A.valid _ _ hr').2.2.2.2.1.2.2 i'' (.inl rfl))
          exact hs i'' r'' q1 q2 q3 g6 g5
        | afterJump i'' =>
          obtain ⟨r'', q1, q2, q3⟩ := designated_request ((A.valid _ _ hr').2.2.2.2.1.2.2 i'' (.inr rfl))
          have q4 := (jump_step q1 q2 q3 (A.valid _ _ q1)).2.2
          change requestStep x P (mosaicRequests h) m n (.beforeJump i'') = _ at g2
          omega
        | _ => cases g7
    · obtain ⟨hr', ha', -⟩ := id H'
      have hj' := H'.isJump
      have g1 : V s (.beforeJump i') (.beforeJump i') ≠ V s (.afterJump i) (.afterJump i) := fun g5 =>
        hs i' r' hr' ha' hj' (S.same _ _ _ (.before hr' ha' hj') hc g5).1 g5
      rw [hit_jump H', ite_eq_right g1, add_zero]
      by_cases hi : i' = i
      · subst hi
        cases hr.symm.trans hr'
        have e : y = q₀.2 := by
          rcases H.2.2 with ⟨g, ε, g'⟩ | ⟨g, g'⟩ <;> rcases H'.2.2 with ⟨k, ε', k'⟩ | ⟨k, k'⟩ <;> dsimp only at k
          · rw [g, k]
          · subst g'; cases k'
          · subst k'; cases g'
          · rw [g, k]
        rw [ite_eq_left rfl, ite_eq_left e, e]
      · rw [ite_eq_right (t := after h e' q₀.2)]
        · by_cases g2 : V s (.afterJump i') (.afterJump i') = V s (.afterJump i) (.afterJump i)
          · rw [ite_eq_left g2]
            exact ho _ hq he i' r' H' hi (S.same _ _ _ (.after hr' ha' hj') hc g2).1
          · rw [ite_eq_right g2]
        · rintro rfl
          rcases H.2.2 with ⟨g, -⟩ | ⟨g, -⟩ <;> rcases H'.2.2 with ⟨k, -⟩ | ⟨k, -⟩ <;> dsimp only at k <;> rw [k] at g <;> cases g <;> exact hi rfl
  rw [List.map_congr_left key] at h3
  exact (sum_one hl L.mem fun e => after h e q₀.2).symm.trans h3

end CriticalFK.P1738
#print axioms CriticalFK.P1738.last_sweep
#print axioms CriticalFK.P1738.last_jump
