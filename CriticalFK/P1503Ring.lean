import CriticalFK.P1503Frame

/-! The aperture of the label, its slot in the ring, and the sizes of the main path. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P1503
open CriticalFK.I01 CriticalFK.P578

/-- The inequalities between the sizes which are used below; `q` is the height at the outer cut. -/
structure Sizes (e : PassageCase) (P : ℝ) (q p k a₁ : ℤ) : Prop where
  P1 : 1 ≤ P
  v0 : 1 < (e.regime.v : ℝ) * P
  Dv : 20 * ((e.regime.v : ℝ) * P) < (e.regime.D : ℝ) * P
  xD : 10 * ((e.regime.D : ℝ) * P) < (e.regime.exterior : ℝ) * P
  i0 : 0 < (e.regime.inset : ℝ) * P
  iv : 10 * ((e.regime.inset : ℝ) * P) < (e.regime.v : ℝ) * P
  sl : (slack e : ℝ) * P = (e.regime.inset : ℝ) * P / 4
  q1 : (e.regime.exterior : ℝ) * P + 2 * ((e.regime.inset : ℝ) * P) < q
  q2 : (q : ℝ) < (e.bound : ℝ) * P
  S0 : 0 < (e.regime.separation : ℝ) * P
  jmp : (jump e : ℝ) * P = 20 * ((e.bound : ℝ) * P + (e.regime.exterior : ℝ) * P +
    (e.regime.separation : ℝ) * P + (e.regime.D : ℝ) * P + (e.regime.inset : ℝ) * P + P)
  k1 : (jump e : ℝ) * P ≤ k
  k2 : (k : ℝ) ≤ 2 * ((jump e : ℝ) * P)
  p1 : 100 * ((jump e : ℝ) * P) ≤ p
  a1 : |(a₁ : ℝ)| ≤ (slack e : ℝ) * P

theorem sizes {e : PassageCase} {d : ℕ} (he : e.Valid d) {r P : ℝ} (hP : 1 ≤ P)
    (hv : 1 < (e.regime.v : ℝ) * P) {R : PassageRecord} (hR : RegularRecord e r P R)
    (hk : e.kind = .positive) {X Y runs : List ℕ} {m : ℕ} (hf : RingFits e P X Y runs m)
    {p a₁ : ℤ} (hp : 100 * ((jump e : ℝ) * P) ≤ p) (ha : |(a₁ : ℝ)| ≤ (slack e : ℝ) * P) :
    Sizes e P (protectedCut e r R) p runs.length a₁ := by
  have hP0 : 0 < P := by linarith
  obtain ⟨-,-,-,-,-,b2,-,-,-⟩ := parameters he hP0 hR (by simp [hk])
  obtain ⟨⟨-,-,-,-,hv0,hD,hE,hS,hi,hiv⟩,hb,-⟩ := he
  have hv0' : (0 : ℝ) < e.regime.v := by exact_mod_cast hv0
  have hD' : 20 * (e.regime.v : ℝ) < e.regime.D := by exact_mod_cast hD
  have hE' : 10 * (e.regime.D : ℝ) < e.regime.exterior := by exact_mod_cast hE
  have hS' : 2 * (e.regime.D : ℝ) < e.regime.separation := by exact_mod_cast hS
  have hi' : (0 : ℝ) < e.regime.inset := by exact_mod_cast hi
  have hiv' : 10 * (e.regime.inset : ℝ) < e.regime.v := by exact_mod_cast hiv
  obtain ⟨-,-,-,-,-,-,-,-,-,hcut,-⟩ := hR
  have c1 := hcut (by simp [hk])
  change _ < (protectedCut e r R : ℝ) at c1
  obtain ⟨f1,f2,-⟩ := hf
  exact
    { P1 := hP, v0 := hv, Dv := by nlinarith, xD := by nlinarith, i0 := by positivity
      iv := by nlinarith
      sl := by simp only [slack]; push_cast; ring
      q1 := by linarith
      q2 := b2
      S0 := by
        have : (0 : ℝ) < e.regime.separation := by linarith
        positivity
      jmp := by simp only [P578.jump]; push_cast; ring
      k1 := by exact_mod_cast f1
      k2 := by push_cast; linarith
      p1 := hp, a1 := ha }

variable {e : PassageCase} {r P : ℝ} {R : PassageRecord} {T : SegmentTrace} {t u n w : ℕ}
  {runs : List ℕ} {J : S08.Filling} {a₁ : ℤ}

theorem bounded (F : Frame e r P R T t u n w runs J a₁) {q p : ℤ}
    (S : Sizes e P q p runs.length a₁) :
    ∀ s ≤ w, ∀ a, |(T.path s a : ℝ)| ≤ 3 * ((jump e : ℝ) * P) := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,hS,h10,h11,h12,h13,h14⟩ := S
  have hn : ∀ a, |(T.path n a : ℝ)| ≤ 2 * ((jump e : ℝ) * P) + 2 * ((slack e : ℝ) * P) := by
    intro a
    by_cases ha : a = e.half.coordinate
    · subst ha
      have g1 := F.ring
      have g1' : (T.path n e.half.coordinate : ℝ) - T.path u e.half.coordinate =
        (runs.length : ℝ) - 2 + a₁ := by exact_mod_cast g1
      have g2 := abs_le.1 (F.early u le_rfl e.half.coordinate)
      have g3 := abs_le.1 h14
      push_cast at h11 h12
      rw [abs_le]; constructor <;> linarith
    · have := abs_le.1 (F.other a ha)
      rw [abs_le]; constructor <;> linarith
  intro s hs a
  have g0 := abs_le.1 (hn a)
  rw [abs_le]
  by_cases k1 : s ≤ u
  · have := abs_le.1 (F.early s k1 a); constructor <;> linarith
  by_cases k2 : s ≤ n
  · have := abs_le.1 (F.mid s (by omega) k2 a); constructor <;> linarith
  · have g1 := abs_le.1 (F.late s (by omega) hs a)
    have hnw : n ≤ w := by have := F.tw; have := F.base; omega
    have g2 := abs_le.1 (F.late n le_rfl hnw a)
    rw [add_mul] at g1 g2
    constructor <;> linarith

/-- The end on the side of the label, and the other end. -/
def side (T : SegmentTrace) (a₀ : Fin 2) (H : ℤ) (s : ℕ) : ℤ :=
  if a₀ = 0 then T.height s - H else H - T.floor s
def opposite (T : SegmentTrace) (a₀ : Fin 2) (H : ℤ) (s : ℕ) : ℤ :=
  if a₀ = 0 then H - T.floor s else T.height s - H

theorem side_eq (T : SegmentTrace) (a₀ : Fin 2) (t s : ℕ) :
    side T a₀ (T.label t a₀) s = T.path s a₀ - T.path t a₀ := by
  unfold side SegmentTrace.label
  by_cases h : a₀ = 0
  · subst h; simp [SegmentTrace.height]
  · obtain rfl : a₀ = 1 := by omega
    simp [SegmentTrace.floor]; ring

theorem opposite_eq (T : SegmentTrace) (a₀ : Fin 2) (t s : ℕ) :
    opposite T a₀ (T.label t a₀) s = T.path s (1 - a₀) + T.path t a₀ + T.perimeter - 1 := by
  unfold opposite SegmentTrace.label
  by_cases h : a₀ = 0
  · subst h; simp [SegmentTrace.height, SegmentTrace.floor]; ring
  · obtain rfl : a₀ = 1 := by omega
    simp [SegmentTrace.floor, SegmentTrace.height]; ring

theorem width_eq (T : SegmentTrace) (s : ℕ) :
    T.height s - T.floor s = T.path s 0 + T.path s 1 + T.perimeter - 1 := by
  simp [SegmentTrace.floor, SegmentTrace.height]; ring

theorem inside_iff (T : SegmentTrace) (a₀ : Fin 2) (H : ℤ) (s : ℕ) :
    T.Inside H s ↔ 0 < side T a₀ H s ∧ 0 < opposite T a₀ H s := by
  unfold side opposite SegmentTrace.Inside
  split_ifs <;> constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> omega

theorem side_mid (F : Frame e r P R T t u n w runs J a₁) (hf : e.half.forward = false)
    (S : Sizes e P (protectedCut e r R) T.perimeter runs.length a₁) {s : ℕ} (h1 : u < s)
    (h2 : s ≤ n) : ((e.regime.exterior : ℝ) + e.regime.inset) * P <
      side T e.half.coordinate (T.label t e.half.coordinate) s := by
  have hc : protectedCut e r R = cutValue R ⟨e.half.coordinate,false⟩ (cutLength e r false) := by
    unfold protectedCut; rw [← hf]
  have g1 := F.cut
  rw [← hc] at g1
  have g1' : (T.path n e.half.coordinate : ℝ) - T.path t e.half.coordinate =
    protectedCut e r R := by exact_mod_cast g1
  have g2 := abs_le.1 (F.mid s h1 h2 e.half.coordinate)
  rw [side_eq, add_mul]
  push_cast
  linarith [S.sl, S.q1, S.i0]

theorem side_ring (F : Frame e r P R T t u n w runs J a₁) (hf : e.half.forward = false) :
    side T e.half.coordinate (T.label t e.half.coordinate) u =
      protectedCut e r R - a₁ - runs.length + 2 := by
  have hc : protectedCut e r R = cutValue R ⟨e.half.coordinate,false⟩ (cutLength e r false) := by
    unfold protectedCut; rw [← hf]
  rw [side_eq, hc]
  linarith [F.cut, F.ring]

theorem side_before (F : Frame e r P R T t u n w runs J a₁) (hf : e.half.forward = false)
    (S : Sizes e P (protectedCut e r R) T.perimeter runs.length a₁) :
    (side T e.half.coordinate (T.label t e.half.coordinate) u : ℝ) <
      -(((e.regime.exterior : ℝ) + e.regime.inset) * P) := by
  rw [side_ring F hf, add_mul]
  have := abs_le.1 S.a1
  have k1 := S.k1
  push_cast at k1 ⊢
  linarith [S.sl, S.q1, S.i0, S.q2, S.jmp, S.P1, S.S0, S.Dv, S.v0, S.xD]

theorem jump_big {q p k : ℤ} (S : Sizes e P q p k a₁) :
    20 * ((e.bound : ℝ) * P + ((e.regime.exterior : ℝ) + e.regime.inset) * P + P) ≤
      (jump e : ℝ) * P := by
  rw [add_mul]
  linarith [S.jmp, S.S0, S.Dv, S.v0]

theorem opposite_big (F : Frame e r P R T t u n w runs J a₁) {q : ℤ}
    (S : Sizes e P q T.perimeter runs.length a₁) {s : ℕ} (hs : s ≤ w) :
    ((e.regime.exterior : ℝ) + e.regime.inset) * P <
      opposite T e.half.coordinate (T.label t e.half.coordinate) s := by
  have htw : t ≤ w := by have := F.tw; omega
  have g1 := abs_le.1 (bounded F S s hs (1 - e.half.coordinate))
  have g2 := abs_le.1 (bounded F S t htw e.half.coordinate)
  have g3 := S.p1
  have g4 := jump_big S
  rw [opposite_eq]
  push_cast at g3 ⊢
  linarith [S.q1, S.q2, S.P1, S.i0, S.xD, S.Dv, S.v0]

theorem width_big (F : Frame e r P R T t u n w runs J a₁) {q : ℤ}
    (S : Sizes e P q T.perimeter runs.length a₁) {s : ℕ} (hs : s ≤ w) :
    90 * ((jump e : ℝ) * P) ≤ (T.height s - T.floor s : ℤ) := by
  have g1 := abs_le.1 (bounded F S s hs 0)
  have g2 := abs_le.1 (bounded F S s hs 1)
  have g3 := S.p1
  have g4 := jump_big S
  rw [width_eq]
  push_cast at g3 ⊢
  linarith [S.q1, S.q2, S.P1, S.i0, S.xD, S.Dv, S.v0]

theorem ext_pos {q p k : ℤ} (S : Sizes e P q p k a₁) :
    0 < ((e.regime.exterior : ℝ) + e.regime.inset) * P := by
  rw [add_mul]; linarith [S.i0, S.xD, S.Dv, S.v0]

theorem aperture_eq (F : Frame e r P R T t u n w runs J a₁) (hf : e.half.forward = false)
    (S : Sizes e P (protectedCut e r R) T.perimeter runs.length a₁) :
    T.aperture (T.label t e.half.coordinate) true n = ⟨.positive,u⟩ := by
  have hx := ext_pos S
  have hnw : n ≤ w := by have := F.tw; have := F.base; omega
  have hin : ∀ s, u < s → s ≤ n → T.Inside (T.label t e.half.coordinate) s := fun s h1 h2 => by
    rw [inside_iff T e.half.coordinate]
    exact ⟨by exact_mod_cast hx.trans (side_mid F hf S h1 h2),
      by exact_mod_cast hx.trans (opposite_big F S (h2.trans hnw))⟩
  have hout : ¬ T.Inside (T.label t e.half.coordinate) u := by
    rw [inside_iff T e.half.coordinate]
    rintro ⟨h1,-⟩
    have h2 := side_before F hf S
    have : (0 : ℝ) < side T e.half.coordinate (T.label t e.half.coordinate) u := by
      exact_mod_cast h1
    linarith
  have hmem : u ∈ (Finset.range n).filter fun v => ¬ T.Inside (T.label t e.half.coordinate) v :=
    Finset.mem_filter.2 ⟨Finset.mem_range.2 F.un, hout⟩
  unfold SegmentTrace.aperture
  rw [ite_eq_right (by
    rintro (h | h)
    · exact h (hin n F.un le_rfl)
    · have := F.wT; omega)]
  simp only [ite_true]
  rw [dite_eq_left ⟨u,hmem⟩]
  congr 1
  refine le_antisymm (Finset.max'_le _ _ _ fun v hv => ?_) (Finset.le_max' _ _ hmem)
  obtain ⟨h1,h2⟩ := Finset.mem_filter.1 hv
  by_contra h
  exact h2 (hin v (not_le.1 h) (Finset.mem_range.1 h1).le)

theorem innerSlot_eq {runs : List ℕ} {m : ℕ} (h : 0 < (runs.take m).sum) :
    innerSlot runs m = runs.sum - (runs.take m).sum := by
  have h1 : (runs.take m).sum ≤ runs.sum :=
    (List.take_sublist m runs).sum_le_sum (fun _ _ => Nat.zero_le _)
  unfold innerSlot
  rcases h1.eq_or_lt with h2 | h2
  · rw [h2, Nat.mod_self, Nat.sub_zero, Nat.mod_self, Nat.sub_self]
  · rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (by omega)]

theorem innerSlot_zero {runs : List ℕ} {m : ℕ} (h : (runs.take m).sum = 0) :
    innerSlot runs m = 0 := by
  unfold innerSlot; rw [h, Nat.zero_mod, Nat.sub_zero, Nat.mod_self]

/-- The corner of the label as an integer. -/
theorem index_eq (F : Frame e r P R T t u n w runs J a₁) (hf : e.half.forward = false)
    (hm : 0 < ringIndex e r R a₁ runs.length) :
    (ringIndex e r R a₁ runs.length : ℤ) = if e.half.coordinate = 0 then
      T.height u + runs.length - 1 - T.label t e.half.coordinate
      else T.floor u - T.label t e.half.coordinate := by
  have h := side_ring F hf
  unfold side at h
  unfold ringIndex at hm ⊢
  split_ifs at hm h ⊢ <;> omega

theorem step_left (F : Frame e r P R T t u n w runs J a₁) (h : e.half.coordinate = 0) :
    T.steps[u]?.map Prod.fst = some (.face .left runs) := by
  rw [F.step, h]; simp [ringStep, sideOf]

theorem step_right (F : Frame e r P R T t u n w runs J a₁) (h : e.half.coordinate ≠ 0) :
    T.steps[u]?.map Prod.fst = some (.face .right runs.reverse) := by
  rw [F.step]; simp [ringStep, sideOf, h]

theorem slot_at (F : Frame e r P R T t u n w runs J a₁) (hf : e.half.forward = false)
    (hm : 0 < ringIndex e r R a₁ runs.length) (hsum : 0 < runs.sum) {δ : ℤ} {m' : ℕ}
    (h1 : (m' : ℤ) = ringIndex e r R a₁ runs.length - δ) (h2 : 1 ≤ m')
    (h3 : m' + 2 ≤ runs.length) :
    T.apertureSlot u (T.label t e.half.coordinate + δ) = some (innerSlot runs m') := by
  have h4 := index_eq F hf hm
  unfold SegmentTrace.apertureSlot
  by_cases h6 : e.half.coordinate = 0
  · rw [ite_eq_left h6] at h4
    rw [step_left F h6]
    dsimp only
    rw [ite_eq_left ⟨hsum, by omega, by omega⟩]
    congr 2; omega
  · rw [ite_eq_right h6] at h4
    rw [step_right F h6]
    dsimp only
    rw [List.reverse_reverse, List.length_reverse, List.sum_reverse,
      ite_eq_left ⟨hsum, by omega, by omega⟩]
    congr 2; omega

theorem seam_eq (F : Frame e r P R T t u n w runs J a₁) (hf : e.half.forward = false)
    (hm : 0 < ringIndex e r R a₁ runs.length) :
    T.seam u (T.label t e.half.coordinate) = (runs, ringIndex e r R a₁ runs.length) := by
  have h4 := index_eq F hf hm
  unfold SegmentTrace.seam
  by_cases h6 : e.half.coordinate = 0
  · rw [ite_eq_left h6] at h4
    rw [step_left F h6]
    dsimp only
    congr 1; omega
  · rw [ite_eq_right h6] at h4
    rw [step_right F h6]
    dsimp only
    rw [List.reverse_reverse]
    congr 1; omega

end CriticalFK.P1503
