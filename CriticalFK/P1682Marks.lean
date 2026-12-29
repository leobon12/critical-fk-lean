import CriticalFK.P1682Defs

/-! P1682: **the marks which cut rings leave a relation**: in a combination of items which is of smaller order than the scale each mark has the coefficient
0, and the slices may be replaced by whole rings. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1682
open I01 S08 P965 P1153 P1374 P1513 P1645 P1680 P1681

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {h : ℕ} {m : MosaicMarks}

/-- What is used at one sample and one choice of marks. -/
structure Spot (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) : Prop where
  site : P1680.Site p ω h m
  slice : SliceBalance p ω
  free : ∀ (w : Word) (l : List (ℤ × ℕ × MosaicTime)) (E : ℤ) (i : ℕ) (lo hi : ℚ) (k : ℕ) (η : ℚ),
    (∀ a ∈ w, a.2.Avoids k) → (∀ a ∈ l, Avoids k a.2.2) → E ≠ 0 → lo < hi → 0 < η → ¬ Rel p h (ω, m) w l E i lo hi k η

theorem Spot.legal (S : Spot p ω h m) : P1311.Legal p ω m h := S.site.adm.mono fun _ hj => hj.2.1
theorem Spot.separate (S : Spot p ω h m) : MarksSeparate (mosaicRequests h) m := S.site.adm.exists.choose_spec.1.2.2

abbrev Cut3 := ℤ × ℕ × MosaicTime

/-- The cuts of a ring in an item. -/
def cutsOf (h : ℕ) (e : ℤ) : Item → List Cut3
  | .ring i => match (mosaicRequests h)[i]? with
    | some (.chunk _ _ t u) | some (.central t u) => [(e, i, u), (-e, i, t)]
    | _ => []
  | _ => []

/-- A cut of a request. -/
def Good3 (h : ℕ) (a : Cut3) : Prop := ∃ r, (mosaicRequests h)[a.2.1]? = some r ∧ Cuts r ∧ a.2.2 ∈ r.times

theorem cutsOf_good {e : ℤ} {x : Item} {a : Cut3} (ha : a ∈ cutsOf h e x) : Good3 h a := by
  cases x with
  | ring i =>
    simp only [cutsOf] at ha
    split at ha
    · rename_i n ε t u hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> exact ⟨_, hr, .inr ⟨n, ε, t, u, rfl⟩, by simp [MosaicRequest.times]⟩
    · rename_i t u hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> exact ⟨_, hr, .inl ⟨t, u, rfl⟩, by simp [MosaicRequest.times]⟩
    · simp at ha
  | _ => simp [cutsOf] at ha

/-- Cuts are in the unit interval, in rational bands. -/
theorem Spot.times (S : Spot p ω h m) {a : Cut3} (ha : Good3 h a) :
    0 ≤ mosaicTime m a.2.2 ∧ mosaicTime m a.2.2 ≤ 1 ∧ ∀ lo hi k, a.2.2 = .mark lo hi k → lo < hi := by
  obtain ⟨r, hr, hc, ht⟩ := ha
  obtain ⟨j, hj⟩ := (S.legal.at hr).exists
  have h5 := hj.2.2.2
  rw [P562.readMosaicPiece_request] at h5
  have key : ∀ (t u : MosaicTime) (N : ℕ), a.2.2 ∈ [t, u] → t.Interior m → u.Interior m → 0 ≤ mosaicTime m t → mosaicTime m u ≤ 1 →
      ⌊(N : ℝ) * mosaicTime m t⌋₊ < ⌊(N : ℝ) * mosaicTime m u⌋₊ → 0 ≤ mosaicTime m a.2.2 ∧ mosaicTime m a.2.2 ≤ 1 ∧ ∀ lo hi k, a.2.2 = .mark lo hi k → lo < hi := by
    intro t u N ht h1 h2 h3 h4 h6
    have h7 : mosaicTime m t ≤ mosaicTime m u := by
      by_contra h8
      exact absurd h6 (not_lt.2 (Nat.floor_le_floor (mul_le_mul_of_nonneg_left (not_le.1 h8).le (Nat.cast_nonneg _))))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with ht | ht <;> rw [ht]
    · exact ⟨h3, h7.trans h4, fun lo hi k e => by rw [e] at h1; exact h1.2.1⟩
    · exact ⟨h3.trans h7, h4, fun lo hi k e => by rw [e] at h2; exact h2.2.1⟩
  rcases hc with ⟨t, u, rfl⟩ | ⟨n, ε, t, u, rfl⟩
  · exact key t u _ ht h5.1 h5.2.1 h5.2.2.2.2.1 h5.2.2.2.2.2.1 h5.2.2.2.2.2.2.1
  · obtain ⟨-, h1, h2, -, -, h3, h4, h6, -⟩ := h5
    simp only [readMosaicPiece, MosaicRequest.address] at h6
    split at h6
    · simp at h6
    · exact key t u _ ht h1 h2 h3 h4 h6

/-- A mark which cuts a ring cuts no clock. -/
theorem Spot.clock (S : Spot p ω h m) {a : Cut3} (ha : Good3 h a) {lo hi k} (ht : a.2.2 = .mark lo hi k) {n' t} (hc : IsCut h n' t) :
    Avoids k t := by
  intro lo' hi' e
  subst e
  obtain ⟨r, hr, hcr, htr⟩ := ha
  rw [ht] at htr
  have no : ∀ {i' : ℕ} {r' : MosaicRequest}, (mosaicRequests h)[i']? = some r' → .mark lo' hi' k ∈ r'.times →
      (∃ t u, r' = .sweep n' t u) ∨ (∃ t, r' = .terminal n' t) → False := fun hr' h1 h2 => by
    have h3 := (S.separate _ _ r _ hr hr' lo hi lo' hi' k htr h1).2.2
    rcases hcr with ⟨t, u, rfl⟩ | ⟨n, ε, t, u, rfl⟩ <;> rcases h2 with ⟨t', u', rfl⟩ | ⟨t', rfl⟩ <;> simp [markAxis] at h3
  cases hc with
  | sweep_first hm => obtain ⟨i', hi'⟩ := List.getElem?_of_mem hm; exact no hi' (by simp [MosaicRequest.times]) (.inl ⟨_, _, rfl⟩)
  | sweep_last hm => obtain ⟨i', hi'⟩ := List.getElem?_of_mem hm; exact no hi' (by simp [MosaicRequest.times]) (.inl ⟨_, _, rfl⟩)
  | stop hm => obtain ⟨i', hi'⟩ := List.getElem?_of_mem hm; exact no hi' (by simp [MosaicRequest.times]) (.inr ⟨_, rfl⟩)

/-- One mark cuts one ring at one place. -/
theorem Spot.same (S : Spot p ω h m) {a a' : Cut3} (ha : Good3 h a) (ha' : Good3 h a') {lo hi lo' hi' k}
    (ht : a.2.2 = .mark lo hi k) (ht' : a'.2.2 = .mark lo' hi' k) :
    a'.2.2 = a.2.2 ∧ ∀ (x : PalmSample) (P : ℝ), ringLen x P h m a'.2.1 = ringLen x P h m a.2.1 := by
  obtain ⟨r, hr, hcr, htr⟩ := ha
  obtain ⟨r', hr', hcr', htr'⟩ := ha'
  rw [ht] at htr ⊢
  rw [ht'] at htr' ⊢
  obtain ⟨rfl, rfl, hax⟩ := S.separate _ _ r r' hr hr' lo hi lo' hi' k htr htr'
  exact ⟨rfl, fun x P => (ringNum_axis hr hr' hcr hax false .start).1.symm⟩

/-- Contribution of a cut, without rounding. -/
def cutVal (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks) (a : Cut3) : ℝ := (a.1 : ℝ) * mosaicTime m a.2.2 * ringLen x P h m a.2.1

def IsMark (k : ℕ) (a : Cut3) : Prop := ∃ lo hi, a.2.2 = .mark lo hi k

theorem sum_split {α : Type} (Q : α → Prop) (f : α → ℝ) (l : List α) :
    (l.map f).sum = ((l.filter fun a => Q a).map f).sum + ((l.filter fun a => ¬ Q a).map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons] at ih ⊢
    by_cases hQ : Q a
    · simp only [hQ, decide_true, ite_true, not_true, decide_false, Bool.false_eq_true, ite_false, List.map_cons, List.sum_cons]; rw [ih]; ring
    · simp only [hQ, decide_false, Bool.false_eq_true, ite_false, not_false_iff, decide_true, ite_true, List.map_cons, List.sum_cons]; rw [ih]; ring

/-- All cuts by one mark together. -/
theorem Spot.one (S : Spot p ω h m) {l : List Cut3} (hl : ∀ a ∈ l, Good3 h a) {a₀ : Cut3} (h0 : a₀ ∈ l) {k} (hk : IsMark k a₀) (x : PalmSample) (P : ℝ) :
    ((l.filter fun a => IsMark k a).map (cutVal x P h m)).sum =
      (((l.filter fun a => IsMark k a).map fun a => a.1).sum : ℤ) * mosaicTime m a₀.2.2 * ringLen x P h m a₀.2.1 := by
  obtain ⟨lo, hi, ht⟩ := hk
  have key : ∀ l' : List Cut3, (∀ a ∈ l', Good3 h a ∧ IsMark k a) →
      (l'.map (cutVal x P h m)).sum = ((l'.map fun a => a.1).sum : ℤ) * mosaicTime m a₀.2.2 * ringLen x P h m a₀.2.1 := fun l' => by
    induction l' with
    | nil => intro _; simp
    | cons a l' ih =>
      intro h1
      obtain ⟨h2, lo', hi', h3⟩ := h1 a List.mem_cons_self
      obtain ⟨h4, h5⟩ := S.same (hl _ h0) h2 ht h3
      rw [List.map_cons, List.sum_cons, ih fun a ha => h1 a (List.mem_cons_of_mem _ ha), List.map_cons, List.sum_cons, cutVal, h4, h5]
      push_cast; ring
  exact key _ fun a ha => ⟨hl a (List.mem_filter.1 ha).1, of_decide_eq_true (List.mem_filter.1 ha).2⟩

/-- The sum over the cuts by marks vanishes if each mark has the coefficient 0. -/
theorem Spot.none (S : Spot p ω h m) {l : List Cut3} (hl : ∀ a ∈ l, Good3 h a) (h0 : ∀ k, ((l.filter fun a => IsMark k a).map fun a => a.1).sum = 0)
    (x : PalmSample) (P : ℝ) : ((l.filter fun a => ∃ k, IsMark k a).map (cutVal x P h m)).sum = 0 := by
  have one : ∀ k, ((l.filter fun a => IsMark k a).map (cutVal x P h m)).sum = 0 := fun k => by
    by_cases h1 : ∃ a₀ ∈ l, IsMark k a₀
    · obtain ⟨a₀, h1, h2⟩ := h1
      rw [S.one hl h1 h2, h0]; simp
    · rw [List.filter_eq_nil_iff.2 fun a ha h2 => h1 ⟨a, ha, of_decide_eq_true h2⟩]; rfl
  have key : ∀ N : ℕ, ((l.filter fun a => ∃ k < N, IsMark k a).map (cutVal x P h m)).sum = 0 := fun N => by
    induction N with
    | zero => rw [List.filter_eq_nil_iff.2 fun a _ h2 => by simp at h2]; rfl
    | succ N ih =>
      rw [sum_split (IsMark N), List.filter_filter, List.filter_filter]
      have e1 : (l.filter fun a => decide (IsMark N a) && decide (∃ k < N + 1, IsMark k a)) = l.filter fun a => IsMark N a :=
        List.filter_congr fun a _ => by
          rw [← Bool.decide_and]
          exact decide_eq_decide.2 ⟨fun h => h.1, fun h => ⟨h, N, by omega, h⟩⟩
      have e2 : (l.filter fun a => decide (¬ IsMark N a) && decide (∃ k < N + 1, IsMark k a)) = l.filter fun a => ∃ k < N, IsMark k a :=
        List.filter_congr fun a _ => by
          rw [← Bool.decide_and]
          refine decide_eq_decide.2 ⟨fun ⟨h1, k, h2, h3⟩ => ⟨k, lt_of_le_of_ne (Nat.lt_succ_iff.1 h2) fun e => h1 (e ▸ h3), h3⟩, fun ⟨k, h2, h3⟩ => ⟨fun h1 => ?_, k, by omega, h3⟩⟩
          obtain ⟨lo, hi, h4⟩ := h1
          obtain ⟨lo', hi', h5⟩ := h3
          rw [h4] at h5
          cases h5
          omega
      rw [e1, e2, one, ih, add_zero]
  obtain ⟨N, hN⟩ : ∃ N, ∀ a ∈ l, ∀ k, IsMark k a → k < N := by
    clear hl h0 one key
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons a l ih =>
      obtain ⟨N, hN⟩ := ih
      obtain ⟨M, hM⟩ : ∃ M, ∀ k, IsMark k a → k < M := by
        by_cases h1 : ∃ k, IsMark k a
        · obtain ⟨k, lo, hi, h1⟩ := h1
          refine ⟨k + 1, fun k' ⟨lo', hi', h2⟩ => ?_⟩
          rw [h1] at h2; cases h2; omega
        · exact ⟨0, fun k hk => absurd ⟨k, hk⟩ h1⟩
      refine ⟨max M N, fun b hb k hk => ?_⟩
      rcases List.mem_cons.1 hb with rfl | hb
      · exact lt_max_of_lt_left (hM k hk)
      · exact lt_max_of_lt_right (hN b hb k hk)
  rw [← key N]
  congr 2
  refine List.filter_congr fun a ha => decide_eq_decide.2 ⟨fun ⟨k, hk⟩ => ⟨k, hN a ha k hk, hk⟩, fun ⟨k, _, hk⟩ => ⟨k, hk⟩⟩

/-- **A relation contains no mark.** -/
theorem Spot.free_of (S : Spot p ω h m) {W : Word} (hW : ∀ a ∈ W, Clock h a.2) {l : List Cut3} (hl : ∀ a ∈ l, Good3 h a)
    (h0 : Tendsto (fun j => rest (p.finite j ω) (p.scale j) h m W l) atTop (𝓝 0)) (k : ℕ) : ((l.filter fun a => IsMark k a).map fun a => a.1).sum = 0 := by
  by_contra hE
  obtain ⟨a₀, h1, h2⟩ : ∃ a₀ ∈ l, IsMark k a₀ := by
    by_contra h1
    exact hE (by rw [List.filter_eq_nil_iff.2 fun a ha h2 => h1 ⟨a, ha, of_decide_eq_true h2⟩]; rfl)
  obtain ⟨lo, hi, ht⟩ := id h2
  obtain ⟨r, hr, hc, -⟩ := id (hl _ h1)
  obtain ⟨y, hy, hy1, -⟩ := ring_limits S.site.ready S.slice S.legal hr hc
  obtain ⟨η, hη, hη'⟩ := exists_rat_btwn hy
  refine S.free W (l.filter fun a => ¬ IsMark k a) _ a₀.2.1 lo hi k η (fun a ha => ?_) (fun a ha => ?_) hE ((S.times (hl _ h1)).2.2 lo hi k ht)
    (by exact_mod_cast hη) ⟨?_, (hy1.eventually (lt_mem_nhds hη')).mono fun j hj => hj.le⟩
  · have h1' := hW a ha
    obtain ⟨e, a⟩ := a
    cases a with
    | low n t u s => exact ⟨S.clock (hl _ h1) ht h1'.1, S.clock (hl _ h1) ht h1'.2⟩
    | _ => trivial
  · have h3 := of_decide_eq_true (List.mem_filter.1 ha).2
    exact fun lo' hi' h4 => h3 ⟨lo', hi', h4⟩
  · refine h0.congr fun j => ?_
    have e := sum_split (IsMark k) (cutVal (p.finite j ω) (p.scale j) h m) l
    rw [S.one hl h1 h2, ht] at e
    have e' : rest (p.finite j ω) (p.scale j) h m W l = ((evalW (p.finite j ω) (p.scale j) h m W : ℝ) + (l.map (cutVal (p.finite j ω) (p.scale j) h m)).sum) / p.scale j := rfl
    rw [e', e]
    unfold rest cutVal
    ring

/-! ## Items as words -/

/-- The item with whole rings in place of slices. -/
def Item.bare (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks) : Item → ℤ
  | .ring i => match (mosaicRequests h)[i]? with
    | some (.chunk _ _ t u) | some (.central t u) => stopCoeff t u * ringLen x P h m i
    | _ => (Item.ring i).num x P h m
  | x' => x'.num x P h m

/-- An item is a word and cuts, up to smaller order. -/
def Splits (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (x : Item) : Prop :=
  ∃ W : Word, (∀ a ∈ W, Clock h a.2) ∧ Tendsto (fun j => (x.num (p.finite j ω) (p.scale j) h m : ℝ) / p.scale j -
    rest (p.finite j ω) (p.scale j) h m W (cutsOf h 1 x)) atTop (𝓝 0)

/-- The difference between an item and the item with whole rings consists of the cuts by marks. -/
theorem bare_diff (S : Spot p ω h m) (e : ℤ) (x : Item) :
    Tendsto (fun j => (e : ℝ) * (x.num (p.finite j ω) (p.scale j) h m : ℝ) / p.scale j - (e : ℝ) * (x.bare (p.finite j ω) (p.scale j) h m : ℝ) / p.scale j -
      (((cutsOf h e x).filter fun a => ∃ k, IsMark k a).map (cutVal (p.finite j ω) (p.scale j) h m)).sum / p.scale j) atTop (𝓝 0) := by
  have triv : cutsOf h e x = [] → (∀ j, x.bare (p.finite j ω) (p.scale j) h m = x.num (p.finite j ω) (p.scale j) h m) → Tendsto (fun j =>
      (e : ℝ) * (x.num (p.finite j ω) (p.scale j) h m : ℝ) / p.scale j - (e : ℝ) * (x.bare (p.finite j ω) (p.scale j) h m : ℝ) / p.scale j -
      (((cutsOf h e x).filter fun a => ∃ k, IsMark k a).map (cutVal (p.finite j ω) (p.scale j) h m)).sum / p.scale j) atTop (𝓝 0) := fun h1 h2 => by
    simp [h1, h2]
  cases x with
  | ring i =>
    by_cases hc : ∃ r t u, (mosaicRequests h)[i]? = some r ∧ ((∃ n ε, r = .chunk n ε t u) ∨ r = .central t u)
    swap
    · refine triv ?_ fun j => ?_
      · simp only [cutsOf]
        split
        · rename_i n ε t u hr; exact absurd ⟨_, t, u, hr, .inl ⟨n, ε, rfl⟩⟩ hc
        · rename_i t u hr; exact absurd ⟨_, t, u, hr, .inr rfl⟩ hc
        · rfl
      · simp only [Item.bare]
        split
        · rename_i n ε t u hr; exact absurd ⟨_, t, u, hr, .inl ⟨n, ε, rfl⟩⟩ hc
        · rename_i t u hr; exact absurd ⟨_, t, u, hr, .inr rfl⟩ hc
        · rfl
    obtain ⟨r, t, u, hr, hc⟩ := hc
    have hcut : Cuts r := by
      rcases hc with ⟨n, ε, rfl⟩ | rfl
      exacts [.inr ⟨n, ε, t, u, rfl⟩, .inl ⟨t, u, rfl⟩]
    have e1 : cutsOf h e (.ring i) = [(e, i, u), (-e, i, t)] := by
      rcases hc with ⟨n, ε, rfl⟩ | rfl <;> simp only [cutsOf, hr]
    have e2 : ∀ x P, Item.num x P h m (.ring i) = cutNum x P h m i u - cutNum x P h m i t := fun x P => by
      rcases hc with ⟨n, ε, rfl⟩ | rfl <;> simp only [Item.num, hr]
    have e3 : ∀ x P, Item.bare x P h m (.ring i) = stopCoeff t u * ringLen x P h m i := fun x P => by
      rcases hc with ⟨n, ε, rfl⟩ | rfl <;> simp only [Item.bare, hr]
    obtain ⟨y, -, hy1, hy2⟩ := ring_limits S.site.ready S.slice S.legal hr hcut
    have g1 := S.times (cutsOf_good (h := h) (e := e) (x := .ring i) (a := (e, i, u)) (by rw [e1]; simp))
    have g2 := S.times (cutsOf_good (h := h) (e := e) (x := .ring i) (a := (-e, i, t)) (by rw [e1]; simp))
    have ht : t.isJumpCut = false ∧ u.isJumpCut = false := by
      obtain ⟨j, hj⟩ := (S.legal.at hr).exists
      have h5 := hj.2.2.2
      rw [P562.readMosaicPiece_request] at h5
      rcases hc with ⟨n, ε, rfl⟩ | rfl
      exacts [⟨h5.2.2.2.1, h5.2.2.2.2.1⟩, ⟨h5.2.2.1, h5.2.2.2.1⟩]
    -- one cut
    have one : ∀ t : MosaicTime, t.isJumpCut = false → 0 ≤ mosaicTime m t → mosaicTime m t ≤ 1 → ∀ f : ℤ, Tendsto (fun j =>
        (f : ℝ) * (cutNum (p.finite j ω) (p.scale j) h m i t : ℝ) / p.scale j - f * (if t = .stop then 1 else 0) * (ringLen (p.finite j ω) (p.scale j) h m i : ℝ) / p.scale j -
        (((([(f, i, t)] : List Cut3)).filter fun a => ∃ k, IsMark k a).map (cutVal (p.finite j ω) (p.scale j) h m)).sum / p.scale j) atTop (𝓝 0) := by
      intro t h1 h2 h3 f
      have h4 : Tendsto (fun j => (cutNum (p.finite j ω) (p.scale j) h m i t : ℝ) / p.scale j - mosaicTime m t * ((ringLen (p.finite j ω) (p.scale j) h m i : ℝ) / p.scale j))
          atTop (𝓝 0) := by
        have := (hy2 false t h2 h3).sub (hy1.const_mul (mosaicTime m t))
        rw [mul_comm, sub_self] at this
        exact this.congr fun j => by simp [ringNum, cutNum]
      have h5 := h4.const_mul (f : ℝ)
      rw [mul_zero] at h5
      refine h5.congr fun j => ?_
      cases t with
      | mark lo hi k =>
        rw [List.filter_eq_self.2 fun a ha => ?_]
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cutVal, reduceCtorEq, ite_false]; ring
        · rw [List.mem_singleton.1 ha]; exact decide_eq_true ⟨k, lo, hi, rfl⟩
      | start =>
        rw [List.filter_eq_nil_iff.2 fun a ha => ?_]
        · simp [mosaicTime]; ring
        · rw [List.mem_singleton.1 ha]; simp [IsMark]
      | stop =>
        rw [List.filter_eq_nil_iff.2 fun a ha => ?_]
        · simp [mosaicTime]; ring
        · rw [List.mem_singleton.1 ha]; simp [IsMark]
      | beforeJump i => cases h1
      | afterJump i => cases h1
    have h6 := (one u ht.2 g1.1 g1.2.1 e).add (one t ht.1 g2.1 g2.2.1 (-e))
    rw [add_zero] at h6
    refine h6.congr fun j => ?_
    rw [e2, e3, e1, show ([(e, i, u), (-e, i, t)] : List Cut3) = [(e, i, u)] ++ [(-e, i, t)] from rfl, List.filter_append, List.map_append, List.sum_append, stopCoeff]
    push_cast; ring
  | _ => exact triv rfl fun _ => rfl

theorem rest_zero (x : PalmSample) (P : ℝ) (W W' : Word) (l l' : List Cut3) (e : ℤ) :
    rest x P h m (W.map (fun a => (e * a.1, a.2)) ++ W') (l ++ l') = (e * evalW x P h m W + (l.map (cutVal x P h m)).sum) / P + rest x P h m W' l' := by
  have e1 : ∀ W : Word, evalW x P h m (W.map fun a => (e * a.1, a.2)) = e * evalW x P h m W := fun W => by
    induction W with
    | nil => simp [evalW]
    | cons a W ih => simp only [evalW, List.map_cons, List.sum_cons] at ih ⊢; rw [ih]; ring
  unfold rest
  rw [eval_append, e1, List.map_append, List.sum_append]
  push_cast
  unfold cutVal
  ring

theorem cuts_scale (x : PalmSample) (P : ℝ) (e : ℤ) (y : Item) :
    ((cutsOf h e y).map (cutVal x P h m)).sum = e * ((cutsOf h 1 y).map (cutVal x P h m)).sum := by
  cases y with
  | ring i =>
    simp only [cutsOf]
    split <;> simp [cutVal] <;> ring
  | _ => simp [cutsOf]

/-- A combination of items as one word and cuts. -/
theorem word_of (l : List (ℤ × Item)) (hl : ∀ q ∈ l, Splits p ω h m q.2) : ∃ W : Word, (∀ a ∈ W, Clock h a.2) ∧
    Tendsto (fun j => (l.map fun q => (q.1 : ℝ) * (q.2.num (p.finite j ω) (p.scale j) h m : ℝ) / p.scale j).sum -
      rest (p.finite j ω) (p.scale j) h m W (l.flatMap fun q => cutsOf h q.1 q.2)) atTop (𝓝 0) := by
  induction l with
  | nil => exact ⟨[], by simp, by simp [rest, evalW]⟩
  | cons q l ih =>
    obtain ⟨W', h1, h2⟩ := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
    obtain ⟨W, h3, h4⟩ := hl q List.mem_cons_self
    refine ⟨W.map (fun a => (q.1 * a.1, a.2)) ++ W', fun a ha => ?_, ?_⟩
    · rcases List.mem_append.1 ha with ha | ha
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
        exact h3 b hb
      · exact h1 a ha
    · have h5 := (h4.const_mul (q.1 : ℝ)).add h2
      rw [mul_zero, zero_add] at h5
      refine h5.congr fun j => ?_
      rw [List.flatMap_cons, rest_zero, cuts_scale, List.map_cons, List.sum_cons]
      have e : rest (p.finite j ω) (p.scale j) h m W (cutsOf h 1 q.2) =
          ((evalW (p.finite j ω) (p.scale j) h m W : ℝ) + ((cutsOf h 1 q.2).map (cutVal (p.finite j ω) (p.scale j) h m)).sum) / p.scale j := rfl
      rw [e]; ring

theorem coeff_eq (l : List (ℤ × Item)) (k : ℕ) :
    (((l.flatMap fun q => cutsOf h q.1 q.2).filter fun a => IsMark k a).map fun a => a.1).sum = markCoeff h l k := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    rw [List.flatMap_cons, List.filter_append, List.map_append, List.sum_append, ih]
    simp only [markCoeff, List.map_cons, List.sum_cons]
    congr 1
    obtain ⟨e, x⟩ := q
    cases x with
    | ring i =>
      have key : ∀ t u : MosaicTime, (((([(e, i, u), (-e, i, t)] : List Cut3)).filter fun a => IsMark k a).map fun a => a.1).sum = e * sliceCoeff k t u := fun t u => by
        by_cases h1 : ∃ lo hi, u = .mark lo hi k <;> by_cases h2 : ∃ lo hi, t = .mark lo hi k <;> simp [List.filter_cons, IsMark, sliceCoeff, h1, h2]
      simp only [cutsOf]
      split
      · rename_i hr; simp only [hr]; exact key _ _
      · rename_i hr; simp only [hr]; exact key _ _
      · rename_i h1 h2
        split
        · rename_i n ε t u hr; exact absurd hr (h1 _ _ _ _)
        · rename_i t u hr; exact absurd hr (h2 _ _)
        · rfl
    | _ => rfl

/-- **The marks leave a relation.** -/
theorem marks_out (S : Spot p ω h m) {l : List (ℤ × Item)} (hl : ∀ q ∈ l, Splits p ω h m q.2)
    (h0 : Tendsto (fun j => (l.map fun q => (q.1 : ℝ) * (q.2.num (p.finite j ω) (p.scale j) h m : ℝ) / p.scale j).sum) atTop (𝓝 0)) :
    (∀ k, markCoeff h l k = 0) ∧ Tendsto (fun j => (l.map fun q => (q.1 : ℝ) * (q.2.bare (p.finite j ω) (p.scale j) h m : ℝ) / p.scale j).sum) atTop (𝓝 0) := by
  obtain ⟨W, h1, h2⟩ := word_of l hl
  have hg : ∀ a ∈ l.flatMap fun q => cutsOf h q.1 q.2, Good3 h a := fun a ha => by
    obtain ⟨q, -, hq⟩ := List.mem_flatMap.1 ha
    exact cutsOf_good hq
  have h3 := h0.sub h2
  rw [sub_zero] at h3
  have h4 := S.free_of h1 hg (h3.congr fun j => by ring)
  refine ⟨fun k => (coeff_eq l k).symm.trans (h4 k), ?_⟩
  have h5 := S.none hg h4
  have h6 : ∀ l : List (ℤ × Item), Tendsto (fun j => (l.map fun q => (q.1 : ℝ) * (q.2.num (p.finite j ω) (p.scale j) h m : ℝ) / p.scale j).sum -
      (l.map fun q => (q.1 : ℝ) * (q.2.bare (p.finite j ω) (p.scale j) h m : ℝ) / p.scale j).sum -
      (((l.flatMap fun q => cutsOf h q.1 q.2).filter fun a => ∃ k, IsMark k a).map (cutVal (p.finite j ω) (p.scale j) h m)).sum / p.scale j) atTop (𝓝 0) := fun l => by
    induction l with
    | nil => simp
    | cons q l ih =>
      have h7 := (bare_diff S q.1 q.2).add ih
      rw [add_zero] at h7
      refine h7.congr fun j => ?_
      rw [List.flatMap_cons, List.filter_append, List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
      ring
  have h7 := h0.sub (h6 l)
  rw [sub_zero] at h7
  refine h7.congr fun j => ?_
  rw [h5]; ring

end CriticalFK.P1682
#print axioms CriticalFK.P1682.marks_out
