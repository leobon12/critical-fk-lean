import CriticalFK.P2122Arc

/-! P2122: if all slots near a marked slot have the same fate in a window, then the marked slot is far from both edges of the window. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2122
open I01 S08 P965 P656 P1192 F14

/-- All slots of B near the slot v lie behind the first place, and all go on to C. -/
def Safe (δ : ℝ) (B C : List ℕ) (v : ℕ) : Prop :=
  δ ≤ B.idxOf v ∧ (B.idxOf v : ℝ) + δ < B.length ∧ ∀ (i e : ℕ), B[i]? = some e → |(i : ℝ) - B.idxOf v| ≤ δ → e ∈ C

/-- All entries of the old rim R near v are on B, and all go on to C or none does. -/
def Twin (δ : ℝ) (R B C : List ℕ) (v : ℕ) : Prop :=
  δ ≤ R.idxOf v ∧ (R.idxOf v : ℝ) + δ ≤ R.length ∧ ∀ u ∈ R, |(R.idxOf u : ℝ) - R.idxOf v| ≤ δ → u ∈ B ∧ (u ∈ C ↔ v ∈ C)

theorem Safe.mono {δ δ' : ℝ} {B C v} (h : Safe δ B C v) (hd : δ' ≤ δ) : Safe δ' B C v :=
  ⟨hd.trans h.1, by linarith [h.2.1], fun i e h1 h2 => h.2.2 i e h1 (h2.trans hd)⟩
theorem Twin.mono {δ δ' : ℝ} {R B C v} (h : Twin δ R B C v) (hd : δ' ≤ δ) : Twin δ' R B C v :=
  ⟨hd.trans h.1, by linarith [h.2.1], fun u h1 h2 => h.2.2 u h1 (h2.trans hd)⟩

variable {x : PalmSample} {d : FanCaller (ST1.representative x.2.1.1.1)} {B C : List ℕ} {a b u w T : ℕ}

theorem Window.mem_iff (W : Window x d B C a b u w T) (hB : B.Nodup) {i e : ℕ} (h : B[i]? = some e) :
    e ∈ C ↔ (a < i ∧ i + b < B.length) ∨ C[0]? = some e := by
  have hl := W.len
  have hb := W.before
  have hi := (List.getElem?_eq_some_iff.1 h).1
  constructor
  · intro h1
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 h1
    have hj1 := (List.getElem?_eq_some_iff.1 hj).1
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · exact .inr hj
    left
    by_cases hm : j ≤ u ∨ C.length ≤ j + w
    · exact absurd (List.mem_of_getElem? h) (W.gone j e h0 hm hj)
    push Not at hm
    have h2 := W.old (j + a - u) (by omega) (by omega)
    rw [show j + a - u - a + u = j by omega, hj] at h2
    have : j + a - u = i := by
      obtain ⟨q1, q2⟩ := List.getElem?_eq_some_iff.1 h2.symm
      obtain ⟨q3, q4⟩ := List.getElem?_eq_some_iff.1 h
      exact (hB.getElem_inj_iff).1 (q2.trans q4.symm)
    omega
  · rintro (h1 | h1)
    · exact List.mem_of_getElem? ((W.old i h1.1 h1.2).trans h)
    · exact List.mem_of_getElem? h1

/-- **The edges are far from a stretch of places with one fate.** -/
theorem Window.far (W : Window x d B C a b u w T) (hB : B.Nodup) {i D : ℕ} (h1 : D + 1 < i) (h2 : i + D + 1 < B.length) {f : Prop}
    (hf : ∀ j, i ≤ j + (D + 1) → j ≤ i + (D + 1) → ∃ e, B[j]? = some e ∧ (e ∈ C ↔ f)) :
    (a + D < i ∨ i + D ≤ a) ∧ (i + b + D < B.length ∨ B.length + D ≤ i + b) := by
  have hb := W.before
  by_cases h0 : f
  · -- at most one of them is at the place 0 of C
    have surv : ∀ j, i ≤ j + D → j ≤ i + D → a < j ∧ j + b < B.length := by
      intro j q1 q2
      by_contra hn
      have out : ∀ j', i ≤ j' + (D + 1) → j' ≤ i + (D + 1) → ¬ (a < j' ∧ j' + b < B.length) → C[0]? = B[j']? := fun j' r1 r2 r3 => by
        obtain ⟨e, e1, e3⟩ := hf j' r1 r2
        rw [e1]; exact ((W.mem_iff hB e1).1 (e3.2 h0)).resolve_left r3
      have hj := out j (by omega) (by omega) hn
      have same : ∀ j', i ≤ j' + (D + 1) → j' ≤ i + (D + 1) → j' ≠ j → (a < j' ∧ j' + b < B.length) := fun j' r1 r2 r3 => by
        by_contra hn'
        have h3 := (out j' r1 r2 hn').symm.trans hj
        exact r3 ((hB.getElem?_inj (by omega)).1 h3)
      have s1 := same (j - 1) (by omega) (by omega) (by omega)
      have s2 := same (j + 1) (by omega) (by omega) (by omega)
      omega
    have s1 := surv (i - D) (by omega) (by omega)
    have s2 := surv (i + D) (by omega) (by omega)
    constructor <;> left <;> omega
  · have out : ∀ j, i ≤ j + (D + 1) → j ≤ i + (D + 1) → ¬ (a < j ∧ j + b < B.length) := fun j q1 q2 h3 => by
      obtain ⟨e, e1, e3⟩ := hf j q1 q2
      exact h0 (e3.1 ((W.mem_iff hB e1).2 (.inl h3)))
    by_cases hi : i ≤ a
    · have : i + D ≤ a := by
        by_contra hn
        exact out (a + 1) (by omega) (by omega) ⟨by omega, by omega⟩
      exact ⟨.inr this, .inl (by omega)⟩
    · have hi' : B.length ≤ i + b := by
        by_contra hn; exact out i (by omega) (by omega) ⟨by omega, by omega⟩
      have : B.length + D ≤ i + b := by
        by_contra hn
        exact out (B.length - b - 1) (by omega) (by omega) ⟨by omega, by omega⟩
      exact ⟨.inl (by omega), .inr this⟩

/-- The entries of the rim near v fill the places of B near v. -/
theorem arc_near {o lo n st} (hd : P964.Clear x.2.1 d) (A : ArcAt x o d B lo n st) (hB : B.Nodup) {v D : ℕ} (hD : 2 ≤ D)
    (h1 : D ≤ d.originalRim.idxOf v) (h2 : d.originalRim.idxOf v + D < d.originalRim.length)
    (h3 : ∀ j e, d.originalRim.idxOf v ≤ j + D → j ≤ d.originalRim.idxOf v + D → d.originalRim[j]? = some e → e ∈ B ∧ e ∈ d.disk.boundary)
    {i : ℕ} (hi : B[i]? = some v) :
    D - 2 < i ∧ ∀ j, i ≤ j + (D - 2) → j ≤ i + (D - 2) → ∃ e, B[j]? = some e ∧ e ∈ d.originalRim ∧ e ∈ d.disk.boundary ∧
      d.originalRim.idxOf e + i = d.originalRim.idxOf v + j := by
  set R := d.originalRim with hR
  set V := R.idxOf v with hV
  have hl : st + n ≤ B.length := A.len
  have hr : lo + n ≤ R.length := A.rim
  have idx : ∀ j e, R[j]? = some e → R.idxOf e = j := fun j e h => by
    obtain ⟨r1, r2⟩ := List.getElem?_eq_some_iff.1 h
    rw [← r2, hd.nodup.idxOf_getElem]
  -- the place of an entry which is not at the first place
  have place : ∀ j, V ≤ j + D → j ≤ V + D → R[j]? = B[0]? ∨ (lo ≤ j ∧ j < lo + n) := by
    intro j q1 q2
    obtain ⟨e, e1⟩ : ∃ e, R[j]? = some e := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨e2, e3⟩ := h3 j e q1 q2 e1
    obtain ⟨q, hq⟩ := List.mem_iff_getElem?.1 e2
    rcases Nat.eq_zero_or_pos q with rfl | h0
    · exact .inl (e1.trans hq.symm)
    right
    have h4 := (A.elig q e h0 hq).1 ((hd.el e).2 ⟨List.mem_of_getElem? e1, e3⟩)
    have h5 : R.idxOf e = lo + (q - st) := A.idx (q - st) e (by omega) (by rw [show st + (q - st) = q by omega]; exact hq)
    have h6 := idx j e e1
    omega
  have two : ∀ j j', j < R.length → R[j]? = B[0]? → R[j']? = B[0]? → j = j' := fun j j' q0 q1 q2 =>
    (hd.nodup.getElem?_inj q0).1 (q1.trans q2.symm)
  have left : lo ≤ V - D + 1 := by
    rcases place (V - D) (by omega) (by omega) with q | q
    · rcases place (V - D + 1) (by omega) (by omega) with q' | q'
      · have := two _ _ (by omega) q q'; omega
      · omega
    · omega
  have right : V + D ≤ lo + n := by
    rcases place (V + D) (by omega) (by omega) with q | q
    · rcases place (V + D - 1) (by omega) (by omega) with q' | q'
      · have := two _ _ (by omega) q q'; omega
      · omega
    · omega
  have all : ∀ j, V ≤ j + (D - 2) → j ≤ V + (D - 2) → ∃ e, R[j]? = some e ∧ B[st + (j - lo)]? = some e := by
    intro j q1 q2
    obtain ⟨e, he⟩ : ∃ e, B[st + (j - lo)]? = some e := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have h7 : R.idxOf e = lo + (j - lo) := A.idx (j - lo) e (by omega) he
    have h8 : R.idxOf e < R.length := by omega
    refine ⟨e, ?_, he⟩
    have := List.getElem?_idxOf (List.idxOf_lt_length_iff.1 h8)
    rwa [h7, show lo + (j - lo) = j by omega] at this
  have hvi : i = st + (V - lo) := by
    obtain ⟨e, e1, e2⟩ := all V (by omega) (by omega)
    have h9 : e = v := by
      have : R[V]? = some v := List.getElem?_idxOf (List.idxOf_lt_length_iff.1 (by omega))
      exact Option.some.inj (e1.symm.trans this)
    subst h9
    exact (hB.getElem?_inj (List.getElem?_eq_some_iff.1 hi).1).1 (hi.trans e2.symm)
  refine ⟨by omega, fun j q1 q2 => ?_⟩
  obtain ⟨e, e1, e2⟩ := all (V + j - i) (by omega) (by omega)
  refine ⟨e, by rw [← e2]; congr 1; omega, List.mem_of_getElem? e1, (h3 _ e (by omega) (by omega) e1).2, ?_⟩
  rw [idx _ e e1]; omega

/-- **The gap of a marked slot.** -/
theorem gap_large {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {t o B' T lo n st} (W : PieceWindow c t x P m d B B' T) (hd : P964.Clear x.2.1 d)
    (A : ArcAt x o d B lo n st) {k v : ℕ} (hv : d.targetAt x.2.1 k = some v) {δ : ℝ} (hδ : 10 ≤ δ) (hP : 0 < P)
    (h : v ∈ B → Safe δ B B' v ∨ Twin δ d.originalRim B B' v) (hsub : ∀ u ∈ d.originalRim, u ∈ B → u ∈ d.disk.boundary)
    (σ : Side) : min 1 (δ / 2 / P) ≤ gapAt c t k σ x P m := by
  cases hs : spotAt c t k x P m with
  | none => simp [gapAt, hs]
  | some i =>
    refine (min_le_right _ _).trans ?_
    rw [gap_of_spot hs]
    refine div_le_div_of_nonneg_right ?_ hP.le
    obtain ⟨hB, hi⟩ : v ∈ B ∧ i = B.idxOf v := by
      simp only [spotAt, W.before, Option.bind_some, hv] at hs
      split_ifs at hs with h1
      exact ⟨h1.2, (Option.some.inj hs).symm⟩
    have hBi : B[i]? = some v := by rw [hi]; exact List.getElem?_idxOf hB
    set D := ⌊δ⌋₊ with hDd
    have d1 : (D : ℝ) ≤ δ := Nat.floor_le (by linarith)
    have d2 : δ < D + 1 := Nat.lt_floor_add_one δ
    have d3 : 10 ≤ D := Nat.le_floor (by exact_mod_cast hδ)
    have key : (lossAt c t .left x P m + (D - 4) < i ∨ i + (D - 4) ≤ lossAt c t .left x P m) ∧
        (i + lossAt c t .right x P m + (D - 4) < B.length ∨ B.length + (D - 4) ≤ i + lossAt c t .right x P m) := by
      rcases h hB with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · rw [← hi] at h1 h2 h3
        have h1 : D ≤ i := by exact_mod_cast d1.trans h1
        have h2 : i + D < B.length := by exact_mod_cast (show (i : ℝ) + D < B.length by linarith)
        refine W.window.far W.nodup (D := D - 4) (f := True) (by omega) (by omega) fun j q1 q2 => ?_
        obtain ⟨e, he⟩ : ∃ e, B[j]? = some e := ⟨_, List.getElem?_eq_getElem (by omega)⟩
        refine ⟨e, he, iff_true_intro (h3 j e he ?_)⟩
        have a1 : (i : ℝ) ≤ j + D := by exact_mod_cast (show i ≤ j + D by omega)
        have a2 : (j : ℝ) ≤ i + D := by exact_mod_cast (show j ≤ i + D by omega)
        rw [abs_le]; constructor <;> linarith
      · have h1 : D ≤ d.originalRim.idxOf v := by exact_mod_cast d1.trans h1
        have near : ∀ {j e}, e ∈ d.originalRim → d.originalRim.idxOf v ≤ j + D → j ≤ d.originalRim.idxOf v + D → d.originalRim.idxOf e = j →
            e ∈ B ∧ (e ∈ B' ↔ v ∈ B') := fun {j e} q0 q1 q2 q3 => by
          have a1 : (d.originalRim.idxOf v : ℝ) ≤ j + D := by exact_mod_cast q1
          have a2 : (j : ℝ) ≤ d.originalRim.idxOf v + D := by exact_mod_cast q2
          refine h3 e q0 ?_
          rw [q3, abs_le]; constructor <;> linarith
        have h2' : d.originalRim.idxOf v + (D - 1) < d.originalRim.length := by
          have : d.originalRim.idxOf v + D ≤ d.originalRim.length := by exact_mod_cast (show (d.originalRim.idxOf v : ℝ) + D ≤ d.originalRim.length by linarith)
          omega
        obtain ⟨g1, g2⟩ := arc_near hd A W.nodup (v := v) (D := D - 1) (by omega) (by omega) h2' (fun j e q1 q2 q3 => by
          obtain ⟨r1, r2⟩ := List.getElem?_eq_some_iff.1 q3
          have q4 := List.mem_of_getElem? q3
          have q5 := near (j := j) q4 (by omega) (by omega) (by rw [← r2, hd.nodup.idxOf_getElem])
          exact ⟨q5.1, hsub e q4 q5.1⟩) hBi
        obtain ⟨e, e1, -⟩ := g2 (i + (D - 3)) (by omega) (by omega)
        have e2 := (List.getElem?_eq_some_iff.1 e1).1
        have := W.window.far W.nodup (D := D - 4) (i := i) (f := v ∈ B') (by omega) (by omega) fun j q1 q2 => by
          obtain ⟨e, e1, e2, -, e4⟩ := g2 j (by omega) (by omega)
          exact ⟨e, e1, (near (j := d.originalRim.idxOf e) e2 (by omega) (by omega) rfl).2⟩
        exact this
    have d4 : δ / 2 ≤ ((D - 4 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; linarith
    obtain ⟨k1, k2⟩ := key
    cases σ with
    | left =>
      simp only [edgeAt]
      rcases k1 with k1 | k1
      · have : (lossAt c t .left x P m : ℝ) + ((D - 4 : ℕ) : ℝ) ≤ i := by exact_mod_cast k1.le
        exact le_abs.2 (.inl (by linarith))
      · have : (i : ℝ) + ((D - 4 : ℕ) : ℝ) ≤ lossAt c t .left x P m := by exact_mod_cast k1
        exact le_abs.2 (.inr (by linarith))
    | right =>
      simp only [edgeAt, W.length]
      rcases k2 with k2 | k2
      · have : (i : ℝ) + lossAt c t .right x P m + ((D - 4 : ℕ) : ℝ) ≤ B.length := by exact_mod_cast k2.le
        exact le_abs.2 (.inr (by linarith))
      · have : (B.length : ℝ) + ((D - 4 : ℕ) : ℝ) ≤ i + lossAt c t .right x P m := by exact_mod_cast k2
        exact le_abs.2 (.inl (by linarith))

end CriticalFK.P2122
