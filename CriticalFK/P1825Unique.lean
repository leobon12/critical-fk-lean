import CriticalFK.P1825Defs

/-! P1825: two trees with the same payload and the same mode, both with the facts of `P1825Defs`, are equal below the root.
First the choice of a question, then the comparison. No probability. -/
noncomputable section
open Set Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1825
open I01 P559
open P1294 (Labels FirstLabel RankedJump jumpSize nodeLife nodePath nodeLabels nodeMarks)
open P1295 (nodePerim)
open P1786 (Zero anyLabels orderOf)

/-! ### Choice of a question -/

theorem Fit.mono {ε ε' : ℝ} {l lam : Labels} {w : Plan} (h : Fit ε l lam w) (he : ε ≤ ε') : Fit ε' l lam w where
  raw := h.raw
  hit := h.hit
  win s hs := ⟨(h.win s hs).1, (h.win s hs).2.1, (h.win s hs).2.2.1.trans_le he, (h.win s hs).2.2.2⟩
  first := h.first
  rest s hs n hn hn' := by
    obtain ⟨x, h1, h2⟩ := h.rest s hs n hn hn'
    exact ⟨x, h1, by linarith⟩

/-- Labels which are dense, irrational and different from those of the entry: there is a question of every length and precision, and
the labels left out are exactly outside. -/
theorem fit_exact {l lam : Labels} (h : Spread l lam) {ε : ℝ} (hε : 0 < ε) (K : ℕ) : ∃ w : Plan, w.length = K ∧ Fit ε l lam w ∧
    ∀ s ∈ w, ∀ n < s.2.1, (∀ s' ∈ w, s'.2.1 ≠ n) → l n = .inr 1 := by
  induction K with
  | zero => exact ⟨[], rfl, ⟨by simp, by simp, by simp, by simp, by simp⟩, by simp⟩
  | succ K ih =>
    obtain ⟨w, hw, hf, hr⟩ := ih
    set A := (w.map (·.2.1)).sum + 1 with hA
    set B := (w.map (·.2.2)).sum + 1 with hB
    have hA' : ∀ s ∈ w, s.2.1 < A := fun s hs =>
      Nat.lt_succ_of_le (List.single_le_sum (by simp) _ (List.mem_map_of_mem hs))
    have hB' : ∀ s ∈ w, s.2.2 < B := fun s hs =>
      Nat.lt_succ_of_le (List.single_le_sum (by simp) _ (List.mem_map_of_mem hs))
    -- the next label of the entry inside
    have hex : ∃ m, (∀ s ∈ w, s.2.1 < m) ∧ ∃ x, l m = .inr x ∧ x < 1 := by
      obtain ⟨m, hm, x, hx⟩ := h.many A
      exact ⟨m, fun s hs => (hA' s hs).trans_le hm, x, hx⟩
    set m := Nat.find hex with hmdef
    obtain ⟨m1, x, hx, hx1⟩ := Nat.find_spec hex
    have m2 : ∀ n < m, (∀ s ∈ w, s.2.1 < n) → l n = .inr 1 := by
      intro n hn hs
      obtain ⟨y, hy, -, hy1⟩ := h.inside n
      have := Nat.find_min hex hn
      push Not at this
      have := this hs y hy
      rw [hy, le_antisymm hy1 this]
    obtain ⟨x', hx', hx0, -⟩ := h.inside m
    obtain rfl : x = x' := Sum.inr.inj (hx.symm.trans hx')
    -- distance to the first labels of the pool
    have hd : ∃ η > 0, ∀ j < B, ∀ y, lam j = .inr y → η ≤ |y - x| := by
      have : ∀ N : ℕ, ∃ η > 0, ∀ j < N, ∀ y, lam j = .inr y → η ≤ |y - x| := by
        intro N
        induction N with
        | zero => exact ⟨1, one_pos, by simp⟩
        | succ N ih =>
          obtain ⟨η, h1, h2⟩ := ih
          obtain ⟨y, hy, -⟩ := h.real N
          have hne : 0 < |y - x| := abs_pos.2 (sub_ne_zero.2 fun e => h.apart N m (by rw [hy, hx, e]))
          refine ⟨min η |y - x|, lt_min h1 hne, fun j hj z hz => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
          · exact (min_le_left _ _).trans (h2 j hj z hz)
          · obtain rfl : y = z := Sum.inr.inj (hy.symm.trans hz)
            exact min_le_right _ _
      exact this B
    obtain ⟨η, hη, hd⟩ := hd
    set σ := min (min (ε/2) η) (min x (1 - x)) with hσ
    have s0 : 0 < σ := lt_min (lt_min (by linarith) hη) (lt_min hx0 (by linarith))
    have s1 : σ ≤ ε/2 := (min_le_left _ _).trans (min_le_left _ _)
    have s2 : σ ≤ η := (min_le_left _ _).trans (min_le_right _ _)
    have s3 : σ ≤ x := (min_le_right _ _).trans (min_le_left _ _)
    have s4 : σ ≤ 1 - x := (min_le_right _ _).trans (min_le_right _ _)
    obtain ⟨a, a1, a2⟩ := exists_rat_btwn (show x - σ < x by linarith)
    obtain ⟨b, b1, b2⟩ := exists_rat_btwn (show x < x + σ by linarith)
    have hj : ∃ j y, lam j = .inr y ∧ (a:ℝ) ≤ y ∧ y ≤ b := by
      obtain ⟨j, y, e, c1, c2⟩ := h.dense a b (by linarith) (by linarith) (by linarith)
      exact ⟨j, y, e, c1.le, c2.le⟩
    set f := Nat.find hj with hfdef
    obtain ⟨y, hy, y1, y2⟩ := Nat.find_spec hj
    have hyir : Irrational y := by
      obtain ⟨z, hz, hz'⟩ := h.real f
      rwa [Sum.inr.inj (hy.symm.trans hz)]
    have hff : ∀ j < f, ∃ z, lam j = .inr z ∧ (z < a ∨ (b:ℝ) < z) := by
      intro j hjf
      obtain ⟨z, hz, -⟩ := h.real j
      refine ⟨z, hz, ?_⟩
      by_contra hc
      push Not at hc
      exact Nat.find_min hj hjf ⟨z, hz, hc.1, hc.2⟩
    have hfB : B ≤ f := by
      by_contra hc
      have := hd f (not_le.1 hc) y hy
      rcases abs_cases (y - x) with ⟨e, _⟩ | ⟨e, _⟩ <;> linarith
    refine ⟨w ++ [((a,b),m,f)], by simp [hw], ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [List.map_append, List.pairwise_append]
      exact ⟨hf.raw, by simp, fun p hp q hq => by
        obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hp
        rw [List.map_singleton, List.mem_singleton] at hq
        exact hq ▸ m1 s hs⟩
    · rw [List.map_append, List.pairwise_append]
      exact ⟨hf.hit, by simp, fun p hp q hq => by
        obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hp
        rw [List.map_singleton, List.mem_singleton] at hq
        exact hq ▸ (hB' s hs).trans_le hfB⟩
    · intro s hs
      rcases List.mem_append.1 hs with hs | hs
      · exact hf.win s hs
      · obtain rfl := List.mem_singleton.1 hs
        refine ⟨by dsimp only; linarith, by dsimp only; linarith, by dsimp only; linarith, ⟨x, hx, a2, b1⟩, y, hy, ?_, ?_⟩
        · exact lt_of_le_of_ne y1 fun e => hyir ⟨a, e⟩
        · exact lt_of_le_of_ne y2 fun e => hyir ⟨b, e.symm⟩
    · intro s hs j hj
      rcases List.mem_append.1 hs with hs | hs
      · exact hf.first s hs j hj
      · obtain rfl := List.mem_singleton.1 hs
        exact hff j hj
    all_goals
      have key : ∀ s ∈ w ++ [((a,b),m,f)], ∀ n < s.2.1, (∀ s' ∈ w ++ [((a,b),m,f)], s'.2.1 ≠ n) → l n = .inr 1 := by
        intro s hs n hn hne
        have hne' : ∀ s' ∈ w, s'.2.1 ≠ n := fun s' h' => hne s' (List.mem_append_left _ h')
        by_cases hc : ∃ s' ∈ w, n < s'.2.1
        · obtain ⟨s', h1, h2⟩ := hc
          exact hr s' h1 n h2 hne'
        · push Not at hc
          rcases List.mem_append.1 hs with hs | hs
          · exact absurd hn (not_lt.2 (hc s hs))
          · obtain rfl := List.mem_singleton.1 hs
            exact m2 n hn fun s' h' => lt_of_le_of_ne (hc s' h') (hne' s' h')
    · exact fun s hs n hn hne => ⟨1, key s hs n hn hne, by linarith⟩
    · exact key

/-- A label of the entry which lies inside is listed by every long question of high precision. -/
theorem Fit.listed {ε : ℝ} {l lam : Labels} {w : Plan} (h : Fit ε l lam w) {m : ℕ} {x : ℝ} (hx : l m = .inr x)
    (he : ε ≤ 1 - x) (hw : m + 2 ≤ w.length) : ∃ s ∈ w, s.2.1 = m := by
  by_contra hc
  push Not at hc
  have hmono : ∀ n (hn : n < (w.map (·.2.1)).length), n ≤ (w.map (·.2.1))[n] := by
    intro n
    induction n with
    | zero => intro _; exact Nat.zero_le _
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      have h2 := List.pairwise_iff_getElem.1 h.raw n (n+1) (by omega) hn (by omega)
      omega
  have hl : m + 1 < (w.map (·.2.1)).length := by rw [List.length_map]; omega
  have h1 := hmono (m+1) hl
  rw [List.getElem_map] at h1
  obtain ⟨y, hy, hy'⟩ := h.rest _ (List.getElem_mem (by simpa using hl)) m (by omega) hc
  rw [Sum.inr.inj (hx.symm.trans hy)] at he
  linarith

/-! ### Two routes -/

theorem routes_equal {w w' : S12.SidePath} {D D' : ℝ≥0∞} (hD : 0 < D) (hD' : 0 < D')
    (up : ∀ t : ℝ≥0, (t : ℝ≥0∞) < D → ∃ ρ > 0, P1291.Held w t ρ)
    (up' : ∀ t : ℝ≥0, (t : ℝ≥0∞) < D' → ∃ ρ > 0, P1291.Held w' t ρ)
    (low : ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ≥0, 0 < ρ ∧ ∀ q : ℝ≥0, D ≤ ((q + ρ : ℝ≥0) : ℝ≥0∞) → ∀ a : Fin 2, |w q a| ≤ ε)
    (low' : ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ≥0, 0 < ρ ∧ ∀ q : ℝ≥0, D' ≤ ((q + ρ : ℝ≥0) : ℝ≥0∞) → ∀ a : Fin 2, |w' q a| ≤ ε)
    (h : ∀ q : ℝ≥0, (q : ℝ≥0∞) < D → (q : ℝ≥0∞) < D' → w q = w' q) : D = D' ∧ w = w' := by
  have key : ∀ {w w' : S12.SidePath} {D D' : ℝ≥0∞}, 0 < D →
      (∀ t : ℝ≥0, (t : ℝ≥0∞) < D' → ∃ ρ > 0, P1291.Held w' t ρ) →
      (∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ≥0, 0 < ρ ∧ ∀ q : ℝ≥0, D ≤ ((q + ρ : ℝ≥0) : ℝ≥0∞) → ∀ a : Fin 2, |w q a| ≤ ε) →
      (∀ q : ℝ≥0, (q : ℝ≥0∞) < D → (q : ℝ≥0∞) < D' → w q = w' q) → D' ≤ D := by
    intro w w' D D' h0 hu hl h
    by_contra hlt
    push Not at hlt
    have hc : ((D.toNNReal : ℝ≥0) : ℝ≥0∞) = D := ENNReal.coe_toNNReal (hlt.trans_le le_top).ne
    set E := D.toNNReal
    have hE : 0 < E := by rw [← ENNReal.coe_pos, hc]; exact h0
    obtain ⟨δ, hδ, hb⟩ := hu E (hc ▸ hlt)
    obtain ⟨η, hη, hs⟩ := hl (δ / 2) (half_pos hδ)
    have h1 : E - min η (E / 2) < E := tsub_lt_self hE (lt_min hη (half_pos hE))
    have h2 : E ≤ E - min η (E / 2) + η := by
      refine le_trans ?_ (add_le_add_right (min_le_left η (E / 2)) _)
      exact le_tsub_add
    have h3 : ((E - min η (E / 2) : ℝ≥0) : ℝ≥0∞) < D := by rw [← hc]; exact ENNReal.coe_lt_coe.2 h1
    have h4 := hs _ (by rw [← hc]; exact ENNReal.coe_le_coe.2 h2) 0
    rw [h _ h3 (h3.trans hlt)] at h4
    have h5 := hb _ h1.le 0
    linarith [le_abs_self (w' (E - min η (E / 2)) 0)]
  have after : ∀ {w : S12.SidePath} {D : ℝ≥0∞},
      (∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ≥0, 0 < ρ ∧ ∀ q : ℝ≥0, D ≤ ((q + ρ : ℝ≥0) : ℝ≥0∞) → ∀ a : Fin 2, |w q a| ≤ ε) →
      ∀ q : ℝ≥0, D ≤ q → w q = 0 := by
    intro w D hl q hq
    ext a
    refine abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
    obtain ⟨δ, -, hb⟩ := hl ε hε
    rw [zero_add]
    exact hb q (hq.trans (ENNReal.coe_le_coe.2 (le_add_of_nonneg_right zero_le))) a
  have hd : D = D' := le_antisymm (key hD' up low' fun q a b => (h q b a).symm) (key hD up' low h)
  refine ⟨hd, GMCTilings.CadlagPath.ext (funext fun q => ?_)⟩
  rcases lt_or_ge (q : ℝ≥0∞) D with hq | hq
  · exact h q hq (hd ▸ hq)
  · exact (after low q hq).trans (after low' q (hd ▸ hq)).symm

theorem Run.life_pos {v : S12.PrimaryNode} (h : Run v) (hp : 0 < nodePerim (.inr v)) : 0 < nodeLife v := by
  by_contra h0
  have h0 : nodeLife v = 0 := by simpa using h0
  have key : ∀ a : Fin 2, nodePath v 0 a = 0 := fun a => abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨δ, -, hb⟩ := h.low ε hε
    simpa using hb 0 (by rw [h0]; exact zero_le) a)
  have : nodePerim (.inr v) = nodePath v 0 0 + nodePath v 0 1 := rfl
  rw [key 0, key 1] at this
  linarith

end CriticalFK.P1825
