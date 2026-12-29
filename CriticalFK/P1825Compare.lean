import CriticalFK.P1825Unique

/-! P1825: comparison of two entries through one question. -/
noncomputable section
open Set Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1825
open I01 P559
open P1294 (Labels FirstLabel RankedJump jumpSize nodeLife nodePath nodeLabels nodeMarks)
open P1295 (nodePerim)
open P1786 (Zero anyLabels orderOf)

variable {i : ℕ} {u : BlockPayload} {e : EntryMode} {T T' Q : S12.PrimaryInput}

theorem perim_congr {v v' : S12.PrimaryNode} (h : v.2 = v'.2) : nodePerim (.inr v) = nodePerim (.inr v') := by
  obtain ⟨a, v⟩ := v; obtain ⟨b, v'⟩ := v'; obtain rfl : v = v' := h; rfl

/-- One question, two entries which agree above the node a: they agree at a, or their nodes there belong to one node of the
question. -/
theorem compare {κ κ' δ : ℝ} {w : Plan} {a a₁ a₂ : S12.Address} (hκ : 0 < κ) (hκ' : 0 < κ') (ha : a ≠ [])
    (hP : Plain T) (hP' : Plain T') (hR : Reg e T) (hR' : Reg e T')
    (hN : ∀ (b : S12.Address) (k k' : ℕ), k ≠ k' → nodePerim (Q (b ++ [k])) = nodePerim (Q (b ++ [k'])) → nodePerim (Q (b ++ [k])) ≤ 0)
    (h0 : nodeShape (T []) = nodeShape (T' [])) (ih : ∀ b, b ≠ [] → b.length < a.length → T b = T' b)
    (h : Matched κ δ w T Q a a₁) (h' : Matched κ' δ w T' Q a a₂) :
    ∃ v v', T a = .inr v ∧ T' a = .inr v' ∧ (v.2 = v'.2 ∨ (Zero T a ∧ Zero T' a) ∧ ∃ y, Soft δ w v y ∧ Soft δ w v' y) := by
  obtain ⟨l1, r, r1, d1, m1⟩ := h
  obtain ⟨l2, r', r1', d2, m2⟩ := h'
  have hlen : 0 < a.length := List.length_pos_iff.2 ha
  have peq : ∀ {r : ℕ} {T : S12.PrimaryInput} {κ : ℝ} {a₁ : S12.Address} {n : ℕ}, (∃ v v', T (a.take n) = .inr v ∧ Q (a₁.take n) = .inr v' ∧
      (n < r → Soft δ w v v') ∧ (r ≤ n → v.2 = v'.2) ∧ (n = r → κ ≤ v'.2.2.2.1) ∧ κ ≤ nodePerim (.inr v')) →
      nodePerim (T (a.take n)) = nodePerim (Q (a₁.take n)) := by
    rintro r T κ a₁ n ⟨v, v', e1, e2, e3, e4, -⟩
    rw [e1, e2]
    rcases lt_or_ge n r with hn | hn
    · exact (e3 hn).perim
    · exact perim_congr (e4 hn)
  have zero : ∀ n, n ≤ a.length → n < r → Zero T (a.take n) := by
    intro n hn hr j hj
    rw [List.length_take_of_le hn] at hj
    rw [List.take_take, min_eq_left hj]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · obtain ⟨v, hv, hs⟩ := hP.root
      rw [List.take_zero, hv]; exact hs
    · obtain ⟨v, v', e1, -, e3, -⟩ := m1 j hj0 (hj.trans hn)
      rw [e1]; exact (e3 (hj.trans_lt hr)).source.1
  have zero' : ∀ n, n ≤ a.length → n < r' → Zero T' (a.take n) := by
    intro n hn hr j hj
    rw [List.length_take_of_le hn] at hj
    rw [List.take_take, min_eq_left hj]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · obtain ⟨v, hv, hs⟩ := hP'.root
      rw [List.take_zero, hv]; exact hs
    · obtain ⟨v, v', e1, -, e3, -⟩ := m2 j hj0 (hj.trans hn)
      rw [e1]; exact (e3 (hj.trans_lt hr)).source.1
  -- parents have one route
  have parent : ∀ n < a.length, ∃ v v', T (a.take n) = .inr v ∧ T' (a.take n) = .inr v' ∧ nodePath v = nodePath v' ∧
      nodeLife v = nodeLife v' := by
    intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · obtain ⟨v, hv, -⟩ := hP.root
      obtain ⟨v', hv', -⟩ := hP'.root
      rw [List.take_zero]
      rw [hv, hv'] at h0
      simp only [nodeShape, Sum.inr.injEq, Prod.mk.injEq] at h0
      exact ⟨v, v', hv, hv', congrArg Prod.fst h0.2.2.2.2.2, h0.2.2.2.2.1⟩
    · obtain ⟨v, -, e1, -⟩ := m1 n hn0 hn.le
      have := ih (a.take n) (by rw [Ne, ← List.length_eq_zero_iff, List.length_take_of_le hn.le]; omega)
        (by rwa [List.length_take_of_le hn.le])
      exact ⟨v, v, e1, this ▸ e1, rfl, rfl⟩
  have same : ∀ n, n ≤ a.length → n ≤ r → n ≤ r' → a₁.take n = a₂.take n := by
    intro n
    induction n with
    | zero => simp
    | succ n hi =>
      intro hn hr hr'
      have hb := hi (by omega) (by omega) (by omega)
      have hn1 : n < a₁.length := by omega
      have hn2 : n < a₂.length := by omega
      have hna : n < a.length := by omega
      obtain ⟨v, v', e1, e2, hp, hl⟩ := parent n hna
      have t0 : a.take (n+1) = a.take n ++ [a[n]] := List.take_succ_eq_append_getElem hna
      have t1 : a₁.take (n+1) = a₁.take n ++ [a₁[n]] := List.take_succ_eq_append_getElem hn1
      have t2 : a₂.take (n+1) = a₁.take n ++ [a₂[n]] := by rw [List.take_succ_eq_append_getElem hn2, hb]
      have p1 := peq (m1 (n+1) (by omega) hn)
      have p2 := peq (m2 (n+1) (by omega) hn)
      obtain ⟨z, -, f1, -⟩ := m1 (n+1) (by omega) hn
      obtain ⟨z', -, f2, -⟩ := m2 (n+1) (by omega) hn
      obtain ⟨s, s1, s2⟩ := hR.kids _ (zero n hna.le (by omega)) v a[n] z e1 (t0 ▸ f1)
      obtain ⟨s', s1', s2'⟩ := hR'.kids _ (zero' n hna.le (by omega)) v' a[n] z' e2 (t0 ▸ f2)
      rw [← hp, ← hl] at s1'
      obtain rfl := s1.time_unique s1'
      have p3 : nodePerim (T (a.take (n+1))) = nodePerim (T' (a.take (n+1))) := by rw [f1, f2, s2, s2', hp]
      rw [t1, t2]
      by_contra hne
      have hk : a₁[n] ≠ a₂[n] := fun h => hne (by rw [h])
      have hle := hN (a₁.take n) _ _ hk (by rw [← t1, ← t2, ← p1, ← p2, p3])
      rw [← t1, ← p1] at hle
      rcases hP.pos (a.take (n+1)) (by rw [Ne, ← List.length_eq_zero_iff, List.length_take_of_le hn]; omega) with h | h
      · rw [f1] at h; cases h
      · linarith
  have hr : r ≤ a.length → r' ≤ r := by
    intro hr
    by_contra hlt
    push Not at hlt
    obtain ⟨-, y, -, g1, -, -, g2⟩ := m1 r r1 hr
    obtain ⟨_, y', _, g1', g2', _⟩ := m2 r r1 hr
    rw [← same r hr le_rfl hlt.le, g1] at g1'
    obtain rfl := Sum.inr.inj g1'
    have := (g2' hlt).source.2
    linarith [g2.1 rfl]
  have hr' : r' ≤ a.length → r ≤ r' := by
    intro hr
    by_contra hlt
    push Not at hlt
    obtain ⟨-, y, -, g1, -, -, g2⟩ := m2 r' r1' hr
    obtain ⟨_, y', _, g1', g2', _⟩ := m1 r' r1' hr
    rw [same r' hr hlt.le le_rfl, g1] at g1'
    obtain rfl := Sum.inr.inj g1'
    have := (g2' hlt).source.2
    linarith [g2.1 rfl]
  obtain ⟨v, y, e1, e2, e3, e4, -⟩ := m1 a.length hlen le_rfl
  obtain ⟨v', y', e1', e2', e3', e4', -⟩ := m2 a.length hlen le_rfl
  rw [List.take_length] at e1 e1'
  rw [List.take_of_length_le l1.le] at e2
  rw [List.take_of_length_le l2.le] at e2'
  refine ⟨v, v', e1, e1', ?_⟩
  by_cases hc : r ≤ a.length
  · have hrr : r = r' := le_antisymm (hr' ((hr hc).trans hc)) (hr hc)
    subst hrr
    have : a₁ = a₂ := by
      rw [← List.take_append_drop r a₁, ← List.take_append_drop r a₂, same r hc le_rfl le_rfl, d1, d2]
    rw [this, e2'] at e2
    obtain rfl := Sum.inr.inj e2
    exact .inl ((e4 hc).trans (e4' hc).symm)
  · have hc' : ¬ r' ≤ a.length := fun h => hc ((hr' h).trans h)
    have := same a.length le_rfl (by omega) (by omega)
    rw [List.take_of_length_le l1.le, List.take_of_length_le l2.le] at this
    rw [this, e2'] at e2
    obtain rfl := Sum.inr.inj e2
    have z1 := zero a.length le_rfl (by omega)
    have z2 := zero' a.length le_rfl (by omega)
    rw [List.take_length] at z1 z2
    exact .inr ⟨⟨z1, z2⟩, _, e3 (by omega), e3' (by omega)⟩

/-- **Payload and mode determine the tree of an entry below its root.** -/
theorem below_unique (hP : Plain T) (hP' : Plain T') (hR : Reg e T) (hR' : Reg e T') (hL : Link i u e T) (hL' : Link i u e T')
    (hN : NoTies i u) (hS : Spread e.2.2.1 (own u i)) (h0 : nodeShape (T []) = nodeShape (T' [])) :
    ∀ a, a ≠ [] → T a = T' a := by
  suffices H : ∀ n, ∀ a : S12.Address, a.length = n → a ≠ [] → T a = T' a from fun a ha => H _ a rfl ha
  intro n
  induction n using Nat.strong_induction_on with
  | _ n hn =>
  intro a hlen ha
  have ih : ∀ b, b ≠ [] → b.length < a.length → T b = T' b := fun b hb hl => hn _ (hlen ▸ hl) b rfl hb
  -- one question for every precision and every label
  have ask : ∀ (δ : ℝ) (m : ℕ), 0 < δ → ∃ v v', T a = .inr v ∧ T' a = .inr v' ∧ (v.2 = v'.2 ∨ (Zero T a ∧ Zero T' a) ∧ ∃ w y, Soft δ w v y ∧ Soft δ w v' y ∧
      ∀ x, e.2.2.1 m = .inr x → x < 1 → ∃ s ∈ w, s.2.1 = m) := by
    intro δ m hδ
    obtain ⟨K₁, h1⟩ := hL a ha δ hδ
    obtain ⟨K₂, h2⟩ := hL' a ha δ hδ
    obtain ⟨κ, hκ, ε, hε, h1⟩ := h1 (max (max K₁ K₂) (m+2)) ((le_max_left _ _).trans (le_max_left _ _))
    obtain ⟨κ', hκ', ε', hε', h2⟩ := h2 (max (max K₁ K₂) (m+2)) ((le_max_right _ _).trans (le_max_left _ _))
    obtain ⟨x, hx, -, hx1⟩ := hS.inside m
    set σ := if x < 1 then 1 - x else 1 with hσ
    have hσ0 : 0 < σ := by rw [hσ]; split_ifs <;> linarith
    obtain ⟨w, hw, hf, -⟩ := fit_exact hS (lt_min (lt_min hε hε') hσ0) (max (max K₁ K₂) (m+2))
    obtain ⟨a₁, g1⟩ := h1 w hw (hf.mono ((min_le_left _ _).trans (min_le_left _ _)))
    obtain ⟨a₂, g2⟩ := h2 w hw (hf.mono ((min_le_left _ _).trans (min_le_right _ _)))
    obtain ⟨v, v', e1, e2, e3⟩ := compare hκ hκ' ha hP hP' hR hR' (hN w) h0 ih g1 g2
    refine ⟨v, v', e1, e2, e3.imp_right fun ⟨hz, y, y1, y2⟩ => ⟨hz, w, y, y1, y2, fun z hz hz1 => ?_⟩⟩
    obtain rfl : x = z := Sum.inr.inj (hx.symm.trans hz)
    refine hf.listed hx ((min_le_right _ _).trans ?_) (hw ▸ le_max_right _ _)
    rw [hσ, ite_eq_left hz1]
  obtain ⟨v, v', e1, e2, -⟩ := ask 1 0 one_pos
  have ask : ∀ (δ : ℝ) (m : ℕ), 0 < δ → v.2 = v'.2 ∨ (Zero T a ∧ Zero T' a) ∧ ∃ w y, Soft δ w v y ∧ Soft δ w v' y ∧
      ∀ x, e.2.2.1 m = .inr x → x < 1 → ∃ s ∈ w, s.2.1 = m := by
    intro δ m hδ
    obtain ⟨z, z', f1, f2, h⟩ := ask δ m hδ
    rw [e1] at f1; rw [e2] at f2
    obtain rfl := Sum.inr.inj f1
    obtain rfl := Sum.inr.inj f2
    exact h
  have num : v.1 = v'.1 := (hP.number a v e1).trans (hP'.number a v' e2).symm
  rw [e1, e2]
  refine congrArg _ (Prod.ext num ?_)
  by_contra hne
  have ask : ∀ (δ : ℝ) (m : ℕ), 0 < δ → (Zero T a ∧ Zero T' a) ∧ ∃ w y, Soft δ w v y ∧ Soft δ w v' y ∧
      ∀ x, e.2.2.1 m = .inr x → x < 1 → ∃ s ∈ w, s.2.1 = m := fun δ m hδ => (ask δ m hδ).resolve_left hne
  obtain ⟨hz, w, y, s1, s2, -⟩ := ask 1 0 one_pos
  have r1 := hR.run a ha hz.1 v e1
  have r2 := hR'.run a ha hz.2 v' e2
  have pp : nodePerim (.inr v) = nodePerim (.inr v') := s1.perim.trans s2.perim.symm
  have p0 : 0 < nodePerim (.inr v) := by
    rcases hP.pos a ha with h | h
    · rw [e1] at h; cases h
    · rwa [e1] at h
  have hl : nodeLabels v = nodeLabels v' := by
    funext m
    obtain ⟨x, hx, -, hx1⟩ := hS.inside m
    rcases hx1.lt_or_eq with hlt | rfl
    · have hc : ∀ δ : ℝ, 0 < δ → ∃ y y', nodeLabels v m = .inr y ∧ nodeLabels v' m = .inr y' ∧ |y - y'| ≤ 2 * δ := by
        intro δ hδ
        obtain ⟨-, w, z, t1, t2, t3⟩ := ask δ m hδ
        obtain ⟨s, hs, rfl⟩ := t3 x hx hlt
        obtain ⟨y1, y2, q1, q2, q3⟩ := t1.labels s hs
        obtain ⟨y1', y2', q1', q2', q3'⟩ := t2.labels s hs
        obtain rfl : y2 = y2' := Sum.inr.inj (q2.symm.trans q2')
        refine ⟨y1, y1', q1, q1', ?_⟩
        have := abs_sub_le y1 y2 y1'
        rw [abs_sub_comm y2] at this
        linarith
      obtain ⟨y, y', q1, q2, -⟩ := hc 1 one_pos
      rw [q1, q2]
      refine congrArg _ (sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun δ hδ => ?_)))
      obtain ⟨z, z', q3, q4, q5⟩ := hc (δ/2) (by linarith)
      obtain rfl : y = z := Sum.inr.inj (q1.symm.trans q3)
      obtain rfl : y' = z' := Sum.inr.inj (q2.symm.trans q4)
      linarith
    · rw [hR.out a ha hz.1 v e1 m hx, hR'.out a ha hz.2 v' e2 m hx]
  have ho : (nodeMarks v).2.2.2 = (nodeMarks v').2.2.2 := by
    rw [hR.order a ha hz.1 v e1, hR'.order a ha hz.2 v' e2, hl]
  have st : nodePath v 0 = nodePath v' 0 := by
    obtain ⟨j, r, f, h1⟩ := r1.start
    obtain ⟨j', r', f', h2⟩ := r2.start
    rw [← hl] at f'
    obtain rfl := f.unique f'
    obtain rfl : r = r' := Sum.inr.inj (f.1.symm.trans f'.1)
    rw [h1, h2, pp]
  obtain ⟨d, q⟩ := routes_equal (r1.life_pos p0) (r2.life_pos (pp ▸ p0)) r1.up r2.up r1.low r2.low (by
    intro q hq hq'
    obtain ⟨t, ht, ht'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (lt_min hq hq')
    obtain ⟨t2, ht2, ht2'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ht'
    have hlt : t < t2 := by exact_mod_cast ht2
    have hδ : 0 < ((t2 - t : ℝ≥0) : ℝ) := by exact_mod_cast tsub_pos_of_lt hlt
    obtain ⟨-, w, y, t1, t3, -⟩ := ask _ 0 hδ
    have hsum : (t : ℝ≥0∞) + ENNReal.ofReal ((t2 - t : ℝ≥0) : ℝ) = t2 := by
      rw [ENNReal.ofReal_coe_nnreal, ← ENNReal.coe_add, add_tsub_cancel_of_le hlt.le]
    have a1 := (t1.route t (hsum ▸ ht2'.trans_le (min_le_left _ _))).2 q (by exact_mod_cast ht)
    have a2 := (t3.route t (hsum ▸ ht2'.trans_le (min_le_right _ _))).2 q (by exact_mod_cast ht)
    have := a1.trans a2.symm
    dsimp only at this
    rw [st] at this
    exact sub_left_injective this)
  have sg := s1.signs.trans s2.signs.symm
  have ar : v.2.2.2.2.2.1 = v'.2.2.2.2.2.1 := s1.area.trans s2.area.symm
  exact hne (Prod.ext (congrArg (fun p : Bool × Bool => p.1) sg) (Prod.ext (congrArg (fun p : Bool × Bool => p.2) sg) (Prod.ext (s1.source.1.trans s2.source.1.symm)
    (Prod.ext d (Prod.ext ar (Prod.ext q (Prod.ext hl ho)))))))

end CriticalFK.P1825
