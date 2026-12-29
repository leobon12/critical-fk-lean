import CriticalFK.P2089Side

/-! P2089. **Every caller with an inherited list has an allowed target, for large i.** The old slots of such a caller fill the places p up to bounds
which go to infinity: a bound on the right contains the size of the last bridge, a bound on the left lies above the target of the parent. -/
noncomputable section
open Set Filter Topology
open scoped Classical NNReal BigOperators
namespace CriticalFK.P2089
open I01 P1893 P1986 P1988
open P1302 (callers childStep readsTarget)
open P1751 (requests)
open P965 (IsCut sideLen low rimLen sourceAt targetAt)
open P1649 (Start Alive Rim)
open P873 (child)
open P1514 (birthStep)

variable {c : FiniteChartCode} {Q : ℕ → ℝ} {M : ℕ → MosaicMarks} {X : ℕ → PalmSample} {s : ChartScales} {n : S12.Address}

/-- The requests which work at the depth k or deeper. -/
def Deep (c : FiniteChartCode) (k : ℕ) : Set ℕ := {i | ∃ r, (requests c)[i]? = some r ∧ k ≤ r.address.length}

theorem deep_mono {k l : ℕ} (h : k ≤ l) : Deep c l ⊆ Deep c k := fun _ ⟨r, h1, h2⟩ => ⟨r, h1, h.trans h2⟩

/-- The old slots of a, upwards from an old slot, end at bounds which go to infinity. -/
def Bounds (c : FiniteChartCode) (Q : ℕ → ℝ) (M : ℕ → MosaicMarks) (X : ℕ → PalmSample) (a : S12.Address) (V : List (ℕ → ℤ)) : Prop :=
  (∀ r ∈ V, Cz c Q M X (Deep c a.length) r ∧ Tendsto r atTop atTop) ∧
  ∀ᶠ j in atTop, ∀ p p' : ℕ, p ≤ p' → (p' : ℤ) < rimLen (X j) a → Band (X j) a p → (Band (X j) a p' ↔ ∀ r ∈ V, (p' : ℤ) < r j)

/-- A caller with an inherited list has an old slot. -/
theorem some_band {P : ℝ} {m : MosaicMarks} {x : PalmSample} (D : Draft c P m x) {k : ℕ} (hs : child n k ∈ callers c) (hf : poolBirth x (child n k) ≠ child n k) :
    ∃ p, Band x (child n k) p := by
  obtain ⟨d, hd⟩ := caller_ex D hs
  obtain ⟨d', l, e, -, -, -, h⟩ := P1596.child_exists hd
  have hfr : d.fresh ≠ true := fun h => hf ((P1988.fresh_birth D hs).1 ((P1920.freshAt_eq hd).trans h))
  have h1 : ∃ v, v ∈ d.eligible := by
    rw [h] at hfr ⊢
    unfold detachedCaller at hfr ⊢
    cases he : e.step with
    | face => rw [he] at hfr; exact absurd rfl hfr
    | bridge =>
      rw [he] at hfr
      dsimp only at hfr ⊢
      split_ifs at hfr ⊢ with h2
      · exact absurd rfl hfr
      · exact List.exists_mem_of_ne_nil _ h2
  obtain ⟨v, hv⟩ := h1
  obtain ⟨p, hp⟩ := Elig.rim ⟨d, hd, hv⟩
  exact ⟨p, v, hp, d, hd, hv⟩

/-- The place of the target of a reader is an old slot. -/
theorem target_band {P : ℝ} {m : MosaicMarks} {x : PalmSample} (D : Draft c P m x) (hn : readsTarget c n) {R T S : ℕ} (F : Start x n R T S) : Band x n T := by
  obtain ⟨v, ι, ⟨d, hd, ht⟩, -, h3, -⟩ := reader_data D hn
  exact ⟨v, (F.tgt v).1 h3, d, hd, (P656.target_spec ht).1⟩

variable (H : Run c Q M X s)
include H

/-- The jump at which a caller with an inherited list leaves is a bridge, and its rim is the size of this bridge. -/
theorem rim_bridge {k : ℕ} (hs : child n k ∈ callers c) (hf : poolBirth (X 0) (child n k) ≠ child n k) :
    ∃ i ε σ, (requests c)[i]? = some (.bridge n ε) ∧ (∀ j, P1981.Kid c (Q j) (M j) (X j) n k i (.bridge n ε)) ∧
      (∀ j, rimLen (X j) (child n k) = P865.cutAt (X j) (Q j) (M j) c.key.requests i) ∧
      ∀ᶠ j in atTop, ∃ e, ∃ l : ℕ, (mosaicTrace (X j) n)[birthStep (X j) n k]? = some e ∧ e.step = .bridge σ l ∧ rimLen (X j) (child n k) = l := by
  obtain ⟨i, r, σ, K, B⟩ := bridge_at H.firm hs hf
  have hb : ∀ j, ∃ z e, P965.BornAt (X j) (Q j) c.key.requests (M j) n (child n k) i z e ∧ (pcs c (Q j) (M j) (X j) i r).events = [e] ∧
      (if P1923.isUp r then ∃ s runs, e.step = .face s runs else ∃ s k, e.step = .bridge s k) := fun j => by
    obtain ⟨h1, h2⟩ := P1981.kid_ne n k
    have h3 := P1596.child_drop n k
    obtain ⟨i', r', B'⟩ := P1986.by_ex (H.draft j) hs h1 h2
    have g := P1986.jump_see (H.draft j) (K j).get (K j).jump
    obtain ⟨z, e, g1, g2, g3⟩ := g
    rw [(K j).addr] at g1
    obtain ⟨z', e', g4, -⟩ := (K j).born
    obtain rfl := Option.some.inj (g1.1.symm.trans g4.1.1)
    obtain rfl := Option.some.inj (g1.2.symm.trans g4.1.2)
    exact ⟨z, e, g4, g2, g3⟩
  have hu : P1923.isUp r = false := by
    obtain ⟨j, z, e, l, b1, b2, b3, -⟩ := B.exists
    obtain ⟨z', e', b1', -, b4⟩ := hb j
    obtain rfl := Option.some.inj (b1.1.2.symm.trans b1'.1.2)
    by_contra hu
    rw [ite_eq_left (by simpa using hu), b3] at b4
    obtain ⟨_, _, h⟩ := b4; cases h
  obtain ⟨n', ε, rfl⟩ := not_up (K 0).jump hu
  obtain rfl : n' = n := (K 0).addr
  refine ⟨i, ε, σ, (K 0).get, K, fun j => ?_, B.mono fun j ⟨z, e, l, b1, b2, b3, b4, b5⟩ => ⟨e, l, b2, b3, b5⟩⟩
  obtain ⟨z, e, b1, b2, b3⟩ := hb j
  rw [ite_eq_right (by rw [hu]; simp)] at b3
  obtain ⟨σ', l, b3⟩ := b3
  rw [(born_rim b1).1 σ' l b3, P865.cutAt_eq (K 0).get b2 b3]

/-- A bound which contains the last bridge goes to infinity. -/
theorem bound_top {i : ℕ} {ε : ℚ} (hi : (requests c)[i]? = some (.bridge n ε)) {y : ℕ → ℤ}
    (hy : Cz c Q M X {i' | i' = i} fun j => y j - P865.cutAt (X j) (Q j) (M j) c.key.requests i)
    (hy' : Cz c Q M X (Deep c (n.length + 1)) fun j => y j - P865.cutAt (X j) (Q j) (M j) c.key.requests i) (h0 : ∀ᶠ j in atTop, 0 ≤ y j) :
    Cz c Q M X (Deep c (n.length + 1)) y ∧ Tendsto y atTop atTop := by
  constructor
  · have h1 : i ∉ Deep c (n.length + 1) := by
      rintro ⟨r, h1, h2⟩
      cases hi.symm.trans h1
      simp [MosaicRequest.address] at h2
    exact (hy'.add (cz_bridge hi h1)).congr (.of_forall fun j => by ring)
  · obtain ⟨q, h1, h2⟩ := bridge_ix (Q := Q) (M := M) (X := X) (S := {i' | i' = i}) hi rfl
    obtain ⟨κ, h3, h4⟩ := Comb.not_fixed (H.free ∅) h1 (ε := 1) one_ne_zero (y := y) (hy.congr (.of_forall fun j => by rw [h2]; ring))
    exact to_top H.scale h3 h4 h0

/-- **One generation.** -/
theorem bounds_child {k : ℕ} (hs : child n k ∈ callers c) (hf : poolBirth (X 0) (child n k) ≠ child n k) {V : List (ℕ → ℤ)}
    (hV : Bounds c Q M X n V) (h0 : poolBirth (X 0) n ≠ n → (∀ j, sourceAt (X j) n = 0) ∧ Cz c Q M X (Deep c n.length) fun j => rimLen (X j) n)
    (h1 : poolBirth (X 0) n = n → V = []) : ∃ V', Bounds c Q M X (child n k) V' := by
  obtain ⟨i, ε, σ, hi, K, hrim, B⟩ := rim_bridge H hs hf
  have E := H.firm
  have hr : readsTarget c n := P1981.kid_reads (H.draft 0) hs
  have hn : n ∈ callers c := P1981.kid_mem hs
  have cb : IsCut c.key.requests n (.beforeJump i) := .before hi rfl rfl
  have hf' : ∀ j, poolBirth (X j) (child n k) ≠ child n k := fun j => by rw [(H.kind 0 j).birth _ hs]; exact hf
  obtain ⟨V1, V2⟩ := hV
  -- the length of the side before the bridge, its least value, its first value
  let L : ℕ → ℤ := fun j => (sideLen (X j) n (stp c (Q j) (M j) (X j) n (.beforeJump i)) σ : ℤ)
  let W : ℕ → ℤ := fun j => (low (X j) n 0 (stp c (Q j) (M j) (X j) n (.beforeJump i)) σ : ℤ)
  let Z : ℕ → ℤ := fun j => (sideLen (X j) n 0 σ : ℤ)
  let κ : ℕ → ℤ := fun j => P865.cutAt (X j) (Q j) (M j) c.key.requests i
  have hdeep : ∀ i' r, (requests c)[i']? = some r → r.address = n → i' ∉ Deep c (n.length + 1) := by
    rintro i' r h1 h2 ⟨r', h3, h4⟩
    cases h1.symm.trans h3
    rw [h2] at h4; omega
  have c1 : Clear c Q M X (Deep c (n.length + 1)) n (stp c (Q 0) (M 0) (X 0) n (.beforeJump i)) := fun i' r h1 h2 _ _ => hdeep i' r h1 h2
  have c2 : Clear c Q M X {i' | i' = i} n (stp c (Q 0) (M 0) (X 0) n (.beforeJump i)) := by
    rintro i' r - - - h4 rfl
    exact lt_irrefl _ h4
  have l1 : Cz c Q M X (Deep c (n.length + 1)) fun j => L j - Z j := side_cz H hn σ _ _ cb rfl c1
  have l2 : Cz c Q M X {i' | i' = i} fun j => L j - Z j := side_cz H hn σ _ _ cb rfl c2
  have w1 : Cz c Q M X (Deep c (n.length + 1)) fun j => W j - Z j := low_cz H hn σ _ _ cb rfl c1
  have w2 : Cz c Q M X {i' | i' = i} fun j => W j - Z j := low_cz H hn σ _ _ cb rfl c2
  have sub1 : Deep c (n.length + 1) ⊆ Deep c n.length := deep_mono (Nat.le_succ _)
  have sub2 : {i' | i' = i} ⊆ Deep c n.length := by rintro _ rfl; exact ⟨_, hi, le_rfl⟩
  have hL : Tendsto L atTop atTop := (E.large n hr _ _ cb cb (fun _ => le_rfl) σ).congr fun j => by rw [P965.low_self]
  have start : ∀ j, ∃ R T S, Start (X j) n R T S := fun j => (firm_start E hr j).2
  -- one stage
  have key : ∀ᶠ j in atTop, ∀ p : ℕ, (p : ℤ) < κ j → ∃ g : ℕ, (σ = .left → (g : ℤ) = L j - 1 - p) ∧ (σ = .right → (g : ℤ) = L j - κ j + p) ∧
      ∀ R T S, Start (X j) n R T S → (Band (X j) (child n k) p ↔ (g : ℤ) < W j ∧ Band (X j) n (if σ = .left then (T + R - 1 - g) % R else (T + 1 + g) % R)) := by
    filter_upwards [B] with j ⟨e, l, b1, b2, b3⟩ p hp
    have hl : κ j = l := (hrim j).symm.trans b3
    have hp : p < l := by rw [hl] at hp; exact_mod_cast hp
    obtain ⟨R, T, S, F⟩ := start j
    have e1 : stp c (Q j) (M j) (X j) n (.beforeJump i) = birthStep (X j) n k := (K j).step
    obtain ⟨g, -, g1, g2, g3⟩ := band_child (H.draft j) hs (hf' j) F b1 b2 hp
    refine ⟨g, fun h => ?_, fun h => ?_, fun R' T' S' F' => ?_⟩
    · subst h; have := g1 rfl; simp only [L, e1]; omega
    · subst h; have := g2 rfl; simp only [L, e1, hl]; omega
    · have a1 : R' = R := by have := F'.rim_eq.symm.trans F.rim_eq; exact_mod_cast this
      have a2 : T' = T := by have := F'.tgt_eq.symm.trans F.tgt_eq; exact_mod_cast this
      subst a1 a2
      rw [g3]; simp only [W, e1, Nat.cast_lt]
  have hWZ : ∀ j, W j ≤ Z j := fun j => by
    have := P1649.low_le (x := X j) (n := n) le_rfl (Nat.zero_le (stp c (Q j) (M j) (X j) n (.beforeJump i))) σ
    exact Nat.cast_le.2 this
  have some : ∀ᶠ j in atTop, ∃ p : ℕ, (p : ℤ) < κ j ∧ Band (X j) (child n k) p := .of_forall fun j => by
    obtain ⟨p, hp⟩ := some_band (H.draft j) hs (hf' j)
    obtain ⟨v, hv, -⟩ := id hp
    exact ⟨p, (rim_lt hv).trans_eq (hrim j), hp⟩
  have hlen : (child n k).length = n.length + 1 := P873.child_length ..
  -- the target of the parent lies below its bounds
  have top : ∀ᶠ j in atTop, ∀ r ∈ V, targetAt (X j) n < r j := by
    filter_upwards [V2] with j V2
    obtain ⟨R, T, S, F⟩ := start j
    rw [F.tgt_eq]
    have hT := target_band (H.draft j) hr F
    exact (V2 T T le_rfl (by rw [F.rim_eq]; exact_mod_cast F.hT) hT).1 hT
  -- the places in the parent
  have place : ∀ j, (∀ j, sourceAt (X j) n = 0) → ∀ R T S, Start (X j) n R T S → ∀ g : ℕ, (g : ℤ) < W j →
      (((if σ = .left then (T + R - 1 - g) % R else (T + 1 + g) % R : ℕ) : ℤ) = if σ = .left then targetAt (X j) n - 1 - g else targetAt (X j) n + 1 + g) ∧
      (if σ = .left then (T + R - 1 - g) % R else (T + 1 + g) % R) < R := by
    intro j hS R T S F g hg
    have hS := hS j
    rw [F.src_eq] at hS
    have hS : S = 0 := by exact_mod_cast hS
    have h9 := F.len; have h10 := F.cyc; have h11 := F.hT
    have hgZ : (g : ℤ) < Z j := hg.trans_le (hWZ j)
    have hgZ : g < sideLen (X j) n 0 σ := Nat.cast_lt.1 hgZ
    rw [F.tgt_eq]
    refine ⟨?_, by split_ifs <;> exact Nat.mod_lt _ (by omega)⟩
    cases σ with
    | left =>
      simp only [ite_true]
      rw [show T + R - 1 - g = (T - 1 - g) + R by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    | right =>
      simp only [reduceCtorEq, ite_false]
      rw [Nat.mod_eq_of_lt (by omega)]
      push_cast; ring
  -- first lengths, if the source is 0
  have first : (∀ j, sourceAt (X j) n = 0) → ∀ j, Z j = if σ = .left then targetAt (X j) n - 1 else rimLen (X j) n - 1 - targetAt (X j) n := by
    intro hS j
    obtain ⟨R, T, S, F⟩ := start j
    have hS := hS j
    rw [F.src_eq] at hS
    have hS : S = 0 := by exact_mod_cast hS
    have h9 := F.len; have h10 := F.cyc; have h11 := F.hT
    rw [F.tgt_eq, F.rim_eq]
    cases σ <;> simp only [Z, ite_true, reduceCtorEq, ite_false] <;> omega
  cases σ with
  | left =>
    refine ⟨V.map fun r j => r j - targetAt (X j) n + L j, fun r' hr' => ?_, ?_⟩
    · obtain ⟨r, hr0, rfl⟩ := List.mem_map.1 hr'
      have hb : poolBirth (X 0) n ≠ n := fun h => by rw [h1 h] at hr0; simp at hr0
      obtain ⟨hS, -⟩ := h0 hb
      rw [hlen]
      constructor
      · refine ((((V1 r hr0).1.mono sub1).add l1).subc 1).congr (.of_forall fun j => ?_)
        have := first hS j
        rw [ite_eq_left rfl] at this
        rw [this]; ring
      · exact tendsto_atTop_mono' _ (top.mono fun j h => by have := h r hr0; dsimp only; omega) hL
    · filter_upwards [key, V2] with j key V2 p p' hpp hp' hB
      rw [hrim j] at hp'
      obtain ⟨g, g1, -, g3⟩ := key p (lt_of_le_of_lt (by exact_mod_cast hpp) hp')
      obtain ⟨g', g1', -, g3'⟩ := key p' hp'
      have g1 := g1 rfl
      have g1' := g1' rfl
      obtain ⟨R, T, S, F⟩ := start j
      obtain ⟨u1, u2⟩ := (g3 R T S F).1 hB
      have hlow : (g' : ℤ) < W j := by omega
      rw [g3' R T S F, and_iff_right hlow]
      by_cases hb : poolBirth (X 0) n = n
      · obtain rfl := h1 hb
        obtain ⟨v, hv⟩ := F.ex (p := (T + R - 1 - g') % R) (Nat.mod_lt _ (by have := F.hT; omega))
        rw [ite_eq_left rfl]
        simp only [List.map_nil, List.not_mem_nil, false_imp_iff, implies_true, iff_true]
        exact ⟨v, hv, elig_fresh (H.draft j) hn (by rw [(H.kind 0 j).birth _ hn]; exact hb) _ v hv⟩
      · obtain ⟨hS, -⟩ := h0 hb
        obtain ⟨q1, q2⟩ := place j hS R T S F g u1
        obtain ⟨q1', q2'⟩ := place j hS R T S F g' hlow
        simp only [ite_true] at q1 q2 q1' q2' u2 ⊢
        rw [V2 _ _ (by omega) (by rw [F.rim_eq]; exact_mod_cast q2') u2]
        simp only [List.forall_mem_map]
        refine forall₂_congr fun r _ => ?_
        constructor <;> intro <;> omega
  | right =>
    have main : ∀ᶠ j in atTop, ∀ p p' : ℕ, p ≤ p' → (p' : ℤ) < rimLen (X j) (child n k) → Band (X j) (child n k) p → (Band (X j) (child n k) p' ↔
        ∀ r ∈ (fun j => W j - L j + κ j) :: V.map fun r j => r j - targetAt (X j) n - L j + κ j - 1, (p' : ℤ) < r j) := by
      filter_upwards [key, V2] with j key V2 p p' hpp hp' hB
      rw [hrim j] at hp'
      obtain ⟨g, -, g1, g3⟩ := key p (lt_of_le_of_lt (by exact_mod_cast hpp) hp')
      obtain ⟨g', -, g1', g3'⟩ := key p' hp'
      have g1 := g1 rfl
      have g1' := g1' rfl
      obtain ⟨R, T, S, F⟩ := start j
      obtain ⟨u1, u2⟩ := (g3 R T S F).1 hB
      rw [g3' R T S F, List.forall_mem_cons]
      refine (and_congr_right fun hlow => ?_).trans (and_congr_left' (by dsimp only; constructor <;> intro <;> omega))
      by_cases hb : poolBirth (X 0) n = n
      · obtain rfl := h1 hb
        obtain ⟨v, hv⟩ := F.ex (p := (T + 1 + g') % R) (Nat.mod_lt _ (by have := F.hT; omega))
        rw [ite_eq_right (by simp)]
        simp only [List.map_nil, List.not_mem_nil, false_imp_iff, implies_true, iff_true]
        exact ⟨v, hv, elig_fresh (H.draft j) hn (by rw [(H.kind 0 j).birth _ hn]; exact hb) _ v hv⟩
      · obtain ⟨hS, -⟩ := h0 hb
        obtain ⟨q1, q2⟩ := place j hS R T S F g u1
        obtain ⟨q1', q2'⟩ := place j hS R T S F g' hlow
        simp only [reduceCtorEq, ite_false] at q1 q2 q1' q2' u2 ⊢
        rw [V2 _ _ (by omega) (by rw [F.rim_eq]; exact_mod_cast q2') u2]
        simp only [List.forall_mem_map]
        refine forall₂_congr fun r _ => ?_
        constructor <;> intro <;> omega
    refine ⟨_, fun r' hr' => ?_, main⟩
    have hpos : ∀ᶠ j in atTop, 0 ≤ r' j := by
      filter_upwards [main, some] with j main ⟨p, hp, hB⟩
      have := (main p p le_rfl (by rw [hrim j]; exact hp) hB).1 hB r' hr'
      omega
    rw [hlen]
    rcases List.mem_cons.1 hr' with rfl | hr'
    · exact bound_top H hi ((w2.sub l2).congr (.of_forall fun j => by dsimp only [κ]; ring)) ((w1.sub l1).congr (.of_forall fun j => by dsimp only [κ]; ring)) hpos
    · obtain ⟨r, hr0, rfl⟩ := List.mem_map.1 hr'
      have hb : poolBirth (X 0) n ≠ n := fun h => by rw [h1 h] at hr0; simp at hr0
      obtain ⟨hS, hR⟩ := h0 hb
      have e : ∀ j, r j - rimLen (X j) n - (L j - Z j) = r j - targetAt (X j) n - L j + κ j - 1 - κ j := fun j => by
        have := first hS j
        rw [ite_eq_right (by simp)] at this
        rw [this]; ring
      exact bound_top H hi ((((V1 r hr0).1.mono sub2).sub (hR.mono sub2)).sub l2 |>.congr (.of_forall fun j => (e j).symm))
        ((((V1 r hr0).1.mono sub1).sub (hR.mono sub1)).sub l1 |>.congr (.of_forall fun j => (e j).symm)) hpos

theorem bounds_all : ∀ (l : ℕ) (a : S12.Address), a.length = l → a ∈ callers c → ∃ V, Bounds c Q M X a V ∧
    (poolBirth (X 0) a ≠ a → (∀ j, sourceAt (X j) a = 0) ∧ Cz c Q M X (Deep c a.length) fun j => rimLen (X j) a) ∧ (poolBirth (X 0) a = a → V = []) := by
  have hfresh : ∀ {a}, a ∈ callers c → poolBirth (X 0) a = a → Bounds c Q M X a [] := fun ha hf => by
    refine ⟨by simp, .of_forall fun j p p' _ h _ => ?_⟩
    obtain ⟨v, hv⟩ := rim_ex h
    simp only [List.not_mem_nil, false_imp_iff, implies_true, iff_true]
    exact ⟨v, hv, elig_fresh (H.draft j) ha (by rw [(H.kind 0 j).birth _ ha]; exact hf) p' v hv⟩
  intro l
  induction l with
  | zero =>
    intro a h ha
    obtain rfl := List.eq_nil_of_length_eq_zero h
    have hf : poolBirth (X 0) [] = [] := by
      by_contra hf
      exact (P1988.birth_parent (H.draft 0) ha hf).1 rfl
    exact ⟨[], hfresh ha hf, fun h => absurd hf h, fun _ => rfl⟩
  | succ l ih =>
    intro a h ha
    by_cases hf : poolBirth (X 0) a = a
    · exact ⟨[], hfresh ha hf, fun h => absurd hf h, fun _ => rfl⟩
    obtain ⟨p1, p2, -⟩ := P1988.birth_parent (H.draft 0) ha hf
    obtain ⟨k, hk⟩ := P1596.child_of p1 p2
    obtain ⟨V, h1, h2, h3⟩ := ih a.dropLast (by rw [List.length_dropLast]; omega) (P1596.drop_mem ha p1 p2)
    rw [hk] at ha hf ⊢
    obtain ⟨V', h4⟩ := bounds_child H ha hf h1 h2 h3
    refine ⟨V', h4, fun _ => ⟨fun j => (elig_child (H.draft j) ha (by rw [(H.kind 0 j).birth _ ha]; exact hf)).1, ?_⟩, fun h => absurd h hf⟩
    obtain ⟨i, ε, σ, g1, -, g2, -⟩ := rim_bridge H ha hf
    refine (cz_bridge g1 ?_).congr (.of_forall g2)
    rintro ⟨r, h5, h6⟩
    cases g1.symm.trans h5
    rw [P873.child_length] at h6
    simp [MosaicRequest.address] at h6

/-- **For large i each caller with an inherited list may take a slot.** -/
theorem may_ev {a : S12.Address} (ha : a ∈ callers c) (hf : poolBirth (X 0) a ≠ a) : ∀ᶠ j in atTop, ∃ v, May (X j) a v := by
  obtain ⟨V, ⟨h1, h2⟩, h3, -⟩ := bounds_all H _ a rfl ha
  obtain ⟨h3, -⟩ := h3 hf
  have h4 : ∀ᶠ j in atTop, ∀ r ∈ V, (1 : ℤ) < r j := by
    have := (eventually_all_finset V.toFinset (l := atTop) (p := fun r j => (1 : ℤ) < r j)).2 fun r hr => (h1 r (List.mem_toFinset.1 hr)).2.eventually_gt_atTop 1
    exact this.mono fun j hj r hr => hj r (List.mem_toFinset.2 hr)
  have h5 : Tendsto (fun j => rimLen (X j) a) atTop atTop := by
    obtain ⟨l, h5, h6⟩ := (rim_cb (E := ∅) H ha).2
    exact tendsto_intCast_atTop_iff.1 (P1645.top_of H.scale h5 h6)
  filter_upwards [h2, h4, h5.eventually_gt_atTop 1] with j h2 h4 h5
  obtain ⟨p1, p2, -⟩ := P1988.birth_parent (H.draft 0) ha hf
  obtain ⟨k, hk⟩ := P1596.child_of p1 p2
  obtain ⟨p, hp⟩ : ∃ p, Band (X j) a p := by
    rw [hk] at ha hf ⊢
    exact some_band (H.draft j) ha (by rw [(H.kind 0 j).birth _ ha]; exact hf)
  have key : ∃ p, 1 ≤ p ∧ Band (X j) a p := by
    rcases Nat.eq_zero_or_pos p with rfl | h6
    · exact ⟨1, le_rfl, (h2 0 1 (by norm_num) (by exact_mod_cast h5) hp).2 fun r hr => by exact_mod_cast h4 r hr⟩
    · exact ⟨p, h6, hp⟩
  obtain ⟨p, h6, h7⟩ := key
  obtain ⟨v, hv, -⟩ := id h7
  exact ⟨v, (may_iff (h3 j) hv).2 ⟨h6, h7⟩⟩

end CriticalFK.P2089
