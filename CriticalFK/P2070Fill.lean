import CriticalFK.P2070Ends
import CriticalFK.P1885Final
import CriticalFK.P1932
import CriticalFK.P1934
import CriticalFK.P1886Zero

/-! P2070: **the good sample of c has every class of c'** (`filled2_of`). After `P1885.filled_of`: two ends follow each other at the good sample only in the forced pairs (`Rare`), and the types of the
forced ends pass from code to code (`ty_mate`), so `P1885.Forced` for c' applies. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical
namespace CriticalFK.P2070
open I01 S08 P866 P1885
open P1801 (prts endAt OnceAll IsEnd once find_mem last_pos)
open P965 (endOf)
open P1800 (labels labels_mem)
open P865 (firstAt)

variable {c c' : FiniteChartCode} {s : BoundaryPort} {x x' : PalmSample} {P P' : ℝ} {m m' : MosaicMarks} {e e' : ℕ} {δ : Bool} {i : ℕ} {r r' : MosaicRequest}

/-- An operation begins at the step 0 in both codes or in none. -/
theorem zero_mate (K : Kin c c') (hx : c.Realized x P m) (hx' : c'.Realized x' P' m') (hi : (P866.reqs c)[i]? = some r) (hm : moves r = true) (h : firstAt x P m (P865.reqs c) i = 0) :
    firstAt x' P' m' (P865.reqs c') i = 0 := by
  by_contra h'
  rw [P1804.first_eq] at h h'
  obtain ⟨r1, k1, k2, -⟩ := form_get K.form hi
  obtain ⟨i', r', h1, h2, h3, h4, -⟩ := K.steady'.2 x' P' m' hx' i r1 k1 (by rw [SR.moves k2]; exact hm) 0 (Nat.pos_of_ne_zero h')
  obtain ⟨r2, l1, l2, -⟩ := form_get K.symm.form h1
  have := (K.walk _ _ _ _ _ _ hx hx').order i i' r r2 hi l1 hm (by rw [SR.moves l2]; exact h2) ((form_address K.form hi l1 k1 h1).1 h3.symm)
  omega

/-- **The type of a forced end passes over.** -/
theorem ty_mate (K : Kin c c') (hx : c.Realized x P m) (hx' : c'.Realized x' P' m') (h : Ty c x P m e δ) (hM : Match2 c x P m e c' x' P' m' e') : Ty c' x' P' m' e' δ := by
  have O := K.once _ _ _ hx
  have O' := K.once' _ _ _ hx'
  have port : ∀ {q l v}, endOf (labels x P c.key.requests m q) l = some v → q ∈ prts c := fun {q l v} h => by
    by_contra hq
    unfold labels at h
    rw [O.other q hq] at h
    cases l <;> cases h
  have fwd : ∀ {q l v v'}, endOf (labels x P c.key.requests m q) l = some v → Match2 c x P m v c' x' P' m' v' → endOf (labels x' P' c'.key.requests m' q) l = some v' := fun h hM =>
    match_end2 K hx hx' (port h) (O.nodup _ (port h)) (O'.nodup _ (K_mem K (port h))) hM h
  have back : ∀ {q l}, endOf (labels x' P' c'.key.requests m' q) l = some e' → q ∈ prts c → endOf (labels x P c.key.requests m q) l = some e := fun h hq =>
    match_end2 K.symm hx' hx (K_mem K hq) (O'.nodup _ (K_mem K hq)) (O.nodup _ hq) hM.symm h
  have get : ∀ {i r}, (P865.reqs c)[i]? = some r → ∃ r', (P865.reqs c')[i]? = some r' ∧ P1995.SameRequest r r' ∧ freshAt x r.address = freshAt x' r'.address := fun h =>
    let ⟨r', h1, h2, _⟩ := form_get K.form h; ⟨r', h1, h2, K.fresh hx hx' (mate_address K.form h h1)⟩
  cases h with
  | @paired i n ε k _ hi hk h1 h2 =>
    obtain ⟨r', g1, g2, -⟩ := get hi
    cases r' <;> first | exact g2.elim | skip
    exact .paired g1 hk (fwd h1 hM) fun h => h2 (back h (port h1))
  | @target i n t _ hi hf h =>
    obtain ⟨r', g1, g2, g3⟩ := get hi
    cases r' <;> first | exact g2.elim | skip
    rename_i n' t'
    refine .target g1 (fun hh => hf ⟨?_, g3.trans hh.2⟩) (fwd h hM)
    have g2 : P1995.SameTime t t' := g2
    rw [hh.1] at g2
    cases t <;> first | rfl | exact g2.elim
  | @source i r k _ hi hm h0 hf hk h =>
    obtain ⟨r', g1, g2, g3⟩ := get hi
    exact .source g1 (by rw [SR.moves g2]; exact hm) (zero_mate K hx hx' hi hm h0) (g3 ▸ hf) hk (fwd h hM)
  | @first i n _ hi hf h =>
    obtain ⟨r', g1, g2, g3⟩ := get hi
    cases r' <;> first | exact g2.elim | skip
    rename_i n' t'
    have g2 : P1995.SameTime .start t' := g2
    cases t' <;> first | exact g2.elim | skip
    exact .first g1 (g3 ▸ hf) (fwd h hM)
  | @last i n _ hi hf h =>
    obtain ⟨r', g1, g2, g3⟩ := get hi
    cases r' <;> first | exact g2.elim | skip
    rename_i n' t'
    have g2 : P1995.SameTime .start t' := g2
    cases t' <;> first | exact g2.elim | skip
    exact .last g1 (g3 ▸ hf) (fwd h hM)

/-- **Every class of the realization of c' is there at the good sample of c.** -/
theorem filled2_of (K : Kin c c') (hx : c.Realized x P m) (hx' : c'.Realized x' P' m') (hF : Forced c') (hR : Rare c x P m) : Filled2 c x P m c' x' P' m' := by
  intro s hs ho ⟨u', d'⟩ hu
  have hs' := K_mem K hs
  have O := K.once _ _ _ hx
  have O' := K.once' _ _ _ hx'
  have lab : ∀ {h x P m v a}, (v, a) ∈ chartInterface x P h m s → v ∈ labels x P h m s := fun h => List.mem_map.2 ⟨_, h, rfl⟩
  -- a partner at the good sample
  have part : ∀ {e' a'}, (e', a') ∈ chartInterface x' P' c'.key.requests m' s → IsEnd c' x' P' m' e' →
      ∃ e a, Match2 c x P m e c' x' P' m' e' ∧ (e, a) ∈ chartInterface x P c.key.requests m s ∧ Near2 c x P m c' x' P' m' s a a' ∧ IsEnd c x P m e := by
    intro e' a' h1 h2
    obtain ⟨e, h3⟩ := match_ex2 K.symm hx' hx hs' (isEnd_iff.1 h2)
    obtain ⟨⟨_, a⟩, h4, rfl⟩ := List.mem_map.1 (match_mem2 K.symm hx' hx hs' h3 (lab h1))
    exact ⟨_, a, h3.symm, h4, match_near2 K hx hx' hs ho h3.symm h4 h1, isEnd_iff.2 h3.symm.left⟩
  have self : ∀ {e e'}, Match2 c x P m e c' x' P' m' e' → P1801.Match c' x' P' m' e' x' P' m' e' := fun ⟨k, _, h⟩ => ⟨k, h, h⟩
  by_cases hend : IsEnd c' x' P' m' u'
  · obtain ⟨e, a, -, h2, h3, -⟩ := part hu hend
    exact ⟨_, h2, h3⟩
  -- the ends on both sides
  have neq : ∀ {e a}, (e, a) ∈ chartInterface x' P' c'.key.requests m' s → IsEnd c' x' P' m' e → a ≠ d' := by
    rintro e a h1 h2 rfl
    have : e = u' := congrArg Prod.fst (P1801.at_pos (O'.sorted s hs' ho) h1 hu rfl)
    exact hend (this ▸ h2)
  obtain ⟨f, l, hfl⟩ : ∃ f l, labels x' P' c'.key.requests m' s = f :: l := List.exists_cons_of_ne_nil (List.ne_nil_of_mem (lab hu))
  have sorted := O'.sorted s hs' ho
  obtain ⟨a0, ha0, ea0, le0⟩ : ∃ a0, (f, a0) ∈ chartInterface x' P' c'.key.requests m' s ∧ IsEnd c' x' P' m' f ∧ a0 ≤ d' := by
    cases hI : chartInterface x' P' c'.key.requests m' s with
    | nil => rw [hI] at hu; cases hu
    | cons z I =>
      have hz : z.1 = f := by unfold labels at hfl; rw [hI] at hfl; exact (List.cons.inj hfl).1
      refine ⟨z.2, by simp [← hz], ⟨s, hs', false, by change (labels _ _ _ _ _).head? = _; rw [hfl]; rfl⟩, ?_⟩
      rw [hI] at hu sorted
      rcases List.mem_cons.1 hu with rfl | hu
      · exact le_rfl
      · exact ((List.pairwise_cons.1 sorted).1 _ hu).le
  obtain ⟨g, b0, hb0, eb0, le1⟩ : ∃ g b0, (g, b0) ∈ chartInterface x' P' c'.key.requests m' s ∧ IsEnd c' x' P' m' g ∧ d' ≤ b0 := by
    obtain ⟨z, hz⟩ : ∃ z, (labels x' P' c'.key.requests m' s).getLast? = some z := by rw [hfl]; exact ⟨_, List.getLast?_eq_getLast_of_ne_nil (by simp)⟩
    obtain ⟨⟨z, b0⟩, h1, rfl⟩ := List.mem_map.1 (List.mem_of_getLast? hz)
    refine ⟨z, b0, h1, ⟨s, hs', true, hz⟩, ?_⟩
    by_cases h : u' = z
    · exact (congrArg Prod.snd (once (O'.nodup s hs') hu h1 h)).le
    · obtain ⟨d, h2, h3⟩ := last_pos sorted hz hu h
      have := congrArg Prod.snd (once (O'.nodup s hs') h1 h2 rfl)
      dsimp only at this; omega
  obtain ⟨⟨e1', a1'⟩, h1, max1⟩ := ((chartInterface x' P' c'.key.requests m' s).toFinset.filter fun u => IsEnd c' x' P' m' u.1 ∧ u.2 < d').exists_max_image Prod.snd
    ⟨(f, a0), by simpa using ⟨ha0, ea0, lt_of_le_of_ne le0 (neq ha0 ea0)⟩⟩
  obtain ⟨⟨e2', a2'⟩, h2, min2⟩ := ((chartInterface x' P' c'.key.requests m' s).toFinset.filter fun u => IsEnd c' x' P' m' u.1 ∧ d' < u.2).exists_min_image Prod.snd
    ⟨(g, b0), by simpa using ⟨hb0, eb0, lt_of_le_of_ne le1 (neq hb0 eb0).symm⟩⟩
  simp only [Finset.mem_filter, List.mem_toFinset] at h1 h2 max1 min2
  obtain ⟨i1, E1', l1⟩ := h1
  obtain ⟨i2, E2', l2⟩ := h2
  have out : ∀ {e a}, (e, a) ∈ chartInterface x' P' c'.key.requests m' s → IsEnd c' x' P' m' e → a ≤ a1' ∨ a2' ≤ a := fun {e a} h h' => by
    rcases lt_or_gt_of_ne (neq h h') with h3 | h3
    · exact .inl (max1 (e, a) ⟨h, h', h3⟩)
    · exact .inr (min2 (e, a) ⟨h, h', h3⟩)
  obtain ⟨e1, a1, M1, j1, N1, E1⟩ := part i1 E1'
  obtain ⟨e2, a2, M2, j2, N2, E2⟩ := part i2 E2'
  have cmp : ∀ {a b a' b' : ℕ}, compare a b = compare a' b' → ((a < b ↔ a' < b') ∧ (b < a ↔ b' < a')) := fun {a b a' b'} h => by
    refine ⟨?_, ?_⟩
    · rw [← compare_lt_iff_lt, ← compare_lt_iff_lt, h]
    · rw [← compare_gt_iff_gt, ← compare_gt_iff_gt, h]
  have l12 : a1 < a2 := by
    obtain ⟨q, hq, l, hl⟩ := E1'
    have k1 := endAt_of O' hs' hl i1
    have hl2 : endOf (labels x P c.key.requests m q) l = some e1 := match_end2 K.symm hx' hx hq (O'.nodup q hq) (O.nodup q (K_mem K.symm hq)) M1.symm hl
    have k2 := endAt_of O hs hl2 j1
    have := N2 q l
    rw [k1, k2] at this
    exact (cmp (Option.some.inj this)).1.2 (by omega)
  by_cases hbet : ∃ u d, (u, d) ∈ chartInterface x P c.key.requests m s ∧ a1 < d ∧ d < a2
  · obtain ⟨u, d, k1, k2, k3⟩ := hbet
    refine ⟨(u, d), k1, fun r l => ?_⟩
    have n1 := N1 r l
    have n2 := N2 r l
    cases f1 : endAt c s x P m r l with
    | none =>
      rw [f1] at n1
      cases f2 : endAt c' s x' P' m' r l with
      | none => rfl
      | some f' => rw [f2] at n1; cases n1
    | some f =>
      rw [f1] at n1 n2
      cases f2 : endAt c' s x' P' m' r l with
      | none => rw [f2] at n1; cases n1
      | some f' =>
        rw [f2] at n1 n2
        obtain ⟨p1, p2⟩ := cmp (Option.some.inj n1)
        obtain ⟨p3, p4⟩ := cmp (Option.some.inj n2)
        obtain ⟨e, he, hE⟩ := endAt_some O' f2
        change some (compare f d) = some (compare f' d')
        congr 1
        rcases out he hE with h | h
        · rw [compare_lt_iff_lt.2 (show f < d by omega), compare_lt_iff_lt.2 (show f' < d' by omega)]
        · rw [compare_gt_iff_gt.2 (show f > d by omega), compare_gt_iff_gt.2 (show f' > d' by omega)]
  · exfalso
    push Not at hbet
    have hN : Nxt c x P m s e1 e2 := ⟨a1, a2, j1, j2, l12, fun u d h h' => by have := hbet u d h h'.1; omega⟩
    obtain ⟨w, b, n1, n2, n3, n4⟩ := nxt_ex i1 hu l1
    obtain ⟨w', b', n1', n2', n3', n4'⟩ := nxt_ex' i2 hu l2
    have no1 : ¬ IsEnd c' x' P' m' w := fun h => by
      rcases out n2 h with h3 | h3 <;> omega
    have no2 : ¬ IsEnd c' x' P' m' w' := fun h => by
      rcases out n2' h with h3 | h3 <;> omega
    by_cases hk : s.2.2 = 0
    · rcases hR s hs ho e1 e2 (by unfold Suc; rwa [ite_eq_left hk]) E1 E2 with h | h
      · exact no1 (hF _ _ _ _ _ _ hx' hx' _ _ _ (ty_mate K hx hx' h M1) (self M1) s hs' ho w (by rw [ite_eq_left rfl]; unfold Suc; rwa [ite_eq_left hk]))
      · exact no2 (hF _ _ _ _ _ _ hx' hx' _ _ _ (ty_mate K hx hx' h M2) (self M2) s hs' ho w' (by rw [ite_eq_right (by simp)]; unfold Suc; rwa [ite_eq_left hk]))
    · rcases hR s hs ho e2 e1 (by unfold Suc; rwa [ite_eq_right hk]) E2 E1 with h | h
      · exact no2 (hF _ _ _ _ _ _ hx' hx' _ _ _ (ty_mate K hx hx' h M2) (self M2) s hs' ho w' (by rw [ite_eq_left rfl]; unfold Suc; rwa [ite_eq_right hk]))
      · exact no1 (hF _ _ _ _ _ _ hx' hx' _ _ _ (ty_mate K hx hx' h M1) (self M1) s hs' ho w (by rw [ite_eq_right (by simp)]; unfold Suc; rwa [ite_eq_right hk]))

/-- **At almost every stable sample no two ends follow each other but in the forced pairs.** -/
theorem rare_ae (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) : P1801.AtStable Rare := by
  intro Ω _ p hp hm
  filter_upwards [P1801.nice_ae hT hF hp hm, P1801.plain_ae hT hF Ω p hp hm] with ω a1 a2
  filter_upwards [a1, a2] with m b1 b2 c hc hn hs
  obtain ⟨G, hN⟩ := b1 c hc
  obtain ⟨-, -, hO⟩ := b2 c hc hn hs
  have hC := P1883.cover_of hn
  have hK := P1932.keep_of hn hs hO hC
  have Z : Site p ω m c := ⟨G, hc, hN, hn, hs, hO, hC, hK, P1933.joint_of hn hs hO hK⟩
  exact rare_ev P1936.Gap5_of P1937.Gap6_of P1938.Gap7_of P1939.Gap8_of Z (P1935.Gap4_of Ω p ω m c Z)

/-- **`Forced` for every normal code.** -/
theorem forced_all (hn : P1629.Normal c) (hs : Steady c) (hO : ∀ x P m, c.Realized x P m → OnceAll c x P m) : Forced c :=
  P1934.forced_of hn hs hO (P1883.cover_of hn) (P1932.keep_of hn hs hO (P1883.cover_of hn))

end CriticalFK.P2070
