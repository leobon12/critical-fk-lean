import CriticalFK.P2017Cells
import CriticalFK.P1988
import CriticalFK.P1989
import CriticalFK.P1925Plan

/-! P2017. `RoughNear` from two statements about sequences of charts of one kind: rough places are combinations (`RoughHit`), and a loose caller has
many slots (`Room`). -/
noncomputable section
open Set Filter Topology
open scoped Classical NNReal BigOperators
namespace CriticalFK.P2017
open I01 P1402 P1923 P1893 P1957 P1986
open P1302 (callers readsTarget)
open P1751 (requests)
open P1925 (Good NearAt OneKind RoughNear Rough May)

/-- Infinitely often w is the value of one combination. -/
def Hit (c : FiniteChartCode) (Q : ℕ → ℝ) (M : ℕ → MosaicMarks) (X : ℕ → PalmSample) (w : ℕ → ℕ) : Prop :=
  ∃ (A : Set ℕ) (v : Ix c → ℤ) (q : ℤ), ∃ᶠ j in atTop, (w j : ℤ) = ∑ i, v i * RR c Q M X A i j + q

/-- Rough places of a rim are combinations. -/
def RoughHit : Prop := ∀ {c : FiniteChartCode} {Q M X s}, Run c Q M X s → ∀ b ∈ callers c, poolBirth (X 0) b = b → ∀ w : ℕ → ℕ,
  (∀ j, w j < P1751.rimLen (X j) b) → (∀ j, Rough c (Q j) (M j) (X j) b (w j)) → Hit c Q M X w

/-- A loose caller has many slots to choose from. -/
def Room : Prop := ∀ {c : FiniteChartCode} {Q M X s}, Run c Q M X s → ∀ a, Loose c (X 0) a →
  ∃ η > 0, ∀ᶠ j in atTop, η * Q j ≤ ({v | May (X j) (poolBirth (X j) a) a v}.ncard : ℝ)

theorem birth_rim {c : FiniteChartCode} {P : ℝ} {m x b} (h : Draft c P m x) (hb : b ∈ callers c) (hf : poolBirth x b = b) :
    (P1751.rimLen x b : ℤ) = P965.rimLen x b := by
  obtain ⟨d, hd⟩ := P1981.caller h hb
  have h1 := (P1921.fresh_iff (st' h) hb hd).2 hf
  obtain ⟨c', k1, k2⟩ := P1988.whole_code h
  rw [← P1988.callers_congr k1] at hb
  obtain ⟨-, E, u, g2, -⟩ := P1598.birth_data k2.1 hb hd
  rw [hf] at g2
  simp only [P1751.rimLen, P965.rimLen, g2, Option.map_some, Option.getD_some, freshCaller, List.length_rotate]

theorem rank_ex {α : Type} (f : α → Bool) : ∀ (l : List α) (n : ℕ), n < (l.filter f).length → ∃ i r, l[i]? = some r ∧ f r = true ∧ ((l.take i).filter f).length = n
  | [], n, h => by simp at h
  | a :: l, n, h => by
    by_cases ha : f a = true
    · rcases n with - | n
      · exact ⟨0, a, by simp, ha, by simp⟩
      · obtain ⟨i, r, h1, h2, h3⟩ := rank_ex f l n (by simpa [ha] using h)
        exact ⟨i + 1, r, by simpa using h1, h2, by simp [ha, h3]⟩
    · obtain ⟨i, r, h1, h2, h3⟩ := rank_ex f l n (by simpa [ha] using h)
      exact ⟨i + 1, r, by simpa using h1, h2, by simp [ha, h3]⟩

variable {c : FiniteChartCode} {bound : ℕ} {P : ℕ → ℝ} {ok : ℕ → RawChartKey c → Prop} {σ : List (List F14.Side)} {s : ChartScales}

/-- The end of a sweep is a first coordinate. -/
theorem word_end (i : Fin c.key.schema.sweeps) (a : Fin 2) : ∃ q : Fin c.firsts, ∀ {P : ℝ} {m x}, Draft c P m x →
    pz (keyWord c (keyOf c P m x) i) a (keyWord c (keyOf c P m x) i).length = (chartCoordinates c.key x P m).Y q := by
  obtain ⟨k, r, h1, h2, h3⟩ := rank_ex MosaicRequest.isSweep (requests c) i i.2
  have h3 : sweepRank (requests c) k = i := h3
  obtain ⟨n, t, u, rfl⟩ : ∃ n t u, r = .sweep n t u := by cases r <;> simp [MosaicRequest.isSweep] at h2; exact ⟨_, _, _, rfl⟩
  obtain ⟨τ, rfl⟩ : ∃ τ, ix τ = a := by
    fin_cases a
    · exact ⟨.left, by simp [ix]⟩
    · exact ⟨.right, by simp [ix]⟩
  have hK : (if τ = .left then S12.CoordinateKey.sweepLeft (sweepRank (requests c) k) else .sweepRight (sweepRank (requests c) k)) ∈ c.key.schema.first :=
    P881.key_mem h1 (by cases τ <;> simp [requestCoordinates]) (by cases τ <;> simp)
  obtain ⟨q, hq⟩ := P1960.keyForm_one hK
  refine ⟨q, fun {P m x} h => ?_⟩
  obtain ⟨g1, g2⟩ := sweep_lengths h h1
  have g3 := (move_lt h (Move.sweep h1)).1
  rw [← h3, g1]
  have g4 := g2 _ le_rfl τ
  rw [show stp c P m x n t + (stp c P m x n u - stp c P m x n t) = stp c P m x n u by omega] at g4
  have e1 : ∀ l, (P965.sideLen x n l τ : ℤ) = (((mosaicState x n l).map fun z => z.frame.lengths).getD (⟨0, 0⟩ : S08.SideLengths)).get τ := fun l => by
    unfold P965.sideLen
    cases mosaicState x n l <;> cases τ <;> rfl
  have e2 : mosaicFirstValue x P c.key.requests m (if τ = .left then .sweepLeft (sweepRank (requests c) k) else .sweepRight (sweepRank (requests c) k)) =
      (P965.sideLen x n (stp c P m x n u) τ : ℤ) - P965.sideLen x n (stp c P m x n t) τ := by
    rw [e1, e1]
    cases τ <;> simp only [reduceCtorEq, ite_true, ite_false, mosaicFirstValue, P865.sweep_value h1 rfl] <;> rfl
  have e3 : ∀ K : S12.CoordinateKey, (∀ b n, K ≠ .freshMark b n) → c.key.schema.first[q] = K →
      (chartCoordinates c.key x P m).Y q = mosaicFirstValue x P c.key.requests m K := by
    intro K hK h
    subst h
    simp only [chartCoordinates]
  rw [e3 _ (by cases τ <;> simp) hq, e2]; linarith

/-- **Near a typical scale with charts no sweep has its least value at its end only.** -/
theorem calm_near (h1 : ∀ j, 1 < P j) (hs : Generic c s) [(L c bound P ok σ s).NeBot] : ∀ᶠ s' in 𝓝 s, AllCalm c s' := by
  refine eventually_all.2 fun i => eventually_all.2 fun a => ?_
  have hl := fun t ht => (hs.leaps i i.2 a t).1 ht
  refine calm_open (hs.long i i.2) hl ?_
  obtain ⟨z, hz⟩ := exists_seq_tendsto (L c bound P ok σ s)
  have hsc := (L_scl (c := c) (bound := bound) (P := P) (ok := ok) (σ := σ) (s := s)).comp hz
  obtain ⟨q, hq⟩ := word_end i a
  have he := end_tendsto (((cont_path i).tendsto s).comp hsc) (((cont_time i).tendsto s).comp hsc) (hs.long i i.2) a hl
  have hf := ((cont_first q).tendsto s).comp hsc
  have key : s.2.2 i (Real.toNNReal (s.2.1 i)) a = s.1 q := by
    refine tendsto_nhds_unique (he.congr' ?_) hf
    filter_upwards [hz.eventually L_adm] with j hj
    have hp : 1 < P (z j).1 := h1 _
    have hp0 : 0 < P (z j).1 := by linarith
    have hT := P163.clock_pos hp
    have hm := P163.clockMesh_pos hp
    have hmT : (P163.clockMesh (P (z j).1) : ℝ) = 1 / F05.peelingTime (P (z j).1) := Real.coe_toNNReal _ (by positivity)
    simp only [Function.comp_apply, scl, key, keyScales, i.2, q.2, ite_true, dite_true]
    set w := keyWord c (keyOf c (P (z j).1) (z j).2.1 (z j).2.2) i with hw
    have e : Real.toNNReal ((w.length : ℝ) / F05.peelingTime (P (z j).1)) / P163.clockMesh (P (z j).1) = (w.length : ℝ≥0) := by
      rw [div_eq_iff hm.ne']
      refine NNReal.eq ?_
      rw [Real.coe_toNNReal _ (by positivity)]
      push_cast
      rw [hmT]; ring
    rw [word_apply hp, e, Nat.floor_natCast, part_eq, hw, hq hj.1.draft]; rfl
  rw [key]
  refine lt_of_le_of_ne ?_ fun h => ?_
  · rw [← key]
    exact csInf_le (path_bdd _ _ _) ⟨_, by change ((Real.toNNReal (s.2.1 i) : ℝ≥0) : ℝ) ≤ _; rw [Real.coe_toNNReal _ (hs.long i i.2).le], rfl⟩
  · have e1 : form c (Pi.single (.inr (i, a)) 1) s = runMin s i a := by
      unfold form
      rw [Finset.sum_eq_single (.inr (i, a) : Ix c)]
      · simp [lims]
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · simp
    have e2 : form c (Pi.single (.inl q) 1) s = s.1 q := by
      unfold form
      rw [Finset.sum_eq_single (.inl q : Ix c)]
      · simp [lims]
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · simp
    have := congrFun (form_inj hs (e1.trans (h.trans e2.symm))) (.inl q)
    simp at this

/-- Sequences of good charts of one kind are runs. -/
theorem run_of (hc : c.Separable) (h1 : ∀ j, 1 < P j) (hP : Tendsto P atTop atTop) (hs : Generic c s) {z : ℕ → Pt}
    (hz : Tendsto z atTop (L c bound P ok σ s)) (ha : ∀ n, Adm c bound P ok σ (z n))
    (hk : ∀ i j, SameKind c (P (z i).1) (z i).2.1 (z i).2.2 (P (z j).1) (z j).2.1 (z j).2.2) :
    Run c (fun n => P (z n).1) (fun n => (z n).2.1) (fun n => (z n).2.2) s :=
  ⟨hc, hP.comp (L_fst.comp hz), fun _ => h1 _, fun n => (ha n).1.draft, hk, fun n => (ha n).2.1.2, hs, L_scl.comp hz⟩

/-- **The gap from the two statements about sequences.** -/
theorem gap_of (hR : RoughHit) (hM : Room) : CriticalFK.P1925.Gap4 := by
  intro hK c hc bound P h1 hP
  obtain ⟨ok, hok, hK⟩ := hK c hc bound P h1 hP
  refine ⟨ok, hok, fun s hs σ => ?_⟩
  suffices h : ∃ (V : Set ChartScales) (n : S12.Address → ℕ) (e : S12.Address → ℕ → ChartScales → ℝ) (η : ℝ), IsOpen V ∧ s ∈ V ∧ 0 < η ∧
      (∀ b i, ContinuousOn (e b i) V) ∧ (∀ b, 0 < n b ∧ ∀ s' ∈ V, e b 0 s' = 0 ∧ ∀ i < n b, e b i s' < e b (i + 1) s') ∧
      ∀ s' ∈ V, ∀ δ > 0, ∀ᶠ z in L c bound P ok σ s', Fine c P n e η s' δ z by
    obtain ⟨V, n, e, η, h2, h3, h4, h5, h6, h7⟩ := h
    exact ⟨V, n, e, η, h2, h3, h4, h5, h6, fun s' hs' δ hδ => near_of (h7 s' hs' δ hδ)⟩
  rcases (L c bound P ok σ s).eq_or_neBot with hbot | hne
  · obtain ⟨V, h2, h3, h4⟩ := L_open (S := fun _ => False) (c := c) (bound := bound) (P := P) (ok := ok) (σ := σ) (s := s) (by rw [hbot]; exact eventually_bot)
    exact ⟨V, fun _ => 1, fun _ i _ => i, 1, h2, h3, one_pos, fun _ _ => continuousOn_const,
      fun _ => ⟨one_pos, fun _ _ => ⟨by simp, fun i _ => by push_cast; linarith⟩⟩, fun s' hs' δ _ => (h4 s' hs').mono fun _ h => h.elim⟩
  -- the charts of one kind
  obtain ⟨V, v1, v2, n₀, v3⟩ := hK s hs
  set G : Set Pt := {z | n₀ ≤ z.1 ∧ scl c P z ∈ V ∧ Adm c bound P ok σ z} with hG
  have hGL : G ∈ L c bound P ok σ s := by
    filter_upwards [L_fst.eventually_ge_atTop n₀, L_scl.eventually (v1.mem_nhds v2), L_adm] with z g1 g2 g3 using ⟨g1, g2, g3⟩
  have kin : ∀ z ∈ G, ∀ z' ∈ G, SameKind c (P z.1) z.2.1 z.2.2 (P z'.1) z'.2.1 z'.2.2 := fun z hz z' hz' =>
    v3 z.1 hz.1 z'.1 hz'.1 _ _ hz.2.2.2.1 hz.2.2.2.2 hz.2.1 hz'.2.2.2.1 hz'.2.2.2.2 hz'.2.1 σ _ _ _ _ hz.2.2.1 hz'.2.2.1
  have run : ∀ {z : ℕ → Pt}, Tendsto z atTop (L c bound P ok σ s) → (∀ n, z n ∈ G) →
      Run c (fun n => P (z n).1) (fun n => (z n).2.1) (fun n => (z n).2.2) s := fun hz hg =>
    run_of hc h1 hP hs hz (fun n => (hg n).2.2) fun i j => kin _ (hg i) _ (hg j)
  have calm := calm_near (bound := bound) (ok := ok) (σ := σ) h1 hs
  let _ := Encodable.ofCountable (Dat c)
  -- one combination for each rim
  have rim : ∀ b ∈ callers c, ∃ d : Dat c, 0 < form c d.2.1 s ∧ ∀ᶠ z in L c bound P ok σ s, poolBirth z.2.2 b = b →
      (P1751.rimLen z.2.2 b : ℤ) = val c P d z := by
    intro b hb
    have key : ∃ d : Dat c, ∀ᶠ z in L c bound P ok σ s, P965.rimLen z.2.2 b = val c P d z := by
      by_contra hn
      push Not at hn
      obtain ⟨z, h2, h3, h4⟩ := seq_ex hGL (p := fun n z => ∀ d : Dat c, Encodable.encode d = (Nat.unpair n).1 → P965.rimLen z.2.2 b ≠ val c P d z) fun n => by
        by_cases h : ∃ d : Dat c, Encodable.encode d = (Nat.unpair n).1
        · obtain ⟨d, hd⟩ := h
          exact (hn d).mono fun z hz d' hd' => by rwa [Encodable.encode_injective (hd'.trans hd.symm)]
        · exact (Eventually.of_forall fun z d hd => absurd ⟨d, hd⟩ h).frequently
      obtain ⟨v, -, q, h5⟩ := (rim_cb (E := ∅) (run h2 h3) hb).1
      obtain ⟨d, -, h6⟩ := dat_of z (ins c (P (z 0).1) (z 0).2.1 (z 0).2.2 b) v q
      obtain ⟨N, h7⟩ := eventually_atTop.1 h5
      have h8 := Nat.right_le_pair (Encodable.encode d) N
      exact h4 (Nat.pair (Encodable.encode d) N) d (by rw [Nat.unpair_pair]) ((h7 _ h8).trans (h6 _).symm)
    obtain ⟨d, hd⟩ := key
    refine ⟨d, ?_, (hd.and L_adm).mono fun z hz hf => (birth_rim hz.2.1.draft hb hf).trans hz.1⟩
    obtain ⟨z, h2, h3, -⟩ := seq_ex hGL (p := fun _ _ => True) fun _ => (Eventually.of_forall fun _ => trivial).frequently
    obtain ⟨l, g1, g2⟩ := (rim_cb (E := ∅) (run h2 h3) hb).2
    have g3 := (val_lim (bound := bound) (ok := ok) (σ := σ) hc h1 hP calm.self_of_nhds d).comp h2
    rw [tendsto_nhds_unique g3 (g2.congr' ((h2.eventually hd).mono fun n hn => by dsimp only at hn ⊢; rw [hn]; rfl))]
    exact g1
  -- finitely many combinations for the rough places
  have rough : ∀ b ∈ callers c, ∃ D : Finset (Dat c), ∀ᶠ z in L c bound P ok σ s, poolBirth z.2.2 b = b → ∀ w < P1751.rimLen z.2.2 b,
      Rough c (P z.1) z.2.1 z.2.2 b w → ∃ d ∈ D, (w : ℤ) = val c P d z := by
    intro b hb
    by_contra hn
    push Not at hn
    have fin : ∀ n, {d : Dat c | Encodable.encode d < n}.Finite := fun n => (finite_lt_nat n).preimage Encodable.encode_injective.injOn
    obtain ⟨z, h2, h3, h4⟩ := seq_ex hGL fun n => hn (fin n).toFinset
    choose h4 w h5 h6 h7 using h4
    obtain ⟨A, v, q, h8⟩ := hR (run h2 h3) b hb (h4 0) w h5 h6
    obtain ⟨d, -, h9⟩ := dat_of z A v q
    obtain ⟨n, g1, g2⟩ := (h8.and_eventually (eventually_gt_atTop (Encodable.encode d))).exists
    exact h7 n d ((fin n).mem_toFinset.2 g2) (g1.trans (h9 n).symm)
  -- room for the loose callers
  have room : ∃ η > 0, ∀ᶠ z in L c bound P ok σ s, ∀ a, Loose c z.2.2 a → η * P z.1 ≤ ({v | May z.2.2 (poolBirth z.2.2 a) a v}.ncard : ℝ) := by
    have one : ∀ a ∈ callers c, ∃ η > 0, ∀ᶠ z in L c bound P ok σ s, Loose c z.2.2 a → η * P z.1 ≤ ({v | May z.2.2 (poolBirth z.2.2 a) a v}.ncard : ℝ) := by
      intro a ha
      by_contra hn
      push Not at hn
      obtain ⟨z, h2, h3, h4⟩ := seq_ex hGL fun n => hn (1 / ((n : ℝ) + 1)) (by positivity)
      obtain ⟨η, h5, h6⟩ := hM (run h2 h3) a (h4 0).1
      obtain ⟨n, h7, h8⟩ := (h6.and (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds h5))).exists
      have hp : 0 < P (z n).1 := by linarith [h1 (z n).1]
      have h9 := (h4 n).2
      have := mul_lt_mul_of_pos_right h8 hp
      linarith
    choose! η e1 e2 using one
    obtain ⟨η', g1, g2⟩ : ∃ η' > 0, ∀ a ∈ callers c, η' ≤ η a := by
      have : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ a ∈ callers c, e ≤ η a := ev_callers fun a ha => mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (e1 a ha))
      obtain ⟨e, h2, h3⟩ := (this.and self_mem_nhdsWithin).exists
      exact ⟨e, h3, h2⟩
    refine ⟨η', g1, (ev_callers e2).mono fun z hz a hl => le_trans ?_ (hz a hl.1 hl)⟩
    exact mul_le_mul_of_nonneg_right (g2 a hl.1) (by linarith [h1 z.1])
  obtain ⟨η, hη, room⟩ := room
  exact cells_of hc h1 hP hs calm rim rough hη room

end CriticalFK.P2017
