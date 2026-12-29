import CriticalFK.P593Jump

/-! P593: `RankedJump` with a given size is a Borel condition. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ENNReal NNReal
namespace CriticalFK.P593
open P1294 (RankedJump jumpSize)

variable (w : S12.SidePath)

/-- Jumps before T which are larger than c. -/
def Big (T : ℝ≥0) (c : ℝ) : Set ℝ≥0 := {s | s < T ∧ c < jumpSize w s}

theorem Big.finite (T : ℝ≥0) {c : ℝ} (hc : 0 < c) : (Big w T c).Finite :=
  (finite_big w T hc).subset fun _ hs => ⟨hs.1.le, hs.2⟩

/-- At least m of them, by rational times. -/
def Many (T : ℝ≥0) (c : ℝ) (m : ℕ) : Prop := ∃ c' : ℚ, c < c' ∧ ∃ I : Fin m → ℚ × ℚ,
  (∀ j, 0 ≤ (I j).1 ∧ ((I j).2 : ℝ) < T) ∧ (∀ i j, i ≠ j → (I i).2 < (I j).1 ∨ (I j).2 < (I i).1) ∧ ∀ j, Leap w (I j).1 (I j).2 c'

theorem many_iff (T : ℝ≥0) {c : ℝ} (hc : 0 < c) (m : ℕ) : Many w T c m ↔ m ≤ (Big w T c).ncard := by
  constructor
  · rintro ⟨c', h0, I, h1, h2, h3⟩
    choose s s1 s2 s3 using fun j => jump_of_leap w (h1 j).1 (h3 j)
    have hi : Function.Injective s := by
      intro i j hij
      by_contra hne
      have a1 := s1 i; have a2 := s2 i; have a3 := s1 j; have a4 := s2 j
      rw [hij] at a1 a2
      rcases h2 i j hne with h | h
      · have : ((I i).2 : ℝ) < (I j).1 := by exact_mod_cast h
        linarith
      · have : ((I j).2 : ℝ) < (I i).1 := by exact_mod_cast h
        linarith
    have : (range s).ncard = m := by rw [← Set.image_univ, Set.ncard_image_of_injective _ hi, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [← this]
    refine Set.ncard_le_ncard ?_ (Big.finite w T hc)
    rintro _ ⟨j, rfl⟩
    exact ⟨NNReal.coe_lt_coe.1 ((s2 j).trans_lt (h1 j).2), h0.trans_le (s3 j)⟩
  · intro h
    have hf := Big.finite w T hc
    obtain ⟨t, ht, htm⟩ := Set.exists_subset_card_eq h
    have htf : t.Finite := hf.subset ht
    have := htf.fintype
    have hcard : Fintype.card t = m := by rw [← htm, Set.ncard_eq_toFinset_card', Set.toFinset_card]
    let e := (Fintype.equivFinOfCardEq hcard).symm
    have hs : ∀ j, (e j : ℝ≥0) < T ∧ c < jumpSize w (e j) := fun j => ht (e j).2
    have hpos : ∀ j, 0 < ((e j : ℝ≥0) : ℝ) := fun j => by
      refine NNReal.coe_pos.2 (pos_iff_ne_zero.2 fun h0 => ?_)
      have := (hs j).2
      rw [h0, size_zero] at this
      linarith
    -- a size between c and all of them, and a distance
    have hc' : ∃ c' : ℚ, c < c' ∧ ∀ j, (c' : ℝ) < jumpSize w (e j) := by
      have h1 : ∀ᶠ y : ℝ in 𝓝[>] c, ∀ j, y < jumpSize w (e j) := eventually_all.2 fun j =>
        (gt_mem_nhds (hs j).2).filter_mono nhdsWithin_le_nhds
      obtain ⟨u, hu, hu'⟩ := (mem_nhdsGT_iff_exists_Ioo_subset (a := c)).1 h1
      obtain ⟨q, q1, q2⟩ := exists_rat_btwn (show c < u from hu)
      exact ⟨q, q1, hu' ⟨q1, q2⟩⟩
    have hη : ∃ η : ℝ, 0 < η ∧ (∀ j, η < (e j : ℝ≥0)) ∧ (∀ j, ((e j : ℝ≥0) : ℝ) + η < T) ∧
        ∀ i j, i ≠ j → 2 * η < |((e i : ℝ≥0) : ℝ) - (e j : ℝ≥0)| := by
      have h0 : Tendsto (fun y : ℝ => y) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      have h1 : ∀ᶠ y : ℝ in 𝓝[>] 0, ∀ j, y < (e j : ℝ≥0) := eventually_all.2 fun j => h0.eventually (gt_mem_nhds (hpos j))
      have h2 : ∀ᶠ y : ℝ in 𝓝[>] 0, ∀ j, ((e j : ℝ≥0) : ℝ) + y < T := eventually_all.2 fun j => by
        have := (h0.const_add ((e j : ℝ≥0) : ℝ))
        exact this.eventually (gt_mem_nhds (by rw [add_zero]; exact (hs j).1))
      have h3 : ∀ᶠ y : ℝ in 𝓝[>] 0, ∀ i j, i ≠ j → 2 * y < |((e i : ℝ≥0) : ℝ) - (e j : ℝ≥0)| :=
        eventually_all.2 fun i => eventually_all.2 fun j => by
          by_cases hij : i = j
          · exact .of_forall fun _ h => absurd hij h
          · have hne : ((e i : ℝ≥0) : ℝ) ≠ (e j : ℝ≥0) := fun h => hij (e.injective (Subtype.ext (NNReal.coe_injective h)))
            have := h0.const_mul 2
            exact (this.eventually (gt_mem_nhds (by rw [mul_zero]; exact abs_pos.2 (sub_ne_zero.2 hne)))).mono fun _ h _ => h
      obtain ⟨y, ⟨a1, a2, a3⟩, a4⟩ := ((h1.and (h2.and h3)).and self_mem_nhdsWithin).exists
      exact ⟨y, a4, a1, a2, a3⟩
    obtain ⟨c', k1, k2⟩ := hc'
    obtain ⟨η, k3, k4, k5, k6⟩ := hη
    choose a a1 a2 using fun j => exists_rat_btwn (show ((e j : ℝ≥0) : ℝ) - η < (e j : ℝ≥0) by linarith)
    choose b b1 b2 using fun j => exists_rat_btwn (show ((e j : ℝ≥0) : ℝ) < (e j : ℝ≥0) + η by linarith)
    have a0 : ∀ j, 0 ≤ a j := fun j => by
      have : (0 : ℝ) < a j := by linarith [k4 j, a1 j]
      exact_mod_cast this.le
    refine ⟨c', k1, fun j => (a j, b j), fun j => ⟨a0 j, (b2 j).trans (k5 j)⟩, fun i j hij => ?_, fun j => leap_of_jump w (a0 j) (a2 j) (b1 j) (k2 j)⟩
    have := k6 i j hij
    rcases abs_cases (((e i : ℝ≥0) : ℝ) - (e j : ℝ≥0)) with ⟨h, _⟩ | ⟨h, _⟩
    · right; have : (b j : ℝ) < a i := by linarith [a1 i, b2 j]
      exact_mod_cast this
    · left; have : (b i : ℝ) < a j := by linarith [a1 j, b2 i]
      exact_mod_cast this

/-- The jump of rank k before T has size x. -/
def Kid (T : ℝ≥0) (k : ℕ) (x : ℝ) : Prop := 0 < x ∧ Many w T x k ∧ ¬ Many w T x (k+1) ∧
  ∃ c₁ : ℚ, (0 : ℝ) < c₁ ∧ (c₁ : ℝ) < x ∧ ¬ Many w T c₁ (k+2) ∧ ∀ c : ℚ, c₁ ≤ c → (c : ℝ) < x → Many w T c (k+1)

theorem ranked_iff_big {T : ℝ≥0} {k : ℕ} {s : ℝ≥0} : RankedJump w T k s ↔ s < T ∧ 0 < jumpSize w s ∧
    (Big w T (jumpSize w s)).ncard = k ∧ ∀ r < T, jumpSize w r = jumpSize w s → r = s := by
  have e : {r : ℝ≥0 | (r : ℝ≥0∞) < (T : ℝ≥0∞) ∧ jumpSize w s < jumpSize w r} = Big w T (jumpSize w s) := by
    ext r; simp [Big]
  unfold RankedJump
  rw [e]
  constructor
  · rintro ⟨-, h1, h2, -, h3, h4⟩
    exact ⟨ENNReal.coe_lt_coe.1 h1, h2, h3, fun r hr => h4 r (ENNReal.coe_lt_coe.2 hr)⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨pos_iff_ne_zero.2 fun h0 => ?_, ENNReal.coe_lt_coe.2 h1, h2, Big.finite w T h2, h3, fun r hr => h4 r (ENNReal.coe_lt_coe.1 hr)⟩
    rw [h0, size_zero] at h2; exact lt_irrefl _ h2

theorem kid_iff (T : ℝ≥0) (k : ℕ) (x : ℝ) : Kid w T k x ↔ ∃ s, RankedJump w T k s ∧ jumpSize w s = x := by
  constructor
  · rintro ⟨h0, h1, h2, c₁, c0, c1, h3, h4⟩
    rw [many_iff w T h0] at h1 h2
    rw [many_iff w T c0] at h3
    have h5 := (many_iff w T c0 _).1 (h4 c₁ le_rfl c1)
    have hsub : Big w T x ⊆ Big w T c₁ := fun r hr => ⟨hr.1, c1.trans hr.2⟩
    have hd : (Big w T c₁ \ Big w T x).ncard = 1 := by
      rw [Set.ncard_sdiff hsub (Big.finite w T h0)]; omega
    obtain ⟨s, hs⟩ := Set.ncard_eq_one.1 hd
    have hs' : s ∈ Big w T c₁ \ Big w T x := hs ▸ mem_singleton s
    have hle : jumpSize w s ≤ x := not_lt.1 fun h => hs'.2 ⟨hs'.1.1, h⟩
    have hge : x ≤ jumpSize w s := by
      by_contra hlt
      push Not at hlt
      obtain ⟨c, q1, q2⟩ := exists_rat_btwn (max_lt c1 hlt)
      have q3 : (c₁ : ℝ) < c := (le_max_left _ _).trans_lt q1
      have q4 := (many_iff w T (c0.trans q3) _).1 (h4 c (by exact_mod_cast q3.le) q2)
      have : Big w T c = Big w T c₁ := Set.eq_of_subset_of_ncard_le (fun r hr => ⟨hr.1, q3.trans hr.2⟩) (by omega) (Big.finite w T c0)
      have h6 : s ∈ Big w T c := this ▸ hs'.1
      exact absurd h6.2 (not_lt.2 ((le_max_right _ _).trans q1.le))
    have e := le_antisymm hle hge
    refine ⟨s, (ranked_iff_big w).2 ⟨hs'.1.1, by rwa [e], by rw [e]; omega, fun r hr hre => ?_⟩, e⟩
    have : r ∈ Big w T c₁ \ Big w T x := ⟨⟨hr, by rw [hre, e]; exact c1⟩, fun h => by have := h.2; rw [hre, e] at this; exact lt_irrefl _ this⟩
    rwa [hs] at this
  · rintro ⟨s, h, rfl⟩
    obtain ⟨h1, h0, h2, h3⟩ := (ranked_iff_big w).1 h
    set x := jumpSize w s
    have hf := Big.finite w T (half_pos h0)
    have hc : ∃ c₁ : ℚ, x / 2 < c₁ ∧ (c₁ : ℝ) < x ∧ ∀ r ∈ Big w T (x/2), jumpSize w r < x → jumpSize w r < c₁ := by
      have g1 : ∀ᶠ y : ℝ in 𝓝[<] x, ∀ r ∈ Big w T (x/2), jumpSize w r < x → jumpSize w r < y := by
        rw [Set.Finite.eventually_all hf]
        intro r _
        by_cases hr : jumpSize w r < x
        · exact ((lt_mem_nhds hr).filter_mono nhdsWithin_le_nhds).mono fun _ h _ => h
        · exact .of_forall fun _ h => absurd h hr
      have g2 : ∀ᶠ y : ℝ in 𝓝[<] x, x/2 < y := (lt_mem_nhds (half_lt_self h0)).filter_mono nhdsWithin_le_nhds
      obtain ⟨u, hu, hu'⟩ := (mem_nhdsLT_iff_exists_Ioo_subset (a := x)).1 (g1.and g2)
      obtain ⟨q, q1, q2⟩ := exists_rat_btwn (show u < x from hu)
      exact ⟨q, (hu' ⟨q1, q2⟩).2, q2, (hu' ⟨q1, q2⟩).1⟩
    obtain ⟨c₁, c0, c1, c2⟩ := hc
    have cp : (0 : ℝ) < c₁ := (half_pos h0).trans c0
    have hns : s ∉ Big w T x := fun h => lt_irrefl _ h.2
    have hins : (insert s (Big w T x)).ncard = k + 1 := by rw [Set.ncard_insert_of_notMem hns (Big.finite w T h0), h2]
    refine ⟨h0, (many_iff w T h0 _).2 h2.ge, fun h => ?_, c₁, cp, c1, fun h => ?_, fun c q1 q2 => ?_⟩
    · have := (many_iff w T h0 _).1 h; omega
    · have h5 := (many_iff w T cp _).1 h
      have : Big w T c₁ ⊆ insert s (Big w T x) := by
        intro r hr
        rcases lt_trichotomy (jumpSize w r) x with h | h | h
        · exact absurd (c2 r ⟨hr.1, c0.trans hr.2⟩ h) (not_lt.2 hr.2.le)
        · exact .inl (h3 r hr.1 h)
        · exact .inr ⟨hr.1, h⟩
      have := Set.ncard_le_ncard this ((Big.finite w T h0).insert s)
      omega
    · have cq : (0 : ℝ) < c := cp.trans_le (by exact_mod_cast q1)
      refine (many_iff w T cq _).2 (hins ▸ Set.ncard_le_ncard ?_ (Big.finite w T cq))
      rintro r (rfl | hr)
      · exact ⟨h1, q2⟩
      · exact ⟨hr.1, q2.trans hr.2⟩

/-- The same before a time D which may be infinite. -/
def KidUp (D : ℝ≥0∞) (k : ℕ) (x : ℝ) : Prop := ∃ T₀ : ℚ, ((Real.toNNReal T₀ : ℝ≥0) : ℝ≥0∞) < D ∧
  ∀ T : ℚ, T₀ ≤ T → ((Real.toNNReal T : ℝ≥0) : ℝ≥0∞) < D → Kid w (Real.toNNReal T) k x

theorem rat_between {a D : ℝ≥0∞} (h : a < D) : ∃ T : ℚ, a < ((Real.toNNReal T : ℝ≥0) : ℝ≥0∞) ∧ ((Real.toNNReal T : ℝ≥0) : ℝ≥0∞) < D := by
  obtain ⟨u, u1, u2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h
  obtain ⟨v, v1, v2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 u2
  obtain ⟨q, q1, q2⟩ := exists_rat_btwn (show (u : ℝ) < v by exact_mod_cast v1)
  have q0 : (0 : ℝ) ≤ q := u.2.trans q1.le
  refine ⟨q, u1.trans (ENNReal.coe_lt_coe.2 ?_), (ENNReal.coe_lt_coe.2 ?_).trans v2⟩
  · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ q0]; exact q1
  · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ q0]; exact q2

theorem kidUp_iff (D : ℝ≥0∞) (k : ℕ) (x : ℝ) : KidUp w D k x ↔ ∃ s, RankedJump w D k s ∧ jumpSize w s = x := by
  constructor
  · rintro ⟨T₀, h0, h⟩
    obtain ⟨s, hs, hx⟩ := (kid_iff w _ _ _).1 (h T₀ le_rfl h0)
    obtain ⟨a1, a2, a3, a4⟩ := (ranked_iff_big w).1 hs
    -- at later times the jump is the same and no larger one comes
    have later : ∀ r : ℝ≥0, (r : ℝ≥0∞) < D → ∃ T : ℝ≥0, r < T ∧ Real.toNNReal T₀ ≤ T ∧ Big w T x = Big w (Real.toNNReal T₀) x ∧
        ∀ r' < T, jumpSize w r' = x → r' = s := by
      intro r hr
      obtain ⟨T, t1, t2⟩ := rat_between (max_lt hr h0)
      have t3 : Real.toNNReal T₀ < Real.toNNReal T := ENNReal.coe_lt_coe.1 ((le_max_right _ _).trans_lt t1)
      have t4 : T₀ ≤ T := by
        by_contra hlt
        push Not at hlt
        exact absurd t3 (not_lt.2 (Real.toNNReal_le_toNNReal (by exact_mod_cast hlt.le)))
      obtain ⟨s', hs', hx'⟩ := (kid_iff w _ _ _).1 (h T t4 t2)
      obtain ⟨b1, b2, b3, b4⟩ := (ranked_iff_big w).1 hs'
      have hss : s = s' := b4 s (a1.trans t3) (hx.trans hx'.symm)
      refine ⟨_, ENNReal.coe_lt_coe.1 ((le_max_left _ _).trans_lt t1), t3.le, ?_, fun r' h1 h2 => (b4 r' h1 (h2.trans hx'.symm)).trans hss.symm⟩
      rw [hx] at a3 a2; rw [hx'] at b3
      have hsub : Big w (Real.toNNReal T₀) x ⊆ Big w (Real.toNNReal T) x := fun r hr => ⟨hr.1.trans t3, hr.2⟩
      exact (Set.eq_of_subset_of_ncard_le hsub (by omega) (Big.finite w _ a2)).symm
    have e : {r : ℝ≥0 | (r : ℝ≥0∞) < D ∧ jumpSize w s < jumpSize w r} = Big w (Real.toNNReal T₀) (jumpSize w s) := by
      ext r
      constructor
      · rintro ⟨r1, r2⟩
        obtain ⟨T, t1, -, t2, -⟩ := later r r1
        rw [hx] at r2 ⊢
        rw [← t2]; exact ⟨t1, r2⟩
      · exact fun hr => ⟨(ENNReal.coe_lt_coe.2 hr.1).trans h0, hr.2⟩
    refine ⟨s, ⟨hs.1, (ENNReal.coe_lt_coe.2 a1).trans h0, a2, e ▸ Big.finite w _ a2, e ▸ a3, fun r r1 r2 => ?_⟩, hx⟩
    obtain ⟨T, t1, -, -, t2⟩ := later r r1
    exact t2 r t1 (r2.trans hx)
  · rintro ⟨s, ⟨b0, b1, b2, b3, b4, b5⟩, rfl⟩
    have hm : ∃ a : ℝ≥0∞, a < D ∧ (s : ℝ≥0∞) ≤ a ∧ ∀ r ∈ {r : ℝ≥0 | (r : ℝ≥0∞) < D ∧ jumpSize w s < jumpSize w r}, (r : ℝ≥0∞) ≤ a := by
      refine ⟨(insert s b3.toFinset).sup fun r => (r : ℝ≥0∞), (Finset.sup_lt_iff (bot_le.trans_lt b1)).2 fun r hr => ?_,
        Finset.le_sup (f := fun r : ℝ≥0 => (r : ℝ≥0∞)) (Finset.mem_insert_self _ _),
        fun r hr => Finset.le_sup (f := fun r : ℝ≥0 => (r : ℝ≥0∞)) (Finset.mem_insert_of_mem (b3.mem_toFinset.2 hr))⟩
      rcases Finset.mem_insert.1 hr with rfl | hr
      · exact b1
      · exact (b3.mem_toFinset.1 hr).1
    obtain ⟨a, a1, a2, a3⟩ := hm
    obtain ⟨T₀, t1, t2⟩ := rat_between a1
    refine ⟨T₀, t2, fun T h1 h2 => (kid_iff w _ _ _).2 ⟨s, (ranked_iff_big w).2 ⟨?_, b2, ?_, fun r hr => b5 r ((ENNReal.coe_lt_coe.2 hr).trans h2)⟩, rfl⟩⟩
    all_goals have t3 : a < ((Real.toNNReal T : ℝ≥0) : ℝ≥0∞) := t1.trans_le (ENNReal.coe_le_coe.2 (Real.toNNReal_le_toNNReal (by exact_mod_cast h1)))
    · exact ENNReal.coe_lt_coe.1 (a2.trans_lt t3)
    · rw [← b4]
      congr 1; ext r
      exact ⟨fun hr => ⟨(ENNReal.coe_lt_coe.2 hr.1).trans h2, hr.2⟩, fun hr => ⟨ENNReal.coe_lt_coe.1 ((a3 r hr).trans_lt t3), hr.2⟩⟩

/-! ### Borel -/

theorem measurable_many (T : ℝ≥0) (m : ℕ) : MeasurableSet {q : S12.SidePath × ℝ | Many q.1 T q.2 m} := by
  unfold Many
  simp only [ofPred_exists]
  refine .iUnion fun c' => .inter (measurableSet_lt measurable_snd measurable_const) ?_
  change MeasurableSet {q : S12.SidePath × ℝ | ∃ I : Fin m → ℚ × ℚ, _}
  simp only [ofPred_exists]
  refine .iUnion fun I => .inter (.const _) (.inter (.const _) ?_)
  change MeasurableSet {q : S12.SidePath × ℝ | ∀ j, _}
  simp only [ofPred_forall]
  exact .iInter fun j => (measurable_leap _ _ _).preimage measurable_fst

theorem measurable_kid (T : ℝ≥0) (k : ℕ) : MeasurableSet {q : S12.SidePath × ℝ | Kid q.1 T k q.2} := by
  have hc : ∀ (c : ℚ) m, MeasurableSet {q : S12.SidePath × ℝ | Many q.1 T c m} := fun c m =>
    (measurable_many T m).preimage (measurable_fst.prodMk measurable_const)
  unfold Kid
  refine .inter (measurableSet_lt measurable_const measurable_snd) (.inter (measurable_many T k) (.inter (measurable_many T (k+1)).compl ?_))
  change MeasurableSet {q : S12.SidePath × ℝ | ∃ c₁ : ℚ, _}
  simp only [ofPred_exists]
  refine .iUnion fun c₁ => .inter (.const _) (.inter (measurableSet_lt measurable_const measurable_snd) (.inter (hc _ _).compl ?_))
  change MeasurableSet {q : S12.SidePath × ℝ | ∀ c : ℚ, _}
  simp only [ofPred_forall]
  exact .iInter fun c => .iInter fun _ => MeasurableSet.imp (measurableSet_lt measurable_const measurable_snd) (hc _ _)

/-- **Borel**: the jump of rank k before time D has size x. -/
theorem measurable_ranked (k : ℕ) :
    MeasurableSet {q : S12.SidePath × ℝ≥0∞ × ℝ | ∃ s, RankedJump q.1 q.2.1 k s ∧ jumpSize q.1 s = q.2.2} := by
  simp only [← kidUp_iff]
  unfold KidUp
  simp only [ofPred_exists]
  refine .iUnion fun T₀ => .inter (measurableSet_lt measurable_const measurable_snd.fst) ?_
  change MeasurableSet {q : S12.SidePath × ℝ≥0∞ × ℝ | ∀ T : ℚ, _}
  simp only [ofPred_forall]
  exact .iInter fun T => .iInter fun _ => MeasurableSet.imp (measurableSet_lt measurable_const measurable_snd.fst)
    ((measurable_kid _ k).preimage (measurable_fst.prodMk measurable_snd.snd))

end CriticalFK.P593
