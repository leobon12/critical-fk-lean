import CriticalFK.P1987Main
import CriticalFK.P1891
import CriticalFK.P1892

/-! P2090 (the marks can be put), first part: numbers. Sums of outer numbers and of durations of two sequences of keys with the same typical limit; the window
lemma: if both places converge, in the unit of their axes, to one number which is no end of the window, then the second one is inside of the window when the first is. -/
noncomputable section
open Set Filter Topology
open scoped Classical BigOperators
namespace CriticalFK.P2090
open I01 P1402 P1893 P1987
open P1751 (requests)
open P1752 (outerOf durOf sweepSet oS dS)

variable {c : FiniteChartCode} {s : ChartScales}

/-- **The window lemma.** -/
theorem win {A B L L' : ℕ → ℝ} {σ lo hi : ℝ} (hA : Tendsto (fun i => A i / L i) atTop (𝓝 σ)) (hB : Tendsto (fun i => B i / L' i) atTop (𝓝 σ))
    (hL : Tendsto L atTop atTop) (hL' : Tendsto L' atTop atTop) (hB0 : ∀ i, 0 ≤ B i) (h1 : σ ≠ lo ∨ lo = 0) (h2 : σ ≠ hi) :
    ∀ᶠ i in atTop, ∀ t, lo < t → t < hi → A i ≤ L i * t → L i * t < A i + 1 → lo < (B i + 1/2) / L' i ∧ (B i + 1/2) / L' i < hi := by
  have a1 : Tendsto (fun i => (A i + 1) / L i) atTop (𝓝 σ) := by
    have := hA.add (tendsto_const_nhds (x := (1:ℝ)).div_atTop hL)
    simpa only [add_div, add_zero] using this
  have b1 : Tendsto (fun i => (B i + 1/2) / L' i) atTop (𝓝 σ) := by
    have := hB.add (tendsto_const_nhds (x := (1/2:ℝ)).div_atTop hL')
    simpa only [add_div _ _ (L' _), add_zero] using this
  have low : ∀ᶠ i in atTop, ∀ t, lo < t → L i * t < A i + 1 → lo < (B i + 1/2) / L' i := by
    rcases h1 with h1 | rfl
    · rcases lt_or_gt_of_ne h1 with h | h
      · filter_upwards [a1.eventually_lt_const h, hL.eventually_gt_atTop 0] with i h3 h4 t h5 h6
        have : t < (A i + 1) / L i := (lt_div_iff₀ h4).2 (by linarith)
        linarith
      · filter_upwards [b1.eventually_const_lt h] with i h3 t _ _ using h3
    · filter_upwards [hL'.eventually_gt_atTop 0] with i h3 t _ _
      have := hB0 i
      positivity
  have high : ∀ᶠ i in atTop, ∀ t, t < hi → A i ≤ L i * t → (B i + 1/2) / L' i < hi := by
    rcases lt_or_gt_of_ne h2 with h | h
    · filter_upwards [b1.eventually_lt_const h] with i h3 t _ _ using h3
    · filter_upwards [hA.eventually_const_lt h, hL.eventually_gt_atTop 0] with i h3 h4 t h5 h6
      have : A i / L i ≤ t := (div_le_iff₀ h4).2 (by linarith)
      linarith
  filter_upwards [low, high] with i h3 h4 t t1 t2 t3 t4 using ⟨h3 t t1 t4, h4 t t2 t3⟩

/-! ## Outer numbers -/

/-- A set of slices. -/
def Slices (c : FiniteChartCode) (S : Finset ℕ) : Prop := ∀ j ∈ S, ∃ b, (requests c)[j]? = some b ∧ b.isChunk = true

theorem chunk_lt {j : ℕ} {b : MosaicRequest} (h : (requests c)[j]? = some b) (hb : b.isChunk = true) : chunkRank (requests c) j < c.key.schema.chunks :=
  (List.getElem?_eq_some_iff.mp (P865.filter_get MosaicRequest.isChunk _ h hb)).1

theorem outer_first {j : ℕ} {b : MosaicRequest} (h : (requests c)[j]? = some b) (hb : b.isChunk = true) :
    S12.CoordinateKey.outer (chunkRank (requests c) j) ∈ c.key.schema.first :=
  List.mem_append_left _ (List.mem_filter.2 ⟨P532.outer_mem (requests c) ⟨_, chunk_lt h hb⟩, rfl⟩)

theorem outer_scale (hn : c.key.schema.first.Nodup) {P : ℝ} (hP : 0 < P) (k : RawChartKey c) {j : ℕ} {b : MosaicRequest} (h : (requests c)[j]? = some b)
    (hb : b.isChunk = true) : (outerOf c k j : ℝ) / P = max (oS c (keyScales c P k) j) 0 := by
  have hi := List.idxOf_lt_length_iff.2 (outer_first h hb)
  have h1 : firstValue c k.2.2.1 (.outer (chunkRank (requests c) j)) = k.2.2.1 ⟨_, hi⟩ := by
    have := P1302.firstValue_at hn k.2.2.1 ⟨_, hi⟩
    rwa [show c.key.schema.first[(⟨_, hi⟩ : Fin c.firsts)] = .outer (chunkRank (requests c) j) from List.getElem_idxOf hi] at this
  have h2 : oS c (keyScales c P k) j = (k.2.2.1 ⟨_, hi⟩ : ℝ) / P := by
    have hi' : c.key.schema.first.idxOf (.outer (chunkRank (P1752.reqs c) j)) < c.firsts := hi
    simp only [oS, keyScales, dite_eq_left hi']
  have h3 : outerOf c k j = (k.2.2.1 ⟨_, hi⟩).toNat := congrArg Int.toNat h1
  have h4 : ((k.2.2.1 ⟨_, hi⟩).toNat : ℝ) = max (k.2.2.1 ⟨_, hi⟩ : ℝ) 0 := by
    have : (((k.2.2.1 ⟨_, hi⟩).toNat : ℤ) : ℝ) = ((max (k.2.2.1 ⟨_, hi⟩) 0 : ℤ) : ℝ) := by rw [Int.toNat_eq_max]
    push_cast at this
    exact this
  rw [h2, h3, h4, ← max_div_div_right hP.le, zero_div]

/-- No integer relation between the outer numbers of slices. -/
theorem outer_free (hs : Generic c s) {S : Finset ℕ} (hS : Slices c S) (a : ℕ → ℤ) {j₀ : ℕ} (h0 : j₀ ∈ S) (ha : a j₀ ≠ 0) :
    ∑ j ∈ S, (a j : ℝ) * oS c s j ≠ 0 := by
  have hmem : ∀ j ∈ S, S12.CoordinateKey.outer (chunkRank (requests c) j) ∈ c.key.schema.first := fun j hj => by
    obtain ⟨b, h1, h2⟩ := hS j hj; exact outer_first h1 h2
  let w : Fin c.firsts → ℤ := fun k => ∑ j ∈ S, if P1891.place c j = k.1 then a j else 0
  have hw : w ⟨P1891.place c j₀, List.idxOf_lt_length_iff.2 (hmem j₀ h0)⟩ = a j₀ := by
    refine (Finset.sum_eq_single j₀ (fun j hj hne => ite_eq_right fun e => hne ?_) (fun h => absurd h0 h)).trans (ite_eq_left rfl)
    have h1 := (List.idxOf_inj (hmem j hj)).1 e
    obtain ⟨b, hb, hb'⟩ := hS j hj
    obtain ⟨b₀, hb₀, hb₀'⟩ := hS j₀ h0
    exact P1891.rank_inj hb hb' hb₀ hb₀' (by simpa using h1)
  have h1 := hs.sizes w 0 (.inl fun h => ha (by rw [← hw, h]; rfl)) 0
  have h2 : ∑ k, (w k : ℝ) * s.1 k = ∑ j ∈ S, (a j : ℝ) * oS c s j := by
    simp only [w, Int.cast_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.sum_eq_single (⟨P1891.place c j, List.idxOf_lt_length_iff.2 (hmem j hj)⟩ : Fin c.firsts) (fun i _ hi => ?_) (by simp)]
    · rw [ite_eq_left rfl]; rfl
    · rw [ite_eq_right fun e => hi (Fin.ext e.symm)]; simp
  simpa [h2] using h1

theorem outer_tends (hn : c.key.schema.first.Nodup) {Q : ℕ → ℝ} {K : ℕ → RawChartKey c} (hQ : ∀ i, 1 < Q i)
    (hK : Tendsto (fun i => keyScales c (Q i) (K i)) atTop (𝓝 s)) {j : ℕ} {b : MosaicRequest} (h : (requests c)[j]? = some b) (hb : b.isChunk = true) :
    Tendsto (fun i => (outerOf c (K i) j : ℝ) / Q i) atTop (𝓝 (max (oS c s j) 0)) := by
  have h1 : Continuous fun s' => max (oS c s' j) 0 := (P1752.oS_continuous j).max continuous_const
  refine ((h1.tendsto s).comp hK).congr fun i => ?_
  exact (outer_scale hn (by linarith [hQ i]) (K i) h hb).symm

theorem outers_tends (hn : c.key.schema.first.Nodup) {Q : ℕ → ℝ} {K : ℕ → RawChartKey c} (hQ : ∀ i, 1 < Q i)
    (hK : Tendsto (fun i => keyScales c (Q i) (K i)) atTop (𝓝 s)) {S : Finset ℕ} (hS : Slices c S) (h0 : ∀ j ∈ S, 0 < oS c s j) :
    Tendsto (fun i => ((∑ j ∈ S, outerOf c (K i) j : ℕ) : ℝ) / Q i) atTop (𝓝 (∑ j ∈ S, oS c s j)) := by
  have : Tendsto (fun i => ∑ j ∈ S, (outerOf c (K i) j : ℝ) / Q i) atTop (𝓝 (∑ j ∈ S, oS c s j)) := by
    refine tendsto_finsetSum _ fun j hj => ?_
    obtain ⟨b, h1, h2⟩ := hS j hj
    simpa only [max_eq_left (h0 j hj).le] using outer_tends hn hQ hK h1 h2
  refine this.congr fun i => ?_
  push_cast
  rw [Finset.sum_div]

/-- **A cut of a ring stays inside of its window.** K and K' are keys, J the slices before the cut of a ring S. -/
theorem ring_win (hs : Generic c s) (hn : c.key.schema.first.Nodup) {Q Q' : ℕ → ℝ} {K K' : ℕ → RawChartKey c} (hQ : ∀ i, 1 < Q i) (hQ' : ∀ i, 1 < Q' i)
    (tQ : Tendsto Q atTop atTop) (tQ' : Tendsto Q' atTop atTop) (hK : Tendsto (fun i => keyScales c (Q i) (K i)) atTop (𝓝 s))
    (hK' : Tendsto (fun i => keyScales c (Q' i) (K' i)) atTop (𝓝 s)) {S J : Finset ℕ} (hS : Slices c S) (h0 : ∀ j ∈ S, 0 < oS c s j)
    (hJ : J ⊆ S) (hne : J ≠ S) (lo hi : ℚ) (h1 : 0 ≤ (lo:ℝ)) (h2 : lo < hi) :
    ∀ᶠ i in atTop, ∀ t : ℝ, (lo:ℝ) < t → t < hi → ((∑ j ∈ J, outerOf c (K i) j : ℕ) : ℝ) ≤ ((∑ j ∈ S, outerOf c (K i) j : ℕ) : ℝ) * t →
      ((∑ j ∈ S, outerOf c (K i) j : ℕ) : ℝ) * t < ((∑ j ∈ J, outerOf c (K i) j : ℕ) : ℝ) + 1 →
      (lo:ℝ) < (((∑ j ∈ J, outerOf c (K' i) j : ℕ) : ℝ) + 1/2) / ((∑ j ∈ S, outerOf c (K' i) j : ℕ) : ℝ) ∧
        (((∑ j ∈ J, outerOf c (K' i) j : ℕ) : ℝ) + 1/2) / ((∑ j ∈ S, outerOf c (K' i) j : ℕ) : ℝ) < hi := by
  obtain ⟨j₁, h3, h4⟩ := Finset.exists_of_ssubset (hJ.ssubset_of_ne hne)
  have hJS : Slices c J := fun j hj => hS j (hJ hj)
  have pS : 0 < ∑ j ∈ S, oS c s j := Finset.sum_pos h0 ⟨j₁, h3⟩
  have quot : ∀ {Q : ℕ → ℝ} {K : ℕ → RawChartKey c}, (∀ i, 1 < Q i) → Tendsto Q atTop atTop → Tendsto (fun i => keyScales c (Q i) (K i)) atTop (𝓝 s) →
      Tendsto (fun i => ((∑ j ∈ J, outerOf c (K i) j : ℕ) : ℝ) / ((∑ j ∈ S, outerOf c (K i) j : ℕ) : ℝ)) atTop (𝓝 ((∑ j ∈ J, oS c s j) / ∑ j ∈ S, oS c s j)) ∧
        Tendsto (fun i => ((∑ j ∈ S, outerOf c (K i) j : ℕ) : ℝ)) atTop atTop := by
    intro Q K hQ tQ hK
    have a1 := outers_tends hn hQ hK hS h0
    have a2 := outers_tends hn hQ hK hJS fun j hj => h0 j (hJ hj)
    refine ⟨(a2.div a1 pS.ne').congr fun i => div_div_div_cancel_right₀ (by linarith [hQ i]) _ _, ?_⟩
    exact (a1.pos_mul_atTop pS tQ).congr fun i => div_mul_cancel₀ _ (by linarith [hQ i])
  -- the limit is no rational number but perhaps 0
  have key : ∀ q : ℚ, (J.Nonempty ∨ q ≠ 0) → (∑ j ∈ J, oS c s j) / ∑ j ∈ S, oS c s j ≠ q := by
    intro q hq he
    rw [div_eq_iff pS.ne'] at he
    have hq' : (q:ℝ) = q.num / q.den := by exact_mod_cast (Rat.num_div_den q).symm
    have hd : (q.den:ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    have e1 : ∑ j ∈ S, (((if j ∈ J then (q.den:ℤ) else 0) - q.num : ℤ) : ℝ) * oS c s j = 0 := by
      have : ∀ j, (((if j ∈ J then (q.den:ℤ) else 0) - q.num : ℤ) : ℝ) * oS c s j = (if j ∈ J then (q.den:ℝ) * oS c s j else 0) - q.num * oS c s j :=
        fun j => by split_ifs <;> push_cast <;> ring
      simp only [this]
      rw [Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.inter_eq_right.2 hJ, ← Finset.mul_sum, ← Finset.mul_sum, he, hq']
      field_simp
      ring
    by_cases hq0 : q = 0
    · obtain ⟨j, hj⟩ := hq.resolve_right (not_not.2 hq0)
      exact outer_free hs hS _ (hJ hj) (by simp [hj, hq0]) e1
    · exact outer_free hs hS _ h3 (by simpa [h4] using hq0) e1
  have b1 := quot hQ tQ hK
  have b2 := quot hQ' tQ' hK'
  have hi0 : hi ≠ 0 := fun h => by
    rw [h] at h2
    have : (lo:ℝ) < 0 := by exact_mod_cast h2
    linarith
  refine win b1.1 b2.1 b1.2 b2.2 (fun i => Nat.cast_nonneg _) ?_ (key hi (.inr hi0))
  by_cases h : lo = 0
  · right; exact_mod_cast h
  · exact .inl (key lo (.inr h))

/-! ## Durations -/

theorem dur_tends {Q : ℕ → ℝ} {K : ℕ → RawChartKey c} (hK : Tendsto (fun i => keyScales c (Q i) (K i)) atTop (𝓝 s)) {j : ℕ} (hj : j ∈ sweepSet c) :
    Tendsto (fun i => (durOf c (K i) j : ℝ) / F05.peelingTime (Q i)) atTop (𝓝 (dS c s j)) :=
  (((P1752.dS_continuous j).tendsto s).comp hK).congr fun _ => P1752.dS_key hj

theorem dur_free (hs : Generic c s) {S : Finset ℕ} (hS : S ⊆ sweepSet c) (hne : S.Nonempty) (q : ℚ) : ∑ j ∈ S, dS c s j ≠ q := by
  obtain ⟨j₀, h0⟩ := hne
  let e : Fin c.key.schema.sweeps → ℤ := fun k => ∑ j ∈ S, if sweepRank (requests c) j = k.1 then 1 else 0
  have he : e ⟨_, P1892.rank_lt' c (hS h0)⟩ = 1 := by
    refine (Finset.sum_eq_single j₀ (fun j hj hne => ite_eq_right ?_) (fun h => absurd h0 h)).trans (ite_eq_left rfl)
    exact P1892.rank_ne c (hS hj) (hS h0) hne
  have h1 := hs.times e (fun h => by rw [h] at he; exact zero_ne_one he) q
  have h2 : ∑ k, (e k : ℝ) * s.2.1 k = ∑ j ∈ S, dS c s j := by
    simp only [e, Int.cast_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.sum_eq_single (⟨_, P1892.rank_lt' c (hS hj)⟩ : Fin c.key.schema.sweeps) (fun i _ hi => ?_) (by simp)]
    · rw [ite_eq_left rfl]; simp; rfl
    · rw [ite_eq_right fun e => hi (Fin.ext e.symm)]; simp
  rwa [h2] at h1

theorem dur_pos (hs : Generic c s) {j : ℕ} (hj : j ∈ sweepSet c) : 0 < dS c s j := hs.long _ (P1892.rank_lt' c hj)

/-- **A cut of a clock stays inside of its window.** J are the sweeps before the cut, g the number of the jumps before it. -/
theorem clock_win (hs : Generic c s) {Q Q' : ℕ → ℝ} {K K' : ℕ → RawChartKey c} (tQ : Tendsto Q atTop atTop) (tQ' : Tendsto Q' atTop atTop)
    (hK : Tendsto (fun i => keyScales c (Q i) (K i)) atTop (𝓝 s)) (hK' : Tendsto (fun i => keyScales c (Q' i) (K' i)) atTop (𝓝 s))
    {J : Finset ℕ} (hJ : J ⊆ sweepSet c) (g : ℕ) (lo hi : ℚ) (h1 : 0 ≤ (lo:ℝ)) (h2 : lo < hi) :
    ∀ᶠ i in atTop, ∀ t : ℝ, (lo:ℝ) < t → t < hi → ((∑ j ∈ J, durOf c (K i) j + g : ℕ) : ℝ) ≤ F05.peelingTime (Q i) * t →
      F05.peelingTime (Q i) * t < ((∑ j ∈ J, durOf c (K i) j + g : ℕ) : ℝ) + 1 →
      (lo:ℝ) < (((∑ j ∈ J, durOf c (K' i) j + g : ℕ) : ℝ) + 1/2) / F05.peelingTime (Q' i) ∧
        (((∑ j ∈ J, durOf c (K' i) j + g : ℕ) : ℝ) + 1/2) / F05.peelingTime (Q' i) < hi := by
  have quot : ∀ {Q : ℕ → ℝ} {K : ℕ → RawChartKey c}, Tendsto Q atTop atTop → Tendsto (fun i => keyScales c (Q i) (K i)) atTop (𝓝 s) →
      Tendsto (fun i => ((∑ j ∈ J, durOf c (K i) j + g : ℕ) : ℝ) / F05.peelingTime (Q i)) atTop (𝓝 (∑ j ∈ J, dS c s j)) := by
    intro Q K tQ hK
    have a1 := (tendsto_finsetSum J fun j hj => dur_tends hK (hJ hj)).add
      (tendsto_const_nhds (x := (g:ℝ)).div_atTop (P33.tendsto_peelingTime.comp tQ))
    rw [add_zero] at a1
    refine a1.congr fun i => ?_
    push_cast
    rw [add_div, Finset.sum_div]
    rfl
  have hi0 : (0:ℝ) < hi := h1.trans_lt (by exact_mod_cast h2)
  refine win (quot tQ hK) (quot tQ' hK') (P33.tendsto_peelingTime.comp tQ) (P33.tendsto_peelingTime.comp tQ') (fun i => Nat.cast_nonneg _) ?_ ?_
  · rcases J.eq_empty_or_nonempty with rfl | h
    · by_cases h : (lo:ℝ) = 0
      · exact .inr h
      · exact .inl (by simpa using Ne.symm h)
    · exact .inl (dur_free hs hJ h lo)
  · rcases J.eq_empty_or_nonempty with rfl | h
    · simpa using hi0.ne
    · exact dur_free hs hJ h hi

end CriticalFK.P2090
