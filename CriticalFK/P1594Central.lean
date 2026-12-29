import CriticalFK.P1594Ring

/-! P1594: tightness of the first run of the central ring and of the discrepancy of its slices. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1594
open I01 S03 S48 P659 P1596

/-- A set of run vectors which is rare for geometric runs of every length is rare for the central ring. -/
theorem runs_tail : ∃ C P₀ : ℝ, 0 < C ∧ 1 ≤ P₀ ∧ ∀ P ≥ P₀, ∀ M > 0, ∀ β ≥ 0, ∀ A : Set (List ℕ),
    (∀ k > 0, (P161.lenSum k fun r => if r ∈ A then (1 / 2 : ℝ≥0∞) ^ (k + r.sum) else 0) ≤ ENNReal.ofReal β) →
      pairLaw P {x | P1302.centralRuns x ∈ A} ≤ ENNReal.ofReal (C * (M * β + 8 / M)) := by
  obtain ⟨P₀, h1, h2⟩ := code_floor
  refine ⟨(Real.exp (-3) / 2)⁻¹ * 2, P₀, by positivity, h1, fun P hP M hM β hβ A hA => ?_⟩
  have hP1 : 1 ≤ P := h1.trans hP
  refine (set_mass (by linarith) A).trans ?_
  have h3 : ∀ k, ENNReal.ofReal (perimeterDensity P k) * (P161.lenSum k fun r => if r ∈ A then
      ((r.headD 0 : ℕ) + 1 : ℝ≥0∞) * (1 / 2) ^ (k + r.sum) else 0) ≤
      ENNReal.ofReal (perimeterDensity P k) * ENNReal.ofReal (M * β + 8 / M) := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [perimeterDensity]
    · gcongr
      refine (weighted hk hM A).trans ?_
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hM.le]
      gcongr
      exact hA k hk
  calc _ ≤ (ENNReal.ofReal (Real.exp (-3) / 2))⁻¹ * (2 * ENNReal.ofReal (M * β + 8 / M)) := by
        gcongr
        · exact h2 P hP
        · refine (ENNReal.tsum_le_tsum h3).trans ?_
          rw [ENNReal.tsum_mul_right]
          gcongr
          exact P1335.density_sum hP1
    _ = _ := by
        rw [← ENNReal.ofReal_inv_of_pos (by positivity), show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

/-- The slice of the central runs is bad. -/
def RunsBad (K X P : ℝ) (lo hi : ℕ → ℕ) : Set (List ℕ) :=
  {r | (r.length : ℝ) ≤ K * P ∧ X * Real.sqrt P < |((((r.drop (lo r.length)).take (hi r.length - lo r.length)).sum : ℕ) : ℝ) -
      ((hi r.length - lo r.length : ℕ) : ℝ)|}

theorem central_slices {K : ℝ} (hK : 1 ≤ K) {δ : ℝ} (hδ : 0 < δ) : ∃ X₀ P₀ : ℝ, 0 < X₀ ∧ 1 ≤ P₀ ∧
    ∀ P ≥ P₀, ∀ X ≥ X₀, ∀ lo hi : ℕ → ℕ, (∀ n, lo n ≤ hi n ∧ hi n ≤ n) →
      pairLaw P {x | P1302.centralRuns x ∈ RunsBad K X P lo hi} ≤ ENNReal.ofReal δ := by
  obtain ⟨C, P₀, hC, h1, h⟩ := runs_tail
  set M := 16 * C / δ with hM
  have hM0 : 0 < M := by positivity
  have hs : 0 < Real.sqrt (4 * C * M * K / δ) := Real.sqrt_pos.2 (by positivity)
  refine ⟨_, P₀, hs, h1, fun P hP X hX lo hi hl => ?_⟩
  have hX0 : 0 < X := hs.trans_le hX
  have hP0 : 0 < P := by linarith [h1.trans hP]
  have hX2 : 4 * C * M * K / δ ≤ X ^ 2 := by
    calc _ = Real.sqrt (4 * C * M * K / δ) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ _ := by gcongr
  refine (h P hP M hM0 (2 * K / X ^ 2) (by positivity) _ fun k _ => ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · by_cases hk : (k : ℝ) ≤ K * P
    · have hq : 0 < X * Real.sqrt P := mul_pos hX0 (Real.sqrt_pos.2 hP0)
      refine le_trans (P161.lenSum_mono fun r hr => ?_) ((slice_tail (hl k).1 (hl k).2 hq).trans
        (ENNReal.ofReal_le_ofReal ?_))
      · by_cases hb : r ∈ RunsBad K X P lo hi
        · have h3 := hb.2
          rw [hr] at h3
          rw [ite_eq_left hb, ite_eq_left h3]
        · rw [ite_eq_right hb]; exact zero_le
      · rw [mul_pow, Real.sq_sqrt hP0.le, div_le_div_iff₀ (by positivity) (by positivity)]
        calc 2 * (k : ℝ) * X ^ 2 ≤ 2 * (K * P) * X ^ 2 := by gcongr
          _ = _ := by ring
    · refine le_trans (P161.lenSum_mono (G := fun _ => 0) fun r hr => ?_) (by simp [P161.lenSum])
      rw [ite_eq_right fun hb : r ∈ RunsBad K X P lo hi => hk (hr ▸ hb.1)]
  · have h4 : C * (M * (2 * K / X ^ 2)) ≤ δ / 2 := by
      rw [show C * (M * (2 * K / X ^ 2)) = 2 * C * M * K / X ^ 2 by ring, div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hδ] at hX2
      linarith
    have h5 : C * (8 / M) = δ / 2 := by rw [hM]; field_simp; norm_num
    rw [mul_add, h5]; linarith

theorem central_first {δ : ℝ} (hδ : 0 < δ) : ∃ X₀ P₀ : ℝ, 0 < X₀ ∧ 1 ≤ P₀ ∧ ∀ P ≥ P₀, ∀ X ≥ X₀,
    pairLaw P {x | X < (((P1302.centralRuns x).headD 0 : ℕ) : ℝ) + 1} ≤ ENNReal.ofReal δ := by
  obtain ⟨C, P₀, hC, h1, h⟩ := runs_tail
  set M := 16 * C / δ with hM
  have hM0 : 0 < M := by positivity
  have hs : 0 < Real.sqrt (16 * C * M / δ) := Real.sqrt_pos.2 (by positivity)
  refine ⟨_, P₀, hs, h1, fun P hP X hX => ?_⟩
  have hX0 : 0 < X := hs.trans_le hX
  have hX2 : 16 * C * M / δ ≤ X ^ 2 := by
    calc _ = Real.sqrt (16 * C * M / δ) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ _ := by gcongr
  refine (h P hP M hM0 (8 / X ^ 2) (by positivity) {r | X < ((r.headD 0 : ℕ) : ℝ) + 1} fun k hk => ?_).trans
    (ENNReal.ofReal_le_ofReal ?_)
  · have h2 : ENNReal.ofReal (1 / X ^ 2) * (P161.lenSum k fun r => (1 / 2 : ℝ≥0∞) ^ (k + r.sum) *
        ((r.headD 0 : ℕ) + 1 : ℝ≥0∞) ^ 2) ≤ ENNReal.ofReal (8 / X ^ 2) := by
      refine (mul_le_mul_right (head_square hk) _).trans (le_of_eq ?_)
      rw [show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by simp, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    refine le_trans ?_ h2
    rw [← P161.lenSum_mul_left]
    refine P161.lenSum_mono fun r _ => ?_
    split_ifs with hr
    · rw [mul_left_comm]
      refine le_mul_of_one_le_right' ?_
      have hr : X < ((r.headD 0 : ℕ) : ℝ) + 1 := hr
      rw [show ((r.headD 0 : ℕ) + 1 : ℝ≥0∞) = ENNReal.ofReal (((r.headD 0 : ℕ) : ℝ) + 1) by
        rw [ENNReal.ofReal_add (by positivity) (by norm_num)]; simp, ← ENNReal.ofReal_pow (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [one_div_mul_eq_div, le_div_iff₀ (by positivity), one_mul]
      gcongr
    · exact zero_le
  · have h4 : C * (M * (8 / X ^ 2)) ≤ δ / 2 := by
      rw [show C * (M * (8 / X ^ 2)) = 8 * C * M / X ^ 2 by ring, div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hδ] at hX2
      linarith
    have h5 : C * (8 / M) = δ / 2 := by rw [hM]; field_simp; norm_num
    rw [mul_add, h5]; linarith

/-! ### The central panel is read from its word -/

theorem panel_form {x : PalmSample} (hb : x.2.2.2 = false) : ∃ w : RingWord (palmBlue x) (palmRed x),
    (⟨(centralPanel x).length, (centralPanel x).baseIndex⟩ : Σ n, Fin n → ℕ) =
      ⟨palmBlue x + palmRed x, fun i => blues w i - 1⟩ := by
  obtain ⟨q, hq'⟩ : ∃ q : RingWord (palmBlue x) (palmRed x) × (Disk (palmBlue x) × Disk (palmRed x)),
      selectedCut (markedLoop x) (palmBlue x) (palmRed x) = some q :=
    P85.selected_exists P660.ring_law (m := markedLoop x) hb rfl rfl
  have hex : ∃ e, RingInOriginal (markedLoop x) q.1 q.2.1 q.2.2 e :=
    P505.ringInOriginal_of_cut (P85.selected_spec hq')
  refine ⟨q.1, ?_⟩
  unfold centralPanel
  dsimp only
  rw [hq']
  dsimp only
  exact congrArg (fun r : RingPanel (ST1.representative x.2.1.1.1) => (⟨r.length, r.baseIndex⟩ : Σ n, Fin n → ℕ))
    (dite_eq_left hex)

theorem runs_form {x : PalmSample} {w : RingWord (palmBlue x) (palmRed x)}
    (h : (⟨(centralPanel x).length, (centralPanel x).baseIndex⟩ : Σ n, Fin n → ℕ) =
      ⟨palmBlue x + palmRed x, fun i => blues w i - 1⟩) : P1302.centralRuns x = wordRuns w :=
  congrArg (fun p : Σ n, Fin n → ℕ => (List.range (palmBlue x)).map fun j =>
    ((List.finRange p.1).filter fun i => p.2 i = j).length - 1) h

/-- The first run. -/
theorem head_form {x : PalmSample} (hb : x.2.2.2 = false) (hk : 0 < palmBlue x) :
    P1302.centralHead x = (P1302.centralRuns x).headD 0 + 1 := by
  obtain ⟨w, hw⟩ := panel_form hb
  have h1 : P1302.centralHead x = fib w 0 := by
    refine (congrArg (fun p : Σ n, Fin n → ℕ => ((List.finRange p.1).filter fun i => p.2 i = 0).length) hw).trans ?_
    exact finRange_filter fun i => blues w i - 1 = 0
  have h2 := fib_pos w hk
  rw [h1, runs_form hw, runs_head w hk]; omega

/-- The inner count of a slice of the central ring. -/
theorem inner_form {x : PalmSample} (hb : x.2.2.2 = false) {p : MosaicPiece x} {t u : MosaicTime}
    (hp : p.request = .central t u) (h1 : p.outerStart ≤ p.outerStop) (h2 : p.outerStop ≤ palmBlue x) :
    p.innerCount = (((P1302.centralRuns x).drop p.outerStart).take (p.outerStop - p.outerStart)).sum := by
  obtain ⟨w, hw⟩ := panel_form hb
  set lo := p.outerStart
  set hi := p.outerStop
  have h3 : p.innerCount = ((List.finRange (centralPanel x).length).filter fun i =>
      lo ≤ (centralPanel x).baseIndex i ∧ (centralPanel x).baseIndex i < hi).length - (hi - lo) := by
    unfold MosaicPiece.innerCount MosaicPiece.outerCount
    rw [hp]
  have h4 : ((List.finRange (centralPanel x).length).filter fun i =>
      lo ≤ (centralPanel x).baseIndex i ∧ (centralPanel x).baseIndex i < hi).length =
      (Finset.univ.filter fun i => lo ≤ blues w i - 1 ∧ blues w i - 1 < hi).card := by
    refine (congrArg (fun p : Σ n, Fin n → ℕ => ((List.finRange p.1).filter fun i => lo ≤ p.2 i ∧ p.2 i < hi).length) hw).trans ?_
    exact finRange_filter fun i => lo ≤ blues w i - 1 ∧ blues w i - 1 < hi
  have h5 : (Finset.univ.filter fun i => lo ≤ blues w i - 1 ∧ blues w i - 1 < hi).card = ∑ j ∈ Finset.Ico lo hi, fib w j := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun i => blues w i - 1) (t := Finset.Ico lo hi)
      (fun i hi => Finset.mem_coe.2 (Finset.mem_Ico.2 (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2))]
    refine Finset.sum_congr rfl fun j hj => ?_
    unfold fib
    congr 1
    ext i
    have := Finset.mem_Ico.1 hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have h6 : ∑ j ∈ Finset.Ico lo hi, fib w j = ∑ j ∈ Finset.Ico lo hi, (fib w j - 1) + (hi - lo) := by
    have h0 : ∑ j ∈ Finset.Ico lo hi, (fib w j - 1 + 1) = ∑ j ∈ Finset.Ico lo hi, (fib w j - 1) + (hi - lo) := by
      rw [Finset.sum_add_distrib]; simp
    rw [← h0]
    exact Finset.sum_congr rfl fun j hj => by
      have := fib_pos w (show j < palmBlue x by have := Finset.mem_Ico.1 hj; omega); omega
  have h7 : ((((List.range (palmBlue x)).map fun j => fib w j - 1).drop lo).take (hi - lo)) =
      (List.range' lo (hi - lo)).map fun j => fib w j - 1 := by
    rw [← List.map_drop, ← List.map_take]
    congr 1
    refine List.ext_getElem (by simp; omega) fun i a b => ?_
    simp
  rw [h3, h4, h5, h6, Nat.add_sub_cancel, runs_form hw, runs_eq, h7, Finset.sum_Ico_eq_sum_range,
    List.range'_eq_map_range, List.map_map]
  rfl

end CriticalFK.P1594
