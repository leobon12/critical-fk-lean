import CriticalFK.P187Frame

/-! The finite words of S08/S09 (raw coordinates, scaled paths, switch strings) in terms of
the side lengths `ht` and the scaled side lengths `sd`. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P187
open S08 S09 P165

/-- First `N` moves of a word. -/
def pre (w : PeelingSequence) (N : ℕ) : Fin N → RawMove := fun i => sequenceMove w i

lemma raw_pre (w : PeelingSequence) (a : F14.Side) {N j : ℕ} (hj : j ≤ N) :
    rawCoordinate (pre w N) a j = disp w a j := by
  have h1 : wordVector (pre w N) j = ∑ i ∈ Finset.range j, rawVector (sequenceMove w i) := by
    unfold wordVector pre
    rw [Fin.sum_univ_eq_sum_range (fun i => if i < j then rawVector (sequenceMove w i) else 0) N,
      ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
  have h2 : ∀ m, S07.coordinate (cs a)
      (∑ i ∈ Finset.range m, rawVector (sequenceMove w i)) = (disp w a m : ℤ) := by
    intro m
    induction m with
    | zero => cases a <;> simp [disp, S07.coordinate, continuumSide]
    | succ m ih =>
      rw [Finset.sum_range_succ, disp_succ, Int.cast_add, ← ih]
      rcases hm : sequenceMove w m with ⟨t, k⟩
      cases a <;> cases t <;> simp [S07.coordinate, continuumSide, rawVector]
  rw [← h2 j, ← h1]
  cases a <;> rfl

lemma scaled_eval {P : ℝ} (hP : 1 < P) (b : SideLengths) (w : PeelingSequence) {N : ℕ}
    {t : ℝ≥0} (ht : count P t ≤ N) :
    scaledWordPath P ((b.left : ℝ) / P, (b.right : ℝ) / P) (pre w N) t 0 =
        sd P b w .left (count P t) ∧
      scaledWordPath P ((b.left : ℝ) / P, (b.right : ℝ) / P) (pre w N) t 1 =
        sd P b w .right (count P t) := by
  have h1 := raw_pre w .left ht
  have h2 := raw_pre w .right ht
  simp only [rawCoordinate] at h1 h2
  unfold scaledWordPath GMCTilings.stepPath
  rw [dite_eq_left (mesh_pos' hP)]
  simp only [GMCTilings.stepFun]
  rw [show ⌊t / Real.toNNReal (1 / F05.peelingTime P)⌋₊ = count P t from rfl]
  constructor
  · simp [h1, sd, P187.ht, SideLengths.get, add_div]
  · simp [h2, sd, P187.ht, SideLengths.get, add_div]

lemma leftLim_mem {f : ℝ≥0 → ℝ} {t : ℝ≥0} {y c M : ℝ} (ht : 0 < t)
    (hf : Tendsto f (𝓝[<] t) (𝓝 y)) (h : ∀ s < t, f s ∈ Icc c M) :
    Function.leftLim f t ∈ Icc c M := by
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  rw [leftLim_eq_of_tendsto hf]
  exact isClosed_Icc.mem_of_tendsto hf (by filter_upwards [self_mem_nhdsWithin] with s hs using h s hs)

/-- Bounds at the states give the localization of S08. -/
lemma compact_of_bounds {P : ℝ} (hP : 1 < P) (b : SideLengths) (w : PeelingSequence) {N : ℕ}
    {h : ℝ≥0} (hN : count P h ≤ N) {c M : ℝ}
    (hB : ∀ a, ∀ m ≤ count P h, c ≤ sd P b w a m ∧ sd P b w a m ≤ M) :
    CompactSurvival h c M (scaledWordPath P ((b.left : ℝ) / P, (b.right : ℝ) / P) (pre w N)) := by
  set X := scaledWordPath P ((b.left : ℝ) / P, (b.right : ℝ) / P) (pre w N)
  have h1 : ∀ s ≤ h, ∀ i : Fin 2, X s i ∈ Icc c M := by
    intro s hs i
    have e := scaled_eval hP b w ((count_mono P hs).trans hN)
    fin_cases i
    · have := hB .left _ (count_mono P hs)
      simp only [Fin.zero_eta, X]; rw [e.1]; exact this
    · have := hB .right _ (count_mono P hs)
      simp only [Fin.mk_one, X]; rw [e.2]; exact this
  intro t ht i
  refine ⟨(h1 t ht i).1, (h1 t ht i).2, fun h0 => ?_⟩
  obtain ⟨y, hy⟩ := X.cadlag.tendsto_nhdsLT t
  have hy' : Tendsto (fun s => X s i) (𝓝[<] t) (𝓝 (y i)) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto y).comp hy
  exact leftLim_mem h0 hy' fun s hs => h1 s (hs.le.trans ht) i

/-- A chain with positive duration is a completed switch string. -/
lemma long_of_chain {b : SideLengths} {w : PeelingSequence} {N s₀ s₁ : ℕ} {e : F14.Side}
    (hN : s₁ ≤ N) (h : Chain (ht b w) s₀ s₁ e) {d : ℝ} (hd : 0 < d)
    (hs : d ≤ (s₁ : ℝ) - s₀) : longSwitchString (pre w N) d := by
  obtain ⟨k, a, t, h0, hl, -, ht, hi⟩ := h
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exfalso
      have : s₀ = s₁ := by rw [← h0, ← hl]; rfl
      rw [this, sub_self] at hs; linarith
    · exact hk
  have hle : s₀ ≤ s₁ := by rw [← h0, ← hl]; exact ht.monotone (Fin.zero_le _)
  refine ⟨k, hk, a, t, ⟨ht, fun i => ?_⟩, ?_⟩
  · have hb : t i.succ ≤ N := (ht.monotone (Fin.le_last _)).trans (hl.trans_le hN)
    have hlt : t i.castSucc < t i.succ := ht Fin.castSucc_lt_succ
    obtain ⟨g1, g2, g3⟩ := hi i
    refine ⟨g1, hlt, hb, ?_, fun m h1 h2 => ?_⟩
    · rw [raw_pre w _ hb, raw_pre w _ (hlt.le.trans hb)]
      simp only [P187.ht] at g2
      have : disp w (a i.castSucc) (t i.succ) = disp w (a i.castSucc) (t i.castSucc) - 1 := by omega
      rw [this]; push_cast; ring
    · rw [raw_pre w _ (hlt.le.trans hb), raw_pre w _ (h2.le.trans hb)]
      have := g3 m h1 h2
      simp only [P187.ht] at this
      exact_mod_cast (by omega : disp w (a i.castSucc) (t i.castSucc) ≤ disp w (a i.castSucc) m)
  · rw [h0, hl, Nat.cast_sub hle]; exact hs

end CriticalFK.P187
