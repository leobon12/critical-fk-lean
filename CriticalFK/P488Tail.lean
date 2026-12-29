import CriticalFK.P488Words

/-! P488: late pieces are small, on one word: bounds in probability for one perimeter. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators Classical
namespace CriticalFK.P488
open F14 S08

abbrev Word := SideLengths × List Step

/-- The side sum was at most `M` and is at least `M'` later. -/
def Rebound (M M' : ℝ) (q : Word) : Prop :=
  ∃ i j c c', i ≤ j ∧ runLengths q.1 (q.2.take i) = some c ∧ runLengths q.1 (q.2.take j) = some c' ∧
    (c.perimeter : ℝ) ≤ M ∧ M' ≤ c'.perimeter

/-- The step `i` is a thick ring, and before it the side sum was at most `M`. -/
def LateThick (K : ℕ) (M : ℝ) (q : Word) : Prop :=
  ∃ i₀ i c x, i₀ ≤ i ∧ runLengths q.1 (q.2.take i₀) = some c ∧ (c.perimeter : ℝ) ≤ M ∧
    q.2[i]? = some x ∧ BadRing K x

def Compares (K m : ℕ) (ρ : ℝ≥0∞) : Prop := ∀ c : SideLengths,
  (∑' x, if BadRing K x then peelStepMass c x else 0) ≤ ρ * ∑' x, if LongRing m x then peelStepMass c x else 0

theorem early_thick {K m : ℕ} {ρ : ℝ≥0∞} (h : Compares K m ρ) (N k : ℕ) :
    S48.wordLaw k {q | ∃ i < N, ∃ x, q.2[i]? = some x ∧ BadRing K x} ≤ N * ρ := by
  refine wordLaw_le (fun b => ?_) k
  have h1 : {s : PeelingSequence | (b, S48.stopWord s) ∈ {q : Word | ∃ i < N, ∃ x, q.2[i]? = some x ∧ BadRing K x}} ⊆
      ⋃ i ∈ Finset.range N, {s | s ∈ (univ : Set PeelingSequence) ∧ ∃ x, s i = some x ∧ BadRing K x} := by
    rintro s ⟨i, hi, x, hx, hb⟩
    exact mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hi)) ⟨mem_univ _, x, stopWord_get hx, hb⟩
  refine (measure_mono h1).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun i _ => (step_compare h b i fun _ _ _ _ => mem_univ _).trans
    (mul_le_of_le_one_right zero_le prob_le_one)).trans ?_
  simp

lemma before_congr (b : SideLengths) {s s' : PeelingSequence} {i : ℕ} (h : ∀ j < i, s j = s' j) :
    beforeLengths b s i = beforeLengths b s' i := by
  unfold beforeLengths
  rw [show (fun j : Fin i => s j) = fun j : Fin i => s' j from funext fun j => h j j.2]

/-- `i₀` is the first time with side sum at most `M`, and since then there was no ring with `m` outer bases. -/
def FirstDip (b : SideLengths) (m : ℕ) (M : ℝ) (i₀ i : ℕ) (s : PeelingSequence) : Prop :=
  i₀ ≤ i ∧ (∃ c, beforeLengths b s i₀ = some c ∧ (c.perimeter : ℝ) ≤ M) ∧
    (∀ i₁ < i₀, ∀ c, beforeLengths b s i₁ = some c → M < c.perimeter) ∧
    ∀ i', i₀ ≤ i' → i' < i → ∀ x, s i' = some x → ¬ LongRing m x

lemma firstDip_congr {b : SideLengths} {m : ℕ} {M : ℝ} {i₀ i : ℕ} {s s' : PeelingSequence}
    (h : ∀ j < i, s j = s' j) (hs : FirstDip b m M i₀ i s) : FirstDip b m M i₀ i s' := by
  obtain ⟨h1, h2, h3, h4⟩ := hs
  refine ⟨h1, ?_, fun i₁ hi c hc => h3 i₁ hi c ?_, fun i' h5 h6 x hx => h4 i' h5 h6 x ((h i' h6).trans hx)⟩
  · rwa [← before_congr b fun j hj => h j (hj.trans_le h1)]
  · rwa [before_congr b fun j hj => h j (by omega)]

lemma long_step {c c' : SideLengths} {x : Step} {m : ℕ} (h : lengthStep c x = some c') (hx : LongRing m x) :
    m ≤ c'.perimeter := by
  cases x with
  | bridge a j => exact hx.elim
  | face a r =>
    have hr : r.length = m := hx
    simp only [lengthStep] at h
    split_ifs at h with h1
    obtain rfl := Option.some.inj h
    rw [P160.set_perimeter]; omega

theorem late_thick {K m : ℕ} {ρ : ℝ≥0∞} (h : Compares K m ρ) {M M' : ℝ} (hm : M' ≤ m) (k : ℕ) :
    S48.wordLaw k {q | (runLengths q.1 q.2).isSome ∧ LateThick K M q ∧ ¬ Rebound M M' q} ≤ ρ := by
  refine wordLaw_le (fun b => ?_) k
  let G : ℕ → Set PeelingSequence := fun i => {s | ∃ i₀, FirstDip b m M i₀ i s}
  let A : ℕ → Set PeelingSequence := fun i => {s | s ∈ G i ∧ ∃ x, s i = some x ∧ LongRing m x}
  have hG : ∀ i, ∀ s s' : PeelingSequence, (∀ j < i, s j = s' j) → s ∈ G i → s' ∈ G i :=
    fun i s s' h ⟨i₀, h1⟩ => ⟨i₀, firstDip_congr h h1⟩
  have hsub : {s : PeelingSequence | (b, S48.stopWord s) ∈
      {q : Word | (runLengths q.1 q.2).isSome ∧ LateThick K M q ∧ ¬ Rebound M M' q}} ⊆
      ⋃ i, {s | s ∈ G i ∧ ∃ x, s i = some x ∧ BadRing K x} := by
    rintro s ⟨hv, ⟨i₁, i, c, x, h1, h2, h3, h4, h5⟩, hR⟩
    set w := S48.stopWord s with hw
    have hi : i < w.length := (List.getElem?_eq_some_iff.1 h4).1
    have hs : ∀ j < w.length, s j = w[j]? := fun j hj => by
      rw [List.getElem?_eq_getElem hj]; exact stopWord_get (List.getElem?_eq_getElem hj)
    have hb : ∀ j ≤ w.length, beforeLengths b s j = runLengths b (w.take j) := fun j hj =>
      before_take b s hj fun l hl => hs l (hl.trans_le hj)
    have hE : ∃ i₀, ∃ c, beforeLengths b s i₀ = some c ∧ (c.perimeter : ℝ) ≤ M :=
      ⟨i₁, c, by rw [hb _ (h1.trans hi.le)]; exact h2, h3⟩
    have hle : Nat.find hE ≤ i := (Nat.find_le ⟨c, by rw [hb _ (h1.trans hi.le)]; exact h2, h3⟩).trans h1
    refine mem_iUnion.2 ⟨i, ⟨Nat.find hE, hle, Nat.find_spec hE, fun j hj d hd => ?_, fun j hj hji y hy hl => ?_⟩,
      x, stopWord_get h4, h5⟩
    · by_contra hc
      exact Nat.find_min hE hj ⟨d, hd, not_lt.1 hc⟩
    · obtain ⟨c₀, h6, h7⟩ := Nat.find_spec hE
      have hj1 : j + 1 ≤ w.length := by omega
      have h8 : (runLengths b (w.take (j + 1))).isSome := by
        simp only at hv
        rw [← List.take_append_drop (j + 1) w, P163.runLengths_append] at hv
        cases hr : runLengths b (w.take (j + 1)) with
        | none => rw [hr] at hv; simp at hv
        | some d => rfl
      obtain ⟨c₂, h9⟩ := Option.isSome_iff_exists.1 h8
      have h10 : beforeLengths b s (j + 1) = some c₂ := by rw [hb _ hj1]; exact h9
      rw [P165.before_succ, Option.bind_eq_some_iff] at h10
      obtain ⟨d, h11, h12⟩ := h10
      rw [hy, Option.bind_some] at h12
      have h13 := long_step h12 hl
      refine hR ⟨Nat.find hE, j + 1, c₀, c₂, by omega, ?_, h9, h7, hm.trans (by exact_mod_cast h13)⟩
      rw [← hb _ (hle.trans hi.le)]; exact h6
  have hdis : Pairwise (Function.onFun Disjoint A) := by
    have key : ∀ i j, i < j → ∀ s, s ∈ A i → s ∈ A j → False := by
      rintro i j hij s ⟨⟨i₀, h1⟩, x, hx, hl⟩ ⟨⟨j₀, h2⟩, -⟩
      have e : i₀ = j₀ := by
        obtain ⟨c, hc, hc'⟩ := h1.2.1
        obtain ⟨d, hd, hd'⟩ := h2.2.1
        rcases lt_trichotomy i₀ j₀ with h | h | h
        · exact absurd hc' (not_le.2 (h2.2.2.1 _ h c hc))
        · exact h
        · exact absurd hd' (not_le.2 (h1.2.2.1 _ h d hd))
      subst e
      exact h2.2.2.2 i h1.1 hij x hx hl
    intro i j hij
    refine Set.disjoint_left.2 fun s hi hj => ?_
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h s hi hj
    · exact key j i h s hj hi
  have hN : ∀ n (S : Set (Option Step)), MeasurableSet {s : PeelingSequence | s n ∈ S} := fun n S =>
    measurable_pi_apply n (MeasurableSet.of_discrete (s := S))
  have hbm : ∀ i (S : Set (Option SideLengths)), MeasurableSet {s : PeelingSequence | beforeLengths b s i ∈ S} := by
    intro i S
    have := P163.countable_step
    have h1 : Measurable fun s : PeelingSequence => fun j : Fin i => s j :=
      Measurable.of_eval fun j => measurable_pi_apply _
    exact h1 (MeasurableSet.of_discrete (s := {a : Fin i → Option Step |
      (List.ofFn a).foldl (fun c a => c.bind fun d => a.bind (lengthStep d)) (some b) ∈ S}))
  have hA : ∀ i, MeasurableSet (A i) := by
    intro i
    have e : A i = (⋃ i₀, {_s | i₀ ≤ i} ∩ ({s | beforeLengths b s i₀ ∈ {o | ∃ c, o = some c ∧ (c.perimeter : ℝ) ≤ M}} ∩
        ((⋂ i₁, ⋂ _ : i₁ < i₀, {s | beforeLengths b s i₁ ∈ {o | ∀ c, o = some c → M < c.perimeter}}) ∩
          ⋂ i', ⋂ _ : i₀ ≤ i', ⋂ _ : i' < i, {s | s i' ∈ {o | ∀ x, o = some x → ¬ LongRing m x}}))) ∩
        {s | s i ∈ {o | ∃ x, o = some x ∧ LongRing m x}} := by
      ext s; simp [A, G, FirstDip]
    rw [e]
    exact (MeasurableSet.iUnion fun i₀ => (MeasurableSet.const _).inter ((hbm _ _).inter
      ((MeasurableSet.iInter fun i₁ => .iInter fun _ => hbm _ _).inter
        (.iInter fun i' => .iInter fun _ => .iInter fun _ => hN _ _)))).inter (hN _ _)
  calc _ ≤ ∑' i, peelingSequenceLaw b {s | s ∈ G i ∧ ∃ x, s i = some x ∧ BadRing K x} :=
        (measure_mono hsub).trans (measure_iUnion_le _)
    _ ≤ ∑' i, ρ * peelingSequenceLaw b (A i) := ENNReal.tsum_le_tsum fun i => step_compare h b i (hG i)
    _ = ρ * peelingSequenceLaw b (⋃ i, A i) := by rw [ENNReal.tsum_mul_left, measure_iUnion hdis hA]
    _ ≤ ρ := mul_le_of_le_one_right zero_le prob_le_one

end CriticalFK.P488
#print axioms CriticalFK.P488.late_thick
