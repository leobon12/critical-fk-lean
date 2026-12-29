import CriticalFK.P1405First
import CriticalFK.P1405Main
import CriticalFK.P1406Rows
import CriticalFK.P1506Walk

/-! The parameters of the independent reference blocks stay in a compact set, for every sequence
of scales: rows from `P1406.rows_tight`, paths from `P1506.words_tight`, counts from their free
sums. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1405
open I01 P1298

/-- A retained count is of the order of the scale. -/
theorem chunk_touched (c : FiniteChartCode) (b : Fin c.blocks) (P : ℝ) (hP : 1 < P) (m : ℕ)
    (i : Fin (compiledLayout c b).chunks.length) :
    referenceBlockLaw c b P {z | z.1.1.2.1 i ∈ {n | touched m P n}} ≤
      ENNReal.ofReal (2 * Real.exp 1 * ((2 + 8 * Real.exp (3 / 2)) / ((m : ℝ) + 1))) := by
  have hP0 : 0 < P := by linarith
  refine (chunk_event c b P hP i _).trans
    ((mul_le_mul_right (count_touched P hP.le m) _).trans (le_of_eq ?_))
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1; field_simp

/-- Free mass of the words of touched length. -/
theorem touched_words (T : ℝ) (hT : 1 ≤ T) (m : ℕ) :
    ∑' w : List S08.RawMove, (if w ∈ {w : List S08.RawMove | touched m T w.length} then
      S13.positiveCountMass T w.length * P1297.rawWordWeight w else 0) ≤
      ENNReal.ofReal ((2 + 8 * Real.exp (3 / 2)) / ((m : ℝ) + 1) * T) := by
  refine le_trans (le_of_eq ?_) (count_touched T hT m)
  rw [← P1431.word_sum fun n => if touched m T n then S13.positiveCountMass T n else 0]
  refine tsum_congr fun w => ?_
  by_cases h : touched m T w.length
  · rw [ite_eq_left (show w ∈ {w : List S08.RawMove | touched m T w.length} from h), ite_eq_left h]
  · rw [ite_eq_right (show w ∉ {w : List S08.RawMove | touched m T w.length} from h),
      ite_eq_right h, zero_mul]

theorem sum_union {X : Type*} (D E F : Set X) (h : D ⊆ E ∪ F) (f : X → ℝ≥0∞) :
    ∑' w, (if w ∈ D then f w else 0) ≤
      ∑' w, (if w ∈ E then f w else 0) + ∑' w, (if w ∈ F then f w else 0) := by
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun w => ?_
  by_cases hD : w ∈ D
  · rw [ite_eq_left hD]
    rcases h hD with h1 | h1
    · rw [ite_eq_left h1]; exact le_self_add
    · rw [ite_eq_left h1]; exact le_add_self
  · rw [ite_eq_right hD]; exact zero_le

/-- A retained word has touched length, or a path outside a set which is unlikely at each
bounded length. -/
theorem sweep_bad (c : FiniteChartCode) (b : Fin c.blocks) (P : ℝ) (hP : 1 < P) (m : ℕ)
    (K : Set S12.SidePath) (η : ℝ) (hη : 0 ≤ η)
    (hK : ∀ n : ℕ, (n : ℝ) / F05.peelingTime P ≤ (m : ℝ) + 1 →
      S08.rawWordLaw S03.cStar S03.f S03.gTilde n
        {w | stepWordPath P (List.ofFn w) ∉ K} ≤ ENNReal.ofReal η)
    (i : Fin (compiledLayout c b).sweeps.length) :
    referenceBlockLaw c b P {z | rawWord z.1.1 i ∈ {w | touched m (F05.peelingTime P) w.length ∨
        ((w.length : ℝ) / F05.peelingTime P ≤ (m : ℝ) + 1 ∧ stepWordPath P w ∉ K)}} ≤
      ENNReal.ofReal (2 * Real.exp 1 * ((2 + 8 * Real.exp (3 / 2)) / ((m : ℝ) + 1)) +
        2 * Real.exp 1 * (2 * Real.exp 2 * η)) := by
  have hT := P1431.one_lt_peeling hP
  set T := F05.peelingTime P
  have hT0 : 0 < T := by linarith
  let E : Set (List S08.RawMove) :=
    {w | (w.length : ℝ) / T ≤ (m : ℝ) + 1 ∧ stepWordPath P w ∉ K}
  have h2 := P1506.event_count (η := η) hT.le E (by
    intro n
    by_cases hn : (n : ℝ) / T ≤ (m : ℝ) + 1
    · exact (measure_mono fun w hw => hw.2).trans (hK n hn)
    · have e : {w : Fin n → S08.RawMove | List.ofFn w ∈ E} = ∅ := by
        ext w
        simp only [E, mem_ofPred_eq, List.length_ofFn, mem_empty_iff_false, iff_false]
        exact fun h => hn h.1
      rw [e, measure_empty]; exact zero_le)
  refine (sweep_event c b P hP i _).trans ?_
  have h3 := (sum_union {w : List S08.RawMove | touched m T w.length ∨
      ((w.length : ℝ) / T ≤ (m : ℝ) + 1 ∧ stepWordPath P w ∉ K)}
    {w | touched m T w.length} E (fun w hw => hw)
    fun w => S13.positiveCountMass T w.length * P1297.rawWordWeight w).trans
      (add_le_add (touched_words T hT.le m) h2)
  refine (mul_le_mul_right h3 _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1; field_simp
  exact div_self hT0.ne'

/-- **Compact containment** of the block parameters. -/
theorem params_tight (c : FiniteChartCode) (hc : c.Separable) (P : ℕ → ℝ)
    (hP : Tendsto P atTop atTop) : ParamsTight c P := by
  intro ε hε
  let s : ℝ := ∑ b : Fin c.blocks, ((compiledLayout c b).sweeps.length : ℝ)
  let t : ℝ := ∑ b : Fin c.blocks, ((compiledLayout c b).chunks.length : ℝ)
  have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have ht : 0 ≤ t := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  let η : ℝ := ε / (2 * (s + t + 1))
  have hη : 0 < η := by positivity
  obtain ⟨B, P₀, hB⟩ := P1406.rows_tight c hc (ε / 2) (by positivity)
  let A : ℝ := 2 * Real.exp 1 * (2 + 8 * Real.exp (3 / 2))
  have hA : 0 < A := by positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * A / η)
  have hm0 : (0:ℝ) < (m : ℝ) + 1 := by positivity
  have hm1 : 2 * Real.exp 1 * ((2 + 8 * Real.exp (3 / 2)) / ((m : ℝ) + 1)) ≤ η / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hm0]
    have h1 : 2 * A < m * η := (div_lt_iff₀ hη).1 hm
    change A ≤ _
    nlinarith
  let θ : ℝ := η / (8 * Real.exp 1 * Real.exp 2)
  have hθ : 0 < θ := by positivity
  have hθ1 : 2 * Real.exp 1 * (2 * Real.exp 2 * θ) = η / 2 := by
    simp only [θ]; field_simp; ring
  obtain ⟨K, hK, hKe⟩ := P1506.words_tight hP ((m : ℝ) + 1) (ENNReal.ofReal θ)
    (ENNReal.ofReal_pos.2 hθ)
  let B' : ℝ := max B ((m : ℝ) + 1)
  have hB'0 : 0 ≤ B' := hm0.le.trans (le_max_right _ _)
  let S₀ : Set BlockParameter :=
    (univ.pi fun _ : ℕ => Icc (-B') B') ×ˢ univ.pi fun _ : ℕ => K ∪ {stepWordPath 0 []}
  have hS₀ : IsCompact S₀ := (isCompact_univ_pi fun _ => isCompact_Icc).prod
    (isCompact_univ_pi fun _ => hK.union isCompact_singleton)
  refine ⟨univ.pi fun _ => S₀, isCompact_univ_pi fun _ => hS₀, ?_⟩
  filter_upwards [hKe, hP.eventually_ge_atTop P₀, hP.eventually_gt_atTop 1] with j h1 h2 h3
  have hP0 : 0 < P j := by linarith
  have hT := P1431.one_lt_peeling h3
  have hT0 : 0 < F05.peelingTime (P j) := by linarith
  have := fun b => blockLaw_probability c b (P j)
  let U (b : Fin c.blocks) (i : Fin (compiledLayout c b).sweeps.length) : Set (BlockAtom c b) :=
    {z | rawWord z.1.1 i ∈ {w | touched m (F05.peelingTime (P j)) w.length ∨
      ((w.length : ℝ) / F05.peelingTime (P j) ≤ (m : ℝ) + 1 ∧ stepWordPath (P j) w ∉ K)}}
  let V (b : Fin c.blocks) (i : Fin (compiledLayout c b).chunks.length) : Set (BlockAtom c b) :=
    {z | z.1.1.2.1 i ∈ {n | touched m (P j) n}}
  have hU : ∀ b i, referenceBlockLaw c b (P j) (U b i) ≤ ENNReal.ofReal η := fun b i =>
    (sweep_bad c b (P j) h3 m K θ hθ.le h1 i).trans (ENNReal.ofReal_le_ofReal (by linarith))
  have hV : ∀ b i, referenceBlockLaw c b (P j) (V b i) ≤ ENNReal.ofReal η := fun b i =>
    (chunk_touched c b (P j) h3 m i).trans (ENNReal.ofReal_le_ofReal (by linarith))
  let W (b : Fin c.blocks) : Set (BlockAtom c b) := (⋃ i, U b i) ∪ ⋃ i, V b i
  have hW : ∀ b, referenceBlockLaw c b (P j) (W b) ≤ ENNReal.ofReal
      ((((compiledLayout c b).sweeps.length : ℝ) + (compiledLayout c b).chunks.length) * η) := by
    intro b
    have w1 : ∀ {n : ℕ} (X : Fin n → Set (BlockAtom c b)),
        (∀ i, referenceBlockLaw c b (P j) (X i) ≤ ENNReal.ofReal η) →
        referenceBlockLaw c b (P j) (⋃ i, X i) ≤ ENNReal.ofReal (n * η) := by
      intro n X hX
      refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun i _ => hX i).trans ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    refine (measure_union_le _ _).trans ((add_le_add (w1 _ (hU b)) (w1 _ (hV b))).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
  have hsub : {a : BlockAtoms c | paramsOf c (P j) a ∉ univ.pi fun _ => S₀} ⊆
      {a | ∃ b i, B < |rowsOf c (P j) a b i|} ∪ ⋃ b, Function.eval b ⁻¹' W b := by
    intro a ha
    by_contra hn
    rw [mem_union, not_or] at hn
    obtain ⟨n1, n2⟩ := hn
    simp only [mem_ofPred_eq, not_exists, not_lt] at n1
    simp only [mem_iUnion, not_exists, mem_preimage, Function.eval, W, mem_union, not_or] at n2
    refine ha fun b _ => ⟨fun k _ => ?_, fun k _ => ?_⟩
    · -- numbers
      suffices h : |(blockParameter (a b) (P j)).1 k| ≤ B' from abs_le.1 h
      have key : ∀ (l : List ℝ), (∀ x ∈ l, |x| ≤ B') → |l[k]?.getD 0| ≤ B' := by
        intro l hl
        cases hx : l[k]? with
        | none => simpa using hB'0
        | some x => exact hl x (List.mem_of_getElem? hx)
      refine key _ fun x hx => ?_
      rcases List.mem_append.1 hx with hx | hx
      · rcases List.mem_append.1 hx with hx | hx
        · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
          exact (n1 b i).trans (le_max_left _ _)
        · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
          have h4 := fun h => (n2 b).1 i (Or.inl h)
          have h5 : (rawWord (a b).1.1 i).length = (a b).1.1.1.1 i := List.length_ofFn
          rw [h5] at h4
          have h6 := not_lt.1 (not_or.1 h4).2
          rw [abs_of_nonneg (by positivity), div_le_iff₀ hT0]
          exact h6.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hT0.le)
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
        have h6 := not_lt.1 (not_or.1 ((n2 b).2 i)).2
        rw [abs_of_nonneg (by positivity), div_le_iff₀ hP0]
        exact h6.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hP0.le)
    · -- paths
      change blockSweepPath (a b) (P j) k ∈ K ∪ {stepWordPath 0 []}
      by_cases hk : k < (compiledLayout c b).sweeps.length
      · left
        have e : blockSweepPath (a b) (P j) k = stepWordPath (P j) (rawWord (a b).1.1 ⟨k, hk⟩) := by
          simp only [blockSweepPath, hk, dite_true]; rfl
        rw [e]
        have h4 := not_or.1 ((n2 b).1 ⟨k, hk⟩)
        have h6 := not_lt.1 (not_or.1 h4.1).2
        by_contra hKn
        exact h4.2 ⟨(div_le_iff₀ hT0).2 h6, hKn⟩
      · right
        have e : blockSweepPath (a b) (P j) k = stepWordPath (P j) [] := by
          simp only [blockSweepPath, hk, dite_false]; rfl
        rw [e]; exact stepWordPath_nil _ _
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add (hB (P j) h2 h3)
    ((measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum
      (g := fun b => ENNReal.ofReal ((((compiledLayout c b).sweeps.length : ℝ) +
        (compiledLayout c b).chunks.length) * η)) fun b _ => ?_))).trans ?_))
  · rw [(measurePreserving_eval (fun b => referenceBlockLaw c b (P j)) b).measure_preimage
      (Set.to_countable _).measurableSet.nullMeasurableSet]
    exact hW b
  · rw [← ENNReal.ofReal_sum_of_nonneg fun b _ => by positivity,
      ← ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun b _ => by positivity),
      ← Finset.sum_mul, Finset.sum_add_distrib]
    refine ENNReal.ofReal_le_ofReal ?_
    change ε / 2 + (s + t) * η ≤ ε
    have h7 : (s + t + 1) * η = ε / 2 := by simp only [η]; field_simp
    nlinarith

end CriticalFK.P1405
