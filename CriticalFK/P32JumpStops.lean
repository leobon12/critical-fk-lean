import CriticalFK.P32CauchyRegular
import MoT.Pf.S27_F1

/-! Enumeration of jumps using bounded stopping times. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P32.LevyRegularity
open MoT.Lev MoT.Pf.S27_F1
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ}

lemma count_mono {x : ℝ≥0 → ℝ} (hx : IsCadlag x) {ε : ℝ} (hε : 0 < ε)
    {s t : ℝ≥0} (hst : s ≤ t) : cnt ε s x ≤ cnt ε t x := by
  rw [cnt_eq hx hε, cnt_eq hx hε]
  exact encard_le_encard fun u hu => ⟨⟨hu.1.1, hu.1.2.trans hst⟩, hu.2⟩

lemma count_le_total {x : ℝ≥0 → ℝ} (hx : IsCadlag x) {ε : ℝ} (hε : 0 < ε)
    (t : ℝ≥0) : cnt ε t x ≤ total ε x := by
  obtain ⟨k, hk⟩ := exists_nat_ge t
  exact (count_mono hx hε hk).trans (le_iSup (fun k : ℕ => cnt ε k x) k)

lemma time_le_iff {x : ℝ≥0 → ℝ} (hx : IsCadlag x) {ε : ℝ} (hε : 0 < ε)
    {n : ℕ} (hn : ((n + 1 : ℕ) : ℕ∞) ≤ total ε x) (t : ℝ≥0) :
    tm ε n x ≤ t ↔ ((n + 1 : ℕ) : ℕ∞) ≤ cnt ε t x := by
  obtain ⟨r, hr, hj, he, ht⟩ := exists_nth hx hε hn
  rw [ht, cnt_eq hx hε, ← he]
  refine ⟨fun h => encard_le_encard fun u hu =>
    ⟨⟨hu.1.1, hu.1.2.trans h⟩, hu.2⟩, fun h => ?_⟩
  by_contra hno
  exact (not_lt_of_ge h) ((finite_big hx hε t).encard_lt_encard
    (big_ssubset (not_le.1 hno) hr hj))

lemma jump_time_index {x : ℝ≥0 → ℝ} (hx : IsCadlag x) {ε : ℝ} (hε : 0 < ε)
    {r : ℝ≥0} (hr : ε < jump x r) :
    ∃ n : ℕ, ((n + 1 : ℕ) : ℕ∞) ≤ cnt ε r x ∧ tm ε n x = r := by
  have hr0 := pos_of_jump (hε.trans hr).ne'
  have hf := finite_big hx hε r
  have hn : 0 < hf.toFinset.card := Finset.card_pos.2
    ⟨r, hf.mem_toFinset.2 ⟨⟨hr0, le_rfl⟩, hr⟩⟩
  let n := hf.toFinset.card - 1
  have he : (big ε r x).encard = ((n + 1 : ℕ) : ℕ∞) := by
    rw [hf.encard_eq_coe_toFinset_card]
    simp only [n, Nat.sub_add_cancel hn]
  have hc : ((n + 1 : ℕ) : ℕ∞) ≤ cnt ε r x := by rw [cnt_eq hx hε, he]
  obtain ⟨s, hs, hj, he', ht⟩ := exists_nth hx hε (hc.trans (count_le_total hx hε r))
  refine ⟨n, hc, ht.trans ?_⟩
  rcases lt_trichotomy s r with h | h | h
  · have hh := (finite_big hx hε s).encard_lt_encard (big_ssubset h hr0 hr)
    rw [he, he'] at hh
    exact (lt_irrefl _ hh).elim
  · exact h
  · have hh := (finite_big hx hε r).encard_lt_encard (big_ssubset h hs hj)
    rw [he, he'] at hh
    exact (lt_irrefl _ hh).elim

lemma bounded_jump_stop (hX : IsLevy X P) {𝓕 : Filtration ℝ≥0 mΩ}
    (h𝓕 : IsIncrFilt 𝓕 X P) {ε : ℝ} (hε : 0 < ε) (n N : ℕ) :
    ∃ S : Ω → ℝ≥0, IsStoppingTime 𝓕 (fun ω => (S ω : WithTop ℝ≥0)) ∧
      ∀ᵐ ω ∂P, ((n + 1 : ℕ) : ℕ∞) ≤ cnt ε N (path X ω) →
        S ω = tm ε n (path X ω) := by
  let Z := toMeasurable P {ω | ¬ IsCadlag (path X ω)}
  have hZm : MeasurableSet Z := measurableSet_toMeasurable _ _
  have hZ0 : P Z = 0 := by rw [measure_toMeasurable]; exact hX.cadlag
  have hZF : ∀ t, MeasurableSet[𝓕 t] Z :=
    fun t => 𝓕.mono zero_le _ (h𝓕.null Z hZm hZ0)
  have hx : ∀ ω ∉ Z, IsCadlag (path X ω) := by
    intro ω hω
    by_contra h
    exact hω (subset_toMeasurable _ _ h)
  let S : Ω → ℝ≥0 := fun ω => if ω ∈ Z then 0 else
    if ((n + 1 : ℕ) : ℕ∞) ≤ cnt ε N (path X ω) then tm ε n (path X ω) else N
  refine ⟨S, fun t => ?_, ?_⟩
  · have hm : Measurable[𝓕 t] (fun ω => cnt ε t (path X ω)) :=
      measurable_cnt (Y := X) fun q hq => (h𝓕.adapted q).mono (𝓕.mono hq) le_rfl
    change MeasurableSet[𝓕 t] {ω | (S ω : WithTop ℝ≥0) ≤ t}
    by_cases hNt : (N : ℝ≥0) ≤ t
    · have he : {ω | (S ω : WithTop ℝ≥0) ≤ t} = univ := by
        ext ω
        simp only [mem_ofPred_eq, WithTop.coe_le_coe, mem_univ, iff_true]
        dsimp [S]
        split_ifs with hω hn
        · exact zero_le
        · exact ((time_le_iff (hx ω hω) hε
            (hn.trans (count_le_total (hx ω hω) hε N)) N).2 hn).trans hNt
        · exact hNt
      rw [he]
      exact MeasurableSet.univ
    · have htN := le_of_lt (not_le.1 hNt)
      have he : {ω | (S ω : WithTop ℝ≥0) ≤ t} =
          Z ∪ (Zᶜ ∩ {ω | ((n + 1 : ℕ) : ℕ∞) ≤ cnt ε t (path X ω)}) := by
        ext ω
        simp only [mem_ofPred_eq, WithTop.coe_le_coe, mem_union, mem_inter_iff, mem_compl_iff]
        by_cases hω : ω ∈ Z
        · simp [S, hω]
        simp only [S, hω, ite_false, false_or, not_false_eq_true, true_and]
        by_cases hn : ((n + 1 : ℕ) : ℕ∞) ≤ cnt ε N (path X ω)
        · simp only [hn, ite_true]
          exact time_le_iff (hx ω hω) hε (hn.trans (count_le_total (hx ω hω) hε N)) t
        · simp only [hn, ite_false, hNt, false_iff, not_le]
          exact lt_of_le_of_lt (count_mono (hx ω hω) hε htN) (not_le.1 hn)
      rw [he]
      exact (hZF t).union ((hZF t).compl.inter
        (hm (MeasurableSet.of_discrete (s := Ici ((n + 1 : ℕ) : ℕ∞)))))
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hZ0] with ω hω hn
    dsimp only [S]
    rw [if_neg hω, if_pos hn]

#print axioms bounded_jump_stop
end CriticalFK.P32.LevyRegularity
