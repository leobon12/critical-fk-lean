import CriticalFK.P1892Nuis
import CriticalFK.P1892Block
import CriticalFK.P1752Plan
import CriticalFK.P1298Rows
import CriticalFK.P881Base

/-! P1892: `P1752.Gap2`. A nontrivial linear form of durations has no atom in a limit law of the scales.
If a nuisance sweep has a coefficient ≠ 0, its length is confined given the blocks and the other sweeps;
otherwise the form reads the blocks only, and one retained length of one block is confined. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1892
open I01 P1298 P1431 P1752

variable (c : FiniteChartCode)

theorem rank_lt' {j : ℕ} (hj : j ∈ sweepSet c) : sweepRank (reqs c) j < c.key.schema.sweeps := by
  obtain ⟨b, hb, hs⟩ := mem_sweepSet.1 hj
  exact (List.getElem?_eq_some_iff.mp (P865.filter_get MosaicRequest.isSweep _ hb hs)).1

theorem rank_ne {j j' : ℕ} (hj : j ∈ sweepSet c) (hj' : j' ∈ sweepSet c) (h : j ≠ j') :
    sweepRank (reqs c) j ≠ sweepRank (reqs c) j' := by
  obtain ⟨b, hb, hs⟩ := mem_sweepSet.1 hj
  obtain ⟨b', hb', hs'⟩ := mem_sweepSet.1 hj'
  exact fun he => h (P881.rank_inj MosaicRequest.isSweep _ hb hs hb' hs' he)

/-- A retained word is read from the blocks only. -/
theorem word_retained (hc : c.Separable) {i : ℕ} (hi : c.sweepRetained i) (a : BlockAtoms c)
    (n n' : NuisanceStage c) : keyWord c (a, n) i = keyWord c (a, n') i := by
  obtain ⟨b, hb⟩ := hi
  obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hb
  rw [keyWord_retained c hc, keyWord_retained c hc]

/-- Length of a nuisance word. -/
theorem word_free {i : ℕ} (hi : ¬ c.sweepRetained i) (h : i < c.key.schema.sweeps)
    (k : RawChartKey c) : (keyWord c k i).length = (k.2.2.2 ⟨i, h⟩).length := by
  rw [keyWord_free c k i hi, dite_eq_left h]

/-- The scaled form at a key. -/
def keyForm (J : Finset ℕ) (a : ℕ → ℝ) (P : ℝ) (k : RawChartKey c) : ℝ :=
  ∑ j ∈ J, a j * ((durOf c k j : ℝ) / F05.peelingTime P)

theorem keyForm_eq {J : Finset ℕ} (hJ : J ⊆ sweepSet c) (a : ℕ → ℝ) (P : ℝ) (k : RawChartKey c) :
    ∑ j ∈ J, a j * dS c (keyScales c P k) j = keyForm c J a P k :=
  Finset.sum_congr rfl fun j hj => by rw [dS_key (hJ hj)]

/-- Probability of windows of the form, uniformly in the scale. -/
def Thin (J : Finset ℕ) (a : ℕ → ℝ) (q : ℝ) (P : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ᶠ j in atTop,
    completedReferenceLaw c (P j) {k | |keyForm c J a (P j) k - q| < η} ≤ ENNReal.ofReal ε

theorem thin_free (hc : c.Separable) (P : ℕ → ℝ) (hP1 : ∀ j, 1 < P j) (hP : Tendsto P atTop atTop)
    {J : Finset ℕ} (hJ : J ⊆ sweepSet c) (a : ℕ → ℝ) (q : ℝ) {j₀ : ℕ} (hj : j₀ ∈ J) (ha : a j₀ ≠ 0)
    (hf : ¬ c.sweepRetained (sweepRank (reqs c) j₀)) : Thin c J a q P := by
  intro ε hε
  let i₀ : FreeSweep c := ⟨⟨_, rank_lt' c (hJ hj)⟩, hf⟩
  obtain ⟨ζ, hζ, h⟩ := nuisance_window c hc P hP1 hP i₀ (ε / 8) (by positivity)
  have ha' : 0 < |a j₀| := abs_pos.2 ha
  refine ⟨ζ * |a j₀| / 4, by positivity, ?_⟩
  filter_upwards [h, (P33.tendsto_peelingTime.comp hP).eventually_ge_atTop (2 / ζ)] with n h1 h2
  have hT := peelingTime_pos (hP1 n)
  set T := F05.peelingTime (P n)
  -- length of sweep j, from the blocks or from the free lengths
  let v (x : BlockAtoms c) (l : Lens c) (j : ℕ) : ℕ :=
    if h : ¬ c.sweepRetained (sweepRank (reqs c) j) ∧ sweepRank (reqs c) j < c.key.schema.sweeps then
      l ⟨_, h.2⟩ else (keyWord c (x, (0, 0, fun _ => [])) (sweepRank (reqs c) j)).length
  let E (x : BlockAtoms c) (l : Lens c) : Prop :=
    |∑ j ∈ J, a j * ((v x l j : ℝ) / T) - q| < ζ * |a j₀| / 4
  have hE : ∀ x l, ∑' m : ℕ, (if E x (Function.update l i₀.1 m) then (1 : ℝ≥0∞) else 0) ≤
      ENNReal.ofReal (ζ * T) := by
    intro x l
    refine (form_count J a hj ha T q (ζ * |a j₀| / 4) hT (by positivity)
      (fun m => v x (Function.update l i₀.1 m)) (fun m => ?_) (fun m j hj' hne _ => ?_)).trans ?_
    · simp only [v, dite_eq_left (show ¬ c.sweepRetained (sweepRank (reqs c) j₀) ∧
        sweepRank (reqs c) j₀ < c.key.schema.sweeps from ⟨hf, i₀.1.isLt⟩)]
      exact Function.update_self _ _ _
    · simp only [v]
      split_ifs with h3
      · have h4 : (⟨_, h3.2⟩ : Fin c.key.schema.sweeps) ≠ i₀.1 := fun h =>
          rank_ne c (hJ hj') (hJ hj) hne (congrArg Fin.val h)
        rw [Function.update_of_ne h4, Function.update_of_ne h4]
      · rfl
    · refine ENNReal.ofReal_le_ofReal ?_
      have h3 : 2 ≤ T * ζ := (div_le_iff₀ hζ).1 h2
      have h4 : 2 * (ζ * |a j₀| / 4) * T / |a j₀| = ζ * T / 2 := by field_simp; ring
      rw [h4]; linarith
  refine le_trans (le_of_eq (congrArg _ ?_)) ((h1 E hE).trans (le_of_eq (by congr 1; ring)))
  ext k
  have e : ∀ j ∈ J, durOf c k j = v k.1 (lens c k.2.2.2) j := by
    intro j hj'
    have hlt := rank_lt' c (hJ hj')
    by_cases h3 : c.sweepRetained (sweepRank (reqs c) j)
    · simp only [v, h3, not_true_eq_false, false_and, dite_false]
      exact congrArg List.length (word_retained c hc h3 k.1 k.2 _)
    · simp only [v, dite_eq_left (show ¬ c.sweepRetained (sweepRank (reqs c) j) ∧
        sweepRank (reqs c) j < c.key.schema.sweeps from ⟨h3, hlt⟩)]
      exact word_free c h3 hlt k
  have e' : keyForm c J a (P n) k = ∑ j ∈ J, a j * ((v k.1 (lens c k.2.2.2) j : ℝ) / T) :=
    Finset.sum_congr rfl fun j hj' => by rw [e j hj']
  change |keyForm c J a (P n) k - q| < _ ↔
    |∑ j ∈ J, a j * ((v k.1 (lens c k.2.2.2) j : ℝ) / T) - q| < _
  rw [e']

theorem thin_block (hc : c.Separable) (P : ℕ → ℝ) (hP1 : ∀ j, 1 < P j) (hP : Tendsto P atTop atTop)
    {J : Finset ℕ} (hJ : J ⊆ sweepSet c) (a : ℕ → ℝ) (q : ℝ) {j₀ : ℕ} (hj : j₀ ∈ J) (ha : a j₀ ≠ 0)
    (hr : ∀ j ∈ J, a j ≠ 0 → c.sweepRetained (sweepRank (reqs c) j)) : Thin c J a q P := by
  intro ε hε
  obtain ⟨b, hb⟩ := hr j₀ hj ha
  have hs₀ := List.idxOf_lt_length_iff.2 hb
  have ha' : 0 < |a j₀| := abs_pos.2 ha
  let ζ := ε * Real.exp (-1) / 2
  have hζ : 0 < ζ := by positivity
  refine ⟨ζ * |a j₀| / 4, by positivity, ?_⟩
  filter_upwards [(P33.tendsto_peelingTime.comp hP).eventually_ge_atTop (2 / ζ)] with n h2
  have hT := peelingTime_pos (hP1 n)
  set T := F05.peelingTime (P n)
  let n₀ : NuisanceStage c := (0, 0, fun _ => [])
  let S : Set (BlockAtoms c) := {x | |keyForm c J a (P n) (x, n₀) - q| < ζ * |a j₀| / 4}
  have e0 : {k : RawChartKey c | |keyForm c J a (P n) k - q| < ζ * |a j₀| / 4} = S ×ˢ univ := by
    ext k
    have e : keyForm c J a (P n) k = keyForm c J a (P n) (k.1, n₀) := by
      refine Finset.sum_congr rfl fun j hj' => ?_
      by_cases hz : a j = 0
      · rw [hz, zero_mul, zero_mul]
      · have := word_retained c hc (hr j hj' hz) k.1 k.2 n₀
        rw [show durOf c k j = durOf c (k.1, n₀) j from congrArg List.length this]
    rw [mem_prod]
    change |keyForm c J a (P n) k - q| < _ ↔ (|keyForm c J a (P n) (k.1, n₀) - q| < _) ∧ _
    rw [e]; simp
  have := fun b => blockLaw_probability c b (P n)
  have := P562.nuisanceKernel_markov c (P n)
  have e1 : completedReferenceLaw c (P n) (S ×ˢ univ) =
      Measure.pi (fun b => referenceBlockLaw c b (P n)) S := by
    rw [completedReferenceLaw, Measure.compProd_apply_prod (Set.to_countable _).measurableSet .univ]
    simp only [measure_univ, setLIntegral_one]
  rw [e0, e1]
  refine pi_slice (fun b => referenceBlockLaw c b (P n)) S b _ fun x => ?_
  -- lengths of block b are free, everything else is read from x
  let v (l : Fin (compiledLayout c b).sweeps.length → ℕ) (j : ℕ) : ℕ :=
    if h : (compiledLayout c b).sweeps.idxOf (sweepRank (reqs c) j) < (compiledLayout c b).sweeps.length
      then l ⟨_, h⟩ else durOf c (x, n₀) j
  let E (l : Fin (compiledLayout c b).sweeps.length → ℕ) : Prop :=
    |∑ j ∈ J, a j * ((v l j : ℝ) / T) - q| < ζ * |a j₀| / 4
  have hE : ∀ l, ∑' m : ℕ, (if E (Function.update l ⟨_, hs₀⟩ m) then (1 : ℝ≥0∞) else 0) ≤
      ENNReal.ofReal (ζ * T) := by
    intro l
    refine (form_count J a hj ha T q (ζ * |a j₀| / 4) hT (by positivity)
      (fun m => v (Function.update l ⟨_, hs₀⟩ m)) (fun m => ?_) (fun m j hj' hne _ => ?_)).trans ?_
    · simp only [v, dite_eq_left hs₀]
      exact Function.update_self _ _ _
    · simp only [v]
      split_ifs with h3
      · have h4 : (⟨_, h3⟩ : Fin (compiledLayout c b).sweeps.length) ≠ ⟨_, hs₀⟩ := fun h =>
          rank_ne c (hJ hj') (hJ hj) hne
            ((List.idxOf_inj (List.idxOf_lt_length_iff.1 h3)).1 (congrArg Fin.val h))
        rw [Function.update_of_ne h4, Function.update_of_ne h4]
      · rfl
    · refine ENNReal.ofReal_le_ofReal ?_
      have h3 : 2 ≤ T * ζ := (div_le_iff₀ hζ).1 h2
      have h4 : 2 * (ζ * |a j₀| / 4) * T / |a j₀| = ζ * T / 2 := by field_simp; ring
      rw [h4]; linarith
  have hsub : {z | Function.update x b z ∈ S} ⊆ {z | E z.1.1.1.1} := by
    intro z hz
    have e : ∀ j ∈ J, durOf c (Function.update x b z, n₀) j = v z.1.1.1.1 j := by
      intro j _
      set r := sweepRank (reqs c) j with hrdef
      by_cases h3 : r ∈ (compiledLayout c b).sweeps
      · have h4 := List.idxOf_lt_length_iff.2 h3
        simp only [v, ← hrdef, dite_eq_left h4]
        have h5 := keyWord_retained c hc (Function.update x b z, n₀) b _ h4
        rw [List.getElem_idxOf h4] at h5
        change (keyWord c _ r).length = _
        rw [h5, List.length_ofFn]
        simp only [Function.update_self]
      · have h4 : ¬ (compiledLayout c b).sweeps.idxOf r < (compiledLayout c b).sweeps.length :=
          fun h => h3 (List.idxOf_lt_length_iff.1 h)
        simp only [v, ← hrdef, dite_eq_right h4]
        change (keyWord c _ r).length = (keyWord c _ r).length
        by_cases h5 : c.sweepRetained r
        · obtain ⟨b', hb'⟩ := h5
          have hne : b' ≠ b := fun h => h3 (h ▸ hb')
          have h6 := List.idxOf_lt_length_iff.2 hb'
          have h7 := keyWord_retained c hc (Function.update x b z, n₀) b' _ h6
          have h8 := keyWord_retained c hc (x, n₀) b' _ h6
          rw [List.getElem_idxOf h6] at h7 h8
          rw [h7, h8, List.length_ofFn, List.length_ofFn]
          simp only [Function.update_of_ne hne]
        · rw [keyWord_free c _ r h5, keyWord_free c _ r h5]
    have e' : keyForm c J a (P n) (Function.update x b z, n₀) =
        ∑ j ∈ J, a j * ((v z.1.1.1.1 j : ℝ) / T) :=
      Finset.sum_congr rfl fun j hj' => by rw [e j hj']
    change |keyForm c J a (P n) (Function.update x b z, n₀) - q| < _ at hz
    rw [e'] at hz
    exact hz
  refine (measure_mono hsub).trans (block_window c b (P n) (hP1 n) ⟨_, hs₀⟩ E _ _ hE ?_)
  rw [← ENNReal.ofReal_mul hε.le]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by simp only [ζ]; ring))

/-- **Spread of the durations.** -/
theorem Gap2_of : CriticalFK.P1752.Gap2 := by
  intro c hc _ P hP1 hP J hJ a hne q R₀ hR
  have hthin : Thin c J a q P := by
    by_cases h : ∃ j ∈ J, a j ≠ 0 ∧ ¬ c.sweepRetained (sweepRank (reqs c) j)
    · obtain ⟨j, hj, h1, h2⟩ := h
      exact thin_free c hc P hP1 hP hJ a q hj h1 h2
    · push Not at h
      obtain ⟨j, hj, h1⟩ := hne
      exact thin_block c hc P hP1 hP hJ a q hj h1 h
  have := hR.2.1
  have hcont : Continuous fun s : ChartScales => ∑ j ∈ J, a j * dS c s j :=
    continuous_finsetSum _ fun j _ => continuous_const.mul (dS_continuous j)
  rw [← measureReal_eq_zero_iff]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) measureReal_nonneg
  rw [zero_add]
  by_contra hn
  obtain ⟨η, hη, h⟩ := hthin ε hε
  let O : Set ChartScales := {s | |∑ j ∈ J, a j * dS c s j - q| < η}
  have hO : IsOpen O := isOpen_lt (hcont.sub continuous_const).abs continuous_const
  have h1 : ε < R₀.real O := (not_le.1 hn).trans_le (measureReal_mono fun s hs => by
    change |∑ j ∈ J, a j * dS c s j - q| < η
    rw [show ∑ j ∈ J, a j * dS c s j = q from hs, sub_self, abs_zero]; exact hη)
  obtain ⟨n, h2, h3⟩ := ((P1402.open_mass hR hO h1).and h).exists
  refine absurd h2 (not_lt.2 ?_)
  rw [measureReal_def, Measure.map_apply (measurable_of_countable _) hO.measurableSet]
  refine ENNReal.toReal_le_of_le_ofReal hε.le (le_trans (measure_mono fun k hk => ?_) h3)
  change |∑ j ∈ J, a j * dS c (keyScales c (P n) k) j - q| < η at hk
  rwa [keyForm_eq c hJ] at hk

#print axioms Gap2_of

end CriticalFK.P1892
