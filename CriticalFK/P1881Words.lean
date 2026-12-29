import CriticalFK.P1881Limit
import CriticalFK.P1560Words
import CriticalFK.P873Small

/-! P1881: two large steps of one peeling word do not have almost the same size, uniformly over the splits which are not
pinched. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1881
open F14 S08 P1661
open P967 (routePath)

/-- Two different steps whose detached disks have perimeters at least κP, which differ by at most δP. -/
def Twins (κ δ P : ℝ) (w : List Step) : Prop :=
  ∃ (i i' : ℕ) (a a' : Step), i ≠ i' ∧ w[i]? = some a ∧ w[i']? = some a' ∧ κ * P ≤ a.child ∧ κ * P ≤ a'.child ∧
    |(a.child : ℝ) - a'.child| ≤ δ * P

theorem Twins.mono {κ δ δ' P : ℝ} (hP : 0 ≤ P) (h : δ ≤ δ') {w : List Step} (ht : Twins κ δ P w) : Twins κ δ' P w := by
  obtain ⟨i, i', a, a', h1, h2, h3, h4, h5, h6⟩ := ht
  exact ⟨i, i', a, a', h1, h2, h3, h4, h5, h6.trans (by gcongr)⟩

/-- Words are short in the units of the peeling time. -/
theorem long_small {P : ℕ → ℝ} (hl : Tendsto P atTop atTop) (K : ℝ) {η : ℝ≥0∞} (hη : 0 < η) (hfin : η ≠ ⊤) :
    ∃ T : ℝ≥0, 0 < T ∧ ∀ᶠ j in atTop, ∀ b : SideLengths, (b.perimeter : ℝ) ≤ K * P j →
      peelingSequenceLaw b {s | (T : ℝ) * F05.peelingTime (P j) < (S48.stopWord s).length} ≤ η := by
  have he : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hfin
  obtain ⟨C, hC, h2⟩ := P1062.Gap9_of
  let K' : ℝ := max K 1
  have hK' : 0 < K' := lt_max_of_lt_right one_pos
  let T : ℝ≥0 := Real.toNNReal (C * (4 * K') / η.toReal)
  have hT : (T : ℝ) = C * (4 * K') / η.toReal := Real.coe_toNNReal _ (by positivity)
  have hT0 : (0 : ℝ) < T := by rw [hT]; positivity
  refine ⟨T, by exact_mod_cast hT0, ?_⟩
  filter_upwards [hl.eventually (P1560.clock_le hK'), hl.eventually_ge_atTop 3] with j g2 g3 b hb
  have hPj : 0 < P j := by linarith
  have ht : 0 < F05.peelingTime (P j) := P163.clock_pos (by linarith)
  have hm : Measurable fun s : PeelingSequence => ((S48.stopWord s).length : ℝ≥0∞) := by
    have := P163.countable_step
    exact (Measurable.of_discrete (f := fun w : List Step => (w.length : ℝ≥0∞))).comp P488.measurable_stopWord
  have a1 := mul_meas_ge_le_lintegral₀ (μ := peelingSequenceLaw b) hm.aemeasurable
    (ENNReal.ofReal (T * F05.peelingTime (P j)))
  have a2 := g2 b.perimeter (by unfold SideLengths.perimeter; omega) (hb.trans (by gcongr; exact le_max_left _ _))
  have a3 := (a1.trans (h2 b)).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left a2 hC.le))
  have a4 : C * (4 * K' * F05.peelingTime (P j)) = T * F05.peelingTime (P j) * η.toReal := by
    rw [hT]; field_simp
  have a5 : 0 < T * F05.peelingTime (P j) := by positivity
  rw [a4, ENNReal.ofReal_mul a5.le, ENNReal.ofReal_toReal hfin] at a3
  have a6 := (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 a5).ne' ENNReal.ofReal_ne_top).1 a3
  refine (measure_mono fun s hs => ?_).trans a6
  change ENNReal.ofReal _ ≤ _
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (le_of_lt hs)

/-- The coordinate of a side. -/
def coordOf (s : Side) : Fin 2 := match s with | .left => 0 | .right => 1

/-- One step moves the coordinate of its side by its increment. -/
theorem step_inc {P : ℝ} (hP : 1 < P) {b : SideLengths} {w : List Step} (ha : ∀ i, ∃ c, runLengths b (w.take i) = some c)
    {i : ℕ} {a : Step} (hi : w[i]? = some a) : inc (routePath P (b,w)) (P163.clockMesh P) i (coordOf a.side) = a.increment / P := by
  obtain ⟨c, hc⟩ := ha i
  obtain ⟨c', hc'⟩ := ha (i + 1)
  have h4 : lengthStep c a = some c' := by
    rw [List.take_add_one, hi, Option.toList_some, P483.append_lengths, hc, Option.bind_some] at hc'
    simp only [runLengths] at hc'
    cases h5 : lengthStep c a with
    | none => simp [h5] at hc'
    | some e => simpa [h5] using hc'
  unfold inc
  rw [P1560.route_at hP, P1560.route_at hP, hc, hc', Option.getD_some, Option.getD_some]
  cases a with
  | bridge s j =>
    simp only [lengthStep] at h4
    split_ifs at h4 with h
    cases h4
    have e : ((c.get s - j - 2 : ℕ) : ℝ) = c.get s - j - 2 := by
      have : c.get s - j - 2 + (j + 2) = c.get s := by omega
      have : ((c.get s - j - 2 : ℕ) : ℝ) + (j + 2) = c.get s := by exact_mod_cast this
      linarith
    cases s <;> simp only [SideLengths.get, SideLengths.set, coordOf, Step.side, Step.increment] at e ⊢ <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, e] <;> push_cast <;> ring
  | face s runs =>
    simp only [lengthStep] at h4
    split_ifs at h4 with h
    cases h4
    have e : ((c.get s + runs.length - 2 : ℕ) : ℝ) = c.get s + runs.length - 2 := by
      have : c.get s + runs.length - 2 + 2 = c.get s + runs.length := by omega
      have : ((c.get s + runs.length - 2 : ℕ) : ℝ) + 2 = c.get s + runs.length := by exact_mod_cast this
      linarith
    cases s <;> simp only [SideLengths.get, SideLengths.set, coordOf, Step.side, Step.increment] at e ⊢ <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, e] <;> push_cast <;> ring

/-- Without an unbalanced ring the increment of a large step is almost its perimeter. -/
theorem inc_child {a : Step} {θ ε : ℝ} (hε : ε ≤ 1/2) (hε0 : 0 < ε) (hθ : 12 ≤ θ) (ha : θ ≤ a.child) {K : ℕ} (hK : (K : ℝ) ≤ θ)
    (ho : ¬ P909.Odd K ε a) : |(|(a.increment : ℝ)| - a.child)| ≤ ε * |(a.increment : ℝ)| + 4 ∧ θ / 2 ≤ |(a.increment : ℝ)| := by
  cases a with
  | bridge s j =>
    simp only [Step.child, Step.increment] at ha ⊢
    have h1 : |((-(j:ℤ) - 2 : ℤ) : ℝ)| = j + 2 := by
      push_cast
      rw [show (-(j:ℝ) - 2) = -(j + 2) by ring, abs_neg, abs_of_nonneg (by positivity)]
    rw [h1]
    refine ⟨?_, by linarith⟩
    rw [show (j:ℝ) + 2 - j = 2 by ring, abs_of_pos two_pos]
    have : 0 ≤ ε * ((j:ℝ) + 2) := by positivity
    linarith
  | face s runs =>
    simp only [Step.child, Step.increment] at ha ⊢
    have h2 : K ≤ runs.sum := by exact_mod_cast hK.trans ha
    have h3 : ¬ RingDiscrepancy runs ε := fun h => ho ⟨Or.inr h2, h⟩
    unfold RingDiscrepancy at h3
    push Not at h3
    have h5 : (0 : ℝ) < runs.length := by
      rcases runs with _ | ⟨r, l⟩
      · simp at ha; linarith
      · simp only [List.length_cons]; positivity
    have h4 := abs_le.1 (h3 runs.length le_rfl)
    rw [List.take_length, div_self h5.ne'] at h4
    have h6 : (runs.sum : ℝ) ≤ (1 + ε) * runs.length := by rw [← div_le_iff₀ h5]; linarith [h4.2]
    have h7 : (1 - ε) * runs.length ≤ (runs.sum : ℝ) := by rw [← le_div_iff₀ h5]; linarith [h4.1]
    have h8 : (1 + ε) * (runs.length : ℝ) ≤ 3/2 * runs.length := by gcongr; linarith
    have h9 : |(((runs.length : ℤ) - 2 : ℤ) : ℝ)| = runs.length - 2 := by
      push_cast
      exact abs_of_nonneg (by linarith)
    rw [h9]
    exact ⟨abs_le.2 ⟨by nlinarith, by nlinarith⟩, by linarith⟩

/-- One word: twins without unbalanced rings give a tie of the path. -/
theorem word_tie {κ δ P : ℝ} {T : ℝ≥0} (hP : 1 < P) (hκP : 12 ≤ κ * P) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (h8 : 8 / P ≤ δ / 2)
    (hm : (P163.clockMesh P : ℝ) ≤ δ)
    {b : SideLengths} {w : List Step} (ha : ∀ i, ∃ c, runLengths b (w.take i) = some c)
    (hT : (w.length : ℝ) ≤ T * F05.peelingTime P) {K : ℕ} (hK : (K : ℝ) ≤ κ * P)
    (ho : ∀ (i : ℕ) (a : Step), w[i]? = some a → ¬ P909.Odd K (δ/2) a) (h : Twins κ (δ/2) P w) :
    ∃ s s' : Fin 2, Tie (κ/2) T s s' δ (routePath P (b,w)) := by
  have hP0 : 0 < P := by linarith
  obtain ⟨i, i', a, a', h1, h2, h3, h4, h5, h6⟩ := h
  have time : ∀ (j : ℕ) (d : Step), w[j]? = some d → ((j + 1 : ℕ) : ℝ≥0) * P163.clockMesh P ≤ T := fun j d hj => by
    rw [← NNReal.coe_le_coe, P1694.mesh_real hP, div_le_iff₀ (P163.clock_pos hP)]
    refine le_trans ?_ hT
    exact_mod_cast (List.getElem?_eq_some_iff.1 hj).1
  obtain ⟨g1, g2⟩ := inc_child (by linarith) (by positivity) hκP h4 hK (ho i a h2)
  obtain ⟨g3, g4⟩ := inc_child (by linarith) (by positivity) hκP h5 hK (ho i' a' h3)
  refine ⟨coordOf a.side, coordOf a'.side, P163.clockMesh P, i, i', hm, h1, time i a h2, time i' a' h3, ?_⟩
  rw [step_inc hP ha h2, step_inc hP ha h3, abs_div, abs_div, abs_of_pos hP0]
  set A := |(a.increment : ℝ)|
  set A' := |(a'.increment : ℝ)|
  refine ⟨by rw [le_div_iff₀ hP0]; linarith, by rw [le_div_iff₀ hP0]; linarith, ?_⟩
  rw [← sub_div, abs_div, abs_of_pos hP0, div_le_iff₀ hP0]
  have h9 : 8 ≤ δ / 2 * P := by rwa [div_le_iff₀ hP0] at h8
  have e : δ * (1 + A / P + A' / P) * P = δ * P + δ * A + δ * A' := by field_simp
  have n1 : 0 ≤ δ * A := by positivity
  have n2 : 0 ≤ δ * A' := by positivity
  rw [e]
  rw [abs_le] at g1 g3 h6 ⊢
  constructor <;> linarith [g1.1, g1.2, g3.1, g3.2, h6.1, h6.2]

/-- Along a sequence of routes which converges to fine paths. -/
theorem twins_along {P : ℕ → ℝ} {b : ℕ → SideLengths} {K : ℝ} (hP : ∀ n, 1 < P n) (hl : Tendsto P atTop atTop)
    (hK : ∀ n, ((b n).perimeter : ℝ) ≤ K * P n) {ν : ProbabilityMeasure S12.SidePath}
    (hν : Tendsto (fun n => routeLaw (P n) (b n)) atTop (𝓝 ν)) (hF : OnFine ν) {κ : ℝ} (hκ : 0 < κ) {η : ℝ≥0∞} (hη : 0 < η)
    (hfin : η ≠ ⊤) : ∃ δ > 0, ∀ᶠ n in atTop, peelingSequenceLaw (b n) {s | Twins κ δ (P n) (S48.stopWord s)} ≤ η := by
  have hη3 : 0 < η / 3 := ENNReal.div_pos hη.ne' (by norm_num)
  have hη3' : η / 3 ≠ ⊤ := ENNReal.div_ne_top hfin (by norm_num)
  obtain ⟨T, -, h1⟩ := long_small hl K hη3 hη3'
  let G : ℕ → Set S12.SidePath := fun n => {w₀ | ∀ᶠ w in 𝓝 w₀, ∀ s s', ¬ Tie (κ/2) T s s' (1 / ((n:ℝ) + 1)) w}
  have hG : ∀ n, IsOpen (G n) := fun n => isOpen_setOfPred_eventually_nhds
  have hGm : Monotone G := fun n n' hn w₀ hw => by
    refine Eventually.mono hw fun w h s s' ht => h s s' (ht.mono ?_)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
  have hGu : ∀ w, Fine w → w ∈ ⋃ n, G n := fun w hw => by
    choose δ h2 h3 using fun s s' => ties_local hw (half_pos hκ) T s s'
    have h4 : ∀ s s', ∀ᶠ n : ℕ in atTop, 1 / ((n:ℝ) + 1) < δ s s' := fun s s' =>
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (h2 s s'))
    obtain ⟨n, hn⟩ := (eventually_all.2 fun s => eventually_all.2 (h4 s)).exists
    refine mem_iUnion.2 ⟨n, ?_⟩
    filter_upwards [eventually_all.2 fun s => eventually_all.2 (h3 s)] with y hy s s' ht using hy s s' (ht.mono (hn s s').le)
  have hone : (ν : Measure S12.SidePath) (⋃ n, G n) = 1 :=
    (measure_congr (eventuallyEqSet_univ.2 (hF _ (isOpen_iUnion hG) hGu))).trans measure_univ
  have hlim := tendsto_measure_iUnion_atTop (μ := (ν : Measure S12.SidePath)) hGm
  rw [hone] at hlim
  have h5 : 1 - η / 3 < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hη3.ne'
  obtain ⟨N, hN⟩ := (hlim.eventually (lt_mem_nhds h5)).exists
  have h6 := lt_of_lt_of_le hN (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hν (hG N))
  have h7 := eventually_lt_of_lt_liminf h6
  let δ : ℝ := 1 / ((N:ℝ) + 1)
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) N]
  obtain ⟨k₀, -, h8⟩ := P909.odd_small (δ := κ / 2) (ε := δ / 2) (by positivity) (by positivity) hη3
  refine ⟨δ / 2, by positivity, ?_⟩
  have hc := tendsto_nat_ceil_atTop (α := ℝ)
  have hmesh : Tendsto (fun n => (P163.clockMesh (P n) : ℝ)) atTop (𝓝 0) := by
    have h9 := (P873.peelingTime_atTop.comp hl).const_div_atTop 1
    refine h9.congr' ?_
    filter_upwards [hl.eventually_gt_atTop 1] with n hn
    simpa using (P1694.mesh_real hn 1).symm
  filter_upwards [h1, h7, (hc.comp hl).eventually_ge_atTop k₀, hl.eventually_ge_atTop (12 / κ), hl.eventually_ge_atTop 3,
    hl.eventually_ge_atTop (T * 5), hl.eventually_ge_atTop (16 / δ), hmesh.eventually (gt_mem_nhds hδ)] with j g1 g2 g3 g4 g5 g6 g7 g8
  have hPj : 0 < P j := by linarith
  let k := ⌈P j⌉₊
  have hk1 : P j ≤ k := Nat.le_ceil _
  have hk2 : (k : ℝ) < P j + 1 := Nat.ceil_lt_add_one hPj.le
  have g9 := h8 k g3 (b j)
  have g10 := g1 (b j) (hK j)
  have g11 : peelingSequenceLaw (b j) {s | route (P j) (b j) s ∉ G N} ≤ η / 3 := by
    have e1 : (peelingSequenceLaw (b j)).map (route (P j) (b j)) (G N)ᶜ = peelingSequenceLaw (b j) {s | route (P j) (b j) s ∉ G N} :=
      Measure.map_apply (measurable_route _ _) (hG N).measurableSet.compl
    have e2 : 1 - η / 3 < (routeLaw (P j) (b j) : Measure S12.SidePath) (G N) := g2
    rw [← e1]
    change (routeLaw (P j) (b j) : Measure S12.SidePath) (G N)ᶜ ≤ _
    rw [prob_compl_eq_one_sub (hG N).measurableSet]
    exact tsub_le_iff_left.2 (tsub_le_iff_right.1 e2.le)
  have hκP : 12 ≤ κ * P j := by rwa [div_le_iff₀ hκ, mul_comm] at g4
  calc _ ≤ peelingSequenceLaw (b j) (({s | route (P j) (b j) s ∉ G N} ∪
        {s | (T : ℝ) * F05.peelingTime (P j) < (S48.stopWord s).length}) ∪
        {s | ∃ i < k ^ 2, ∃ x, (S48.stopWord s)[i]? = some x ∧ P909.Odd ⌈κ / 2 * k⌉₊ (δ/2) x}) := by
        refine measure_mono_ae ?_
        filter_upwards [admissible_word (b j)] with s hs htw
        by_contra hcon
        simp only [mem_union, mem_ofPred_eq, not_or, not_not, not_lt] at hcon
        obtain ⟨⟨c1, c2⟩, c3⟩ := hcon
        obtain ⟨r, r', hr⟩ := word_tie (hP j) hκP hδ hδ1 (by
            rw [div_le_iff₀ hδ] at g7
            rw [div_le_iff₀ hPj]; linarith) g8.le hs c2 (K := ⌈κ / 2 * k⌉₊) (by
            have : (⌈κ / 2 * k⌉₊ : ℝ) < κ / 2 * k + 1 := Nat.ceil_lt_add_one (by positivity)
            nlinarith) (fun i a hi ho => by
            refine c3 ⟨i, ?_, a, hi, ho⟩
            have hil : i < (S48.stopWord s).length := (List.getElem?_eq_some_iff.1 hi).1
            have e1 : ((S48.stopWord s).length : ℝ) ≤ (k : ℝ) ^ 2 := by
              calc _ ≤ (T : ℝ) * F05.peelingTime (P j) := c2
                _ ≤ T * (5 * P j) := by gcongr; exact P966.peeling_le g5
                _ = T * 5 * P j := by ring
                _ ≤ k * k := by gcongr; exact g6.trans hk1
                _ = _ := by ring
            exact lt_of_lt_of_le hil (by exact_mod_cast e1)) htw
        exact (Eventually.self_of_nhds c1) r r' hr
    _ ≤ (η / 3 + η / 3) + η / 3 :=
        (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add g11 g10)) g9)
    _ = η := ENNReal.add_thirds η

/-- **No twins, uniformly.** -/
theorem twins_small (P : ℕ → ℝ) (hl : Tendsto P atTop atTop) (K : ℝ) (L : ℕ)
    {κ : ℝ} (hκ : 0 < κ) {η : ℝ≥0∞} (hη : 0 < η) : ∃ δ > 0, ∀ᶠ j in atTop, ∀ b : SideLengths,
      (b.perimeter : ℝ) ≤ K * P j → (∀ s, b.perimeter ≤ L * (b.get s + 1)) →
        peelingSequenceLaw b {s | Twins κ δ (P j) (S48.stopWord s)} ≤ η := by
  wlog hfin : η ≠ ⊤ generalizing η
  · obtain ⟨δ, h1, h2⟩ := this (η := 1) one_pos ENNReal.one_ne_top
    exact ⟨δ, h1, h2.mono fun j h b h1 h2 => (h b h1 h2).trans (by rw [not_not.1 hfin]; exact le_top)⟩
  by_contra hcon
  push Not at hcon
  have h1 : ∀ n : ℕ, ∃ j ≥ n, 1 < P j ∧ ∃ b : SideLengths, (b.perimeter : ℝ) ≤ K * P j ∧
      (∀ s, b.perimeter ≤ L * (b.get s + 1)) ∧
        η < peelingSequenceLaw b {s | Twins κ (1 / ((n:ℝ) + 1)) (P j) (S48.stopWord s)} := fun n => by
    obtain ⟨j, ⟨b, h2⟩, h3, h4⟩ := ((hcon (1 / ((n:ℝ) + 1)) (by positivity)).and_eventually
      ((eventually_ge_atTop n).and (hl.eventually_gt_atTop 1))).exists
    exact ⟨j, h3, h4, b, h2⟩
  choose j hj hP b hb hL hη' using h1
  have hj' : Tendsto j atTop atTop := tendsto_atTop_mono hj tendsto_id
  obtain ⟨ν, φ, hφ, h2, h3⟩ := subsequence_fine (P := P ∘ j) (b := b) hP (hl.comp hj') hb hL
  obtain ⟨δ, hδ, h4⟩ := twins_along (P := fun n => P (j (φ n))) (b := fun n => b (φ n)) (fun n => hP _)
    ((hl.comp hj').comp hφ.tendsto_atTop) (fun n => hb _) h2 h3 hκ hη hfin
  have h5 : Tendsto (fun n => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  obtain ⟨n, h6, h7⟩ := (h4.and (h5.eventually (gt_mem_nhds hδ))).exists
  refine absurd (h6.trans_lt (hη' (φ n))) (not_lt.2 (measure_mono fun s hs => ?_))
  exact Twins.mono (by linarith [hP (φ n)]) h7.le hs

end CriticalFK.P1881
