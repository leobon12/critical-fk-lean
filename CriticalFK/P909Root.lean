import CriticalFK.P909Ring
import CriticalFK.P910Branch
import CriticalFK.P656Callers
import CriticalFK.P487Events
import CriticalFK.P657Root

/-! P909: unbalanced rings at the root of the finite fan, uniformly in the window (the word given the split does not see the window). -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P909
open S48 P658 P910

/-- An unbalanced ring of relative size `δ` within the first `p ^ 2` steps, for a disk of perimeter `p ≥ K`. -/
def oddLook (K : ℕ) (δ ε : ℝ) : Set Look :=
  {l | K ≤ l.1.1 ∧ ∃ i < l.1.1 ^ 2, ∃ x, l.2.2.2[i]? = some x ∧ Odd ⌈δ * l.1.1⌉₊ ε x}

/-- The law of the word, for one window which is allowed. -/
theorem word_bound {k : ℕ} {w : Window} (h : WordGivenNumbers k w) (hm : Measurable fun x : FanInput => ((rootRecord w x).1, (rootRecord w x).2.1))
    (W : Set (List F14.Step)) {η : ℝ≥0∞} (hW : ∀ b, S08.peelingSequenceLaw b {s | stopWord s ∈ W} ≤ η) :
    fanLaw k {x | (rootRecord w x).2.1 ∈ W} ≤ η := by
  have := P163.countable_step
  have := P163.countable_lengths
  have h1 (b : S08.SideLengths) (l : List F14.Step) : fanLaw k {x | (rootRecord w x).1 = b ∧ (rootRecord w x).2.1 = l} =
      fanLaw k {x | (rootRecord w x).1 = b} * S08.peelingSequenceLaw b {s | stopWord s = l} := by
    simpa using h.2 univ b l .univ
  have hb (b) : MeasurableSet {x | (rootRecord w x).1 = b} := hm.fst (measurableSet_singleton b)
  have hl (b) (l) : MeasurableSet {x | (rootRecord w x).1 = b ∧ (rootRecord w x).2.1 = l} :=
    (hm.fst (measurableSet_singleton b)).inter (hm.snd (measurableSet_singleton l))
  have h2 (b : S08.SideLengths) : fanLaw k {x | (rootRecord w x).1 = b ∧ (rootRecord w x).2.1 ∈ W} ≤ fanLaw k {x | (rootRecord w x).1 = b} * η := by
    have e : {x | (rootRecord w x).1 = b ∧ (rootRecord w x).2.1 ∈ W} = ⋃ l : W, {x | (rootRecord w x).1 = b ∧ (rootRecord w x).2.1 = l} := by
      ext x; simp
    have e' : {s : S08.PeelingSequence | stopWord s ∈ W} = ⋃ l : W, {s | stopWord s = l} := by ext x; simp
    rw [e]
    refine (measure_iUnion_le _).trans ?_
    simp_rw [h1]
    rw [ENNReal.tsum_mul_left, ← measure_iUnion, ← e']
    · exact mul_le_mul_right (hW b) _
    · intro l l' hll
      exact Set.disjoint_left.2 fun s h2 h3 => hll (Subtype.ext (h2.symm.trans h3))
    · exact fun l => P488.measurable_stopWord (measurableSet_singleton _)
  calc _ ≤ fanLaw k (⋃ b, {x | (rootRecord w x).1 = b ∧ (rootRecord w x).2.1 ∈ W}) := measure_mono fun x hx => mem_iUnion.2 ⟨_, rfl, hx⟩
    _ ≤ ∑' b, fanLaw k {x | (rootRecord w x).1 = b} * η := (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum h2)
    _ = fanLaw k (⋃ b, {x | (rootRecord w x).1 = b}) * η := by
        rw [ENNReal.tsum_mul_right, measure_iUnion _ hb]
        exact fun b b' hbb => Set.disjoint_left.2 fun s h2 h3 => hbb (h2.symm.trans h3)
    _ ≤ _ := mul_le_of_le_one_left zero_le prob_le_one

/-- One perimeter. -/
theorem odd_small {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) {η : ℝ≥0∞} (hη : 0 < η) : ∃ K : ℕ, 2 ≤ K ∧ ∀ k ≥ K, ∀ b,
    S08.peelingSequenceLaw b {s | ∃ i < k ^ 2, ∃ x, (stopWord s)[i]? = some x ∧ Odd ⌈δ * k⌉₊ ε x} ≤ η := by
  obtain ⟨ρ, h1, h2⟩ := step_small hε
  have h3 : Tendsto (fun k : ℕ => ⌈δ * (k : ℝ)⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hδ)
  have h4 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (1 / δ ^ 2)) (h1.comp h3) (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at h4
  obtain ⟨K, hK⟩ := eventually_atTop.1 ((h4.eventually_le_const hη).and ((h3.eventually_ge_atTop 65536).and (eventually_ge_atTop 2)))
  refine ⟨K, (hK K le_rfl).2.2, fun k hk b => ?_⟩
  obtain ⟨a1, a2, a3⟩ := hK k hk
  refine (early_odd (h2 _ a2) b (k ^ 2)).trans (le_trans ?_ a1)
  simp only [Function.comp_apply]
  rw [← mul_assoc]
  refine mul_le_mul_left ?_ _
  set K' := ⌈δ * (k : ℝ)⌉₊
  have h5 : δ * k ≤ K' := Nat.le_ceil _
  have h6 : (1 : ℝ) ≤ K' := by exact_mod_cast (by omega : 1 ≤ K')
  have e1 : ((k ^ 2 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((k : ℝ) ^ 2) := by
    rw [← ENNReal.ofReal_natCast]; push_cast; rfl
  have e2 : (K' : ℝ≥0∞) ^ 4 = ENNReal.ofReal ((K' : ℝ) ^ 4) := by
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]
  rw [e1, e2, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  calc (k : ℝ) ^ 2 * δ ^ 2 = (δ * k) ^ 2 := by ring
    _ ≤ (K' : ℝ) ^ 2 := by gcongr
    _ ≤ (K' : ℝ) ^ 4 := pow_le_pow_right₀ h6 (by norm_num)

/-- A caller with a target has an allowed window (after cutting it at the perimeter). -/
theorem target_window {x : FanInput} {J : I01.JoinedDisk x.1.1 x.1.2} {w : Window} (hJ : ((startCaller J x.2 w).target (seeded J x.2)).isSome) :
    2 ≤ x.1.1 ∧ ∀ p, w = some p → p.1 < min p.2 x.1.1 ∧ 2 ≤ p.2 := by
  have hv := P656.fan_valid x.1 J x.2 w [] rfl
  have h2 := P656.target_perimeter hv hJ
  have hfill : (startCaller J x.2 w).disk.filling = x.1 := root_filling (J := J) rfl
  rw [hfill] at h2
  refine ⟨h2, ?_⟩
  rintro ⟨p1, p2⟩ rfl
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hJ
  obtain ⟨h3, h4⟩ := P656.target_spec ht
  have h3' : t ∈ (J.interior.boundary.take p2).drop p1 := h3
  have h4' : t ≠ J.interior.boundary[0]?.getD 0 := h4
  have hlen : J.interior.boundary.length = x.1.1 := P656.boundary_length _
  obtain ⟨n, hn, he⟩ := List.getElem_of_mem h3'
  rw [List.length_drop, List.length_take, hlen] at hn
  refine ⟨by change p1 < min p2 x.1.1; omega, ?_⟩
  change 2 ≤ p2
  by_contra h5
  have h6 : p1 + n = 0 := by omega
  rw [List.getElem_drop, List.getElem_take] at he
  refine h4' ?_
  rw [← he, List.getElem?_eq_getElem (by rw [hlen]; omega), Option.getD_some]
  simp only [h6]

/-- **Root bound**, for all perimeters and all windows. -/
theorem root_odd (hB : FanBranch) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ K, ∀ k w, fanLaw k (hit w [] 0 (oddLook K δ ε)) ≤ η := by
  obtain ⟨win, hwin⟩ := hB
  obtain ⟨K, hK2, hK⟩ := odd_small hδ hε hη
  refine ⟨K, fun k w => ?_⟩
  -- windows which are allowed
  have good (w : Window) (hk : K ≤ k) (hw : ∀ p, w = some p → p.1 < p.2 ∧ p.2 ≤ k ∧ 2 ≤ p.2) :
      fanLaw k (hit w [] 0 (oddLook K δ ε)) ≤ η := by
    have h1 := word_bound (hwin k (hK2.trans hk) w hw).1 ((P800.rootRecord_measurable w).fst.prodMk (P800.rootRecord_measurable w).snd.fst)
      {l | ∃ i < k ^ 2, ∃ x, l[i]? = some x ∧ Odd ⌈δ * k⌉₊ ε x} (hK k hk)
    refine (measure_mono_ae ?_).trans h1
    filter_upwards [fanLaw_perimeter k] with x hx hh
    obtain ⟨J, hJ, c, hc, -, -, i, hi, s, hs, ho⟩ := hh
    have hf : (look (seeded J x.2) c).1.1 = k := (congrArg Sigma.fst (root_filling hc)).trans hx
    rw [hf] at hi ho
    have hc' : startCaller J x.2 w = c := Option.some.inj hc
    refine ⟨i, hi, s, ?_, ho⟩
    simp only [rootRecord, hJ, hc']
    exact hs
  by_cases hk : K ≤ k
  swap
  · refine (le_of_eq (measure_mono_null ?_ (ae_iff.1 (fanLaw_perimeter k)))).trans zero_le
    rintro x ⟨J, hJ, c, hc, -, h1, -⟩ hx
    have h2 : c.disk.filling = x.1 := root_filling hc
    have h3 : K ≤ c.disk.filling.1 := h1
    rw [h2] at h3
    exact hk (hx ▸ h3)
  -- a word which is not empty needs a target
  have tgt {x : FanInput} {w : Window} (hx : x ∈ hit w [] 0 (oddLook K δ ε)) :
      ∃ J : I01.JoinedDisk x.1.1 x.1.2, ((startCaller J x.2 w).target (seeded J x.2)).isSome := by
    obtain ⟨J, -, c, hc, -, -, i, -, s, hs, -⟩ := hx
    obtain rfl : startCaller J x.2 w = c := Option.some.inj hc
    refine ⟨J, ?_⟩
    by_contra hn
    have h1 : callerSteps (seeded J x.2) (startCaller J x.2 w) = [] := by
      unfold callerSteps; rw [trace_nil (Option.not_isSome_iff_eq_none.1 hn)]; rfl
    have h2 : (callerSteps (seeded J x.2) (startCaller J x.2 w))[i]? = some s := hs
    rw [h1] at h2; simp at h2
  cases w with
  | none => exact good none hk (by simp)
  | some p =>
    obtain ⟨p1, p2⟩ := p
    by_cases hp : p1 < min p2 k ∧ 2 ≤ p2
    · refine (measure_mono_ae ?_).trans (good (some (p1, min p2 k)) hk ?_)
      · filter_upwards [fanLaw_perimeter k] with x hx hh
        refine hit_window (fun J => ?_) (hh : x ∈ hit (some (p1, p2)) [] 0 (oddLook K δ ε))
        have hlen : J.interior.boundary.length = k := (P656.boundary_length _).trans hx
        have : J.interior.boundary.take p2 = J.interior.boundary.take (min p2 k) := by
          rw [← hlen, List.take_eq_take_min]
        simp only [startCaller, this]
      · intro p hp'
        obtain rfl := Option.some.inj hp'
        exact ⟨hp.1, min_le_right _ _, le_min hp.2 (hK2.trans hk)⟩
    · refine (le_of_eq (measure_mono_null ?_ (ae_iff.1 (fanLaw_perimeter k)))).trans zero_le
      intro x hx (he : x.1.1 = k)
      obtain ⟨J, hJ⟩ := tgt hx
      exact hp (he ▸ (target_window hJ).2 (p1, p2) rfl)

/-- Macroscopic pinches at perimeters `≥ K`. -/
def pinchLook (K : ℕ) (η : ℝ) : Set Look := {l | K ≤ l.1.1 ∧ l.1 ∈ P487.pinched η}

theorem root_pinch {ε : ℝ} (hε : 0 < ε) {η : ℝ≥0∞} (hη : 0 < η) : ∃ K, ∀ k w, fanLaw k (hit w [] 0 (pinchLook K ε)) ≤ η := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 (P487.crit_small one_pos hε hη)
  refine ⟨K, fun k w => ?_⟩
  by_cases hk : K ≤ k
  · have h1 : fanLaw k {x | x.1 ∈ P487.pinched ε} ≤ η := by
      have h2 := hK k hk k (by simp)
      have : fanLaw k {x | x.1 ∈ P487.pinched ε} = P480.crit k (P487.pinched ε) := by
        have e : {x : FanInput | x.1 ∈ P487.pinched ε} = P487.pinched ε ×ˢ univ := by ext x; simp
        have : IsProbabilityMeasure I01.seedsLaw := P657.seeds_probability
        rw [e]
        change ((P480.crit k).prod I01.seedsLaw) _ = _
        rw [Measure.prod_prod, measure_univ, mul_one]
      rwa [this]
    refine (measure_mono ?_).trans h1
    rintro x ⟨J, hJ, c, hc, -, -, h3⟩
    have h2 : c.disk.filling = x.1 := root_filling hc
    have h3' : c.disk.filling ∈ P487.pinched ε := h3
    rwa [h2] at h3'
  · refine (le_of_eq (measure_mono_null ?_ (ae_iff.1 (fanLaw_perimeter k)))).trans zero_le
    rintro x ⟨J, hJ, c, hc, -, h1, -⟩ hx
    have h2 : c.disk.filling = x.1 := root_filling hc
    have h3 : K ≤ c.disk.filling.1 := h1
    rw [h2] at h3
    exact hk (hx ▸ h3)

end CriticalFK.P909
#print axioms CriticalFK.P909.root_pinch
#print axioms CriticalFK.P909.root_odd
