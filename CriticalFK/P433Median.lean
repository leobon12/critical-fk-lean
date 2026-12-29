import CriticalFK.P433Weak

/-! P433, part B: intervals and the median radius under weak convergence to a measure without atoms and with full support. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace CriticalFK.P433

/-- Half of the mass lies on `[-a,a]`. -/
def med (μ : Measure ℝ) : ℝ := sInf {a | 0 < a ∧ μ univ ≤ 2 * μ (Icc (-a) a)}

/-- No atoms, full support. -/
structure Dif (μ : Measure ℝ) : Prop where
  fin : IsFiniteMeasure μ
  atom : ∀ x, μ {x} = 0
  supp : ∀ O : Set ℝ, IsOpen O → O.Nonempty → 0 < μ O

variable {T : Type} {l : Filter T} {m : T → FiniteMeasure ℝ} {μ : FiniteMeasure ℝ}

theorem tendsto_univ (h : Tendsto m l (𝓝 μ)) : Tendsto (fun t => (m t : Measure ℝ) univ) l (𝓝 ((μ : Measure ℝ) univ)) := by
  have := (FiniteMeasure.continuous_mass.tendsto μ).comp h
  have := (ENNReal.continuous_coe.tendsto _).comp this
  simpa [Function.comp_def, FiniteMeasure.ennreal_mass] using this

/-- Sets with a boundary of measure zero. -/
theorem tendsto_null (h : Tendsto m l (𝓝 μ)) {S : Set ℝ} (hS : (μ : Measure ℝ) (frontier S) = 0) :
    Tendsto (fun t => (m t : Measure ℝ) S) l (𝓝 ((μ : Measure ℝ) S)) := by
  have up : ∀ S : Set ℝ, (μ : Measure ℝ) (frontier S) = 0 → ∀ c, (μ : Measure ℝ) S < c → ∀ᶠ t in l, (m t : Measure ℝ) (closure S) < c :=
    fun S hS c hc => by
      refine eventually_lt_of_limsup_lt (lt_of_le_of_lt (FiniteMeasure.limsup_measure_closed_le_of_tendsto h isClosed_closure) ?_)
      refine lt_of_le_of_lt ?_ hc
      calc (μ : Measure ℝ) (closure S) ≤ (μ : Measure ℝ) (S ∪ frontier S) := measure_mono fun x hx => by
            by_cases h1 : x ∈ S
            · exact Or.inl h1
            · exact Or.inr ⟨hx, fun h2 => h1 (interior_subset h2)⟩
        _ ≤ _ := (measure_union_le _ _).trans (by rw [hS, add_zero])
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => (up S hS a ha).mono fun t ht => (measure_mono subset_closure).trans_lt ht⟩
  have hc : (μ : Measure ℝ) (frontier Sᶜ) = 0 := by rwa [frontier_compl]
  have nm : NullMeasurableSet S (μ : Measure ℝ) := by
    refine NullMeasurableSet.congr (measurableSet_closure (s := S)).nullMeasurableSet ?_
    have e1 : (μ : Measure ℝ) (closure S \ S) = 0 :=
      measure_mono_null (show closure S \ S ⊆ frontier S from fun x hx => ⟨hx.1, fun h2 => hx.2 (interior_subset h2)⟩) hS
    have e2 : (μ : Measure ℝ) (S \ closure S) = 0 := by rw [sdiff_eq_bot_iff.2 subset_closure]; exact measure_empty
    exact ae_eq_set.2 ⟨e1, e2⟩
  have h1 : (μ : Measure ℝ) S + (μ : Measure ℝ) Sᶜ = (μ : Measure ℝ) univ := measure_add_measure_compl₀ nm
  have h2 : a + (μ : Measure ℝ) Sᶜ < (μ : Measure ℝ) univ := by
    rw [← h1]; exact ENNReal.add_lt_add_right (measure_ne_top _ _) ha
  obtain ⟨b, hb1, hb2⟩ := ENNReal.lt_iff_exists_add_pos_lt.1 h2
  have hb1' : (b : ℝ≥0∞) ≠ 0 := by exact_mod_cast hb1.ne'
  have h3 : (μ : Measure ℝ) Sᶜ < (μ : Measure ℝ) Sᶜ + b := ENNReal.lt_add_right (measure_ne_top _ _) hb1'
  filter_upwards [up _ hc _ h3, (tendsto_univ h).eventually (lt_mem_nhds hb2)] with t t1 t2
  by_contra hn
  have h4 : (m t : Measure ℝ) univ ≤ (m t : Measure ℝ) S + (m t : Measure ℝ) (closure Sᶜ) :=
    (measure_mono fun x _ => by
      by_cases h1 : x ∈ S
      · exact Or.inl h1
      · exact Or.inr (subset_closure h1)).trans (measure_union_le _ _)
  have h5 := h4.trans (add_le_add (not_lt.1 hn) t1.le)
  rw [← add_assoc] at h5
  exact absurd h5 (not_le.2 t2)

/-- Sets with a countable boundary. -/
theorem tendsto_set (hμ : ∀ x, (μ : Measure ℝ) {x} = 0) (h : Tendsto m l (𝓝 μ)) {S : Set ℝ} (hS : (frontier S).Countable) :
    Tendsto (fun t => (m t : Measure ℝ) S) l (𝓝 ((μ : Measure ℝ) S)) := by
  refine tendsto_null h ?_
  rw [← biUnion_of_singleton (frontier S)]
  exact (measure_biUnion_null_iff hS).2 fun x _ => hμ x

theorem icc_countable (a b : ℝ) : (frontier (Icc a b)).Countable := by
  rcases le_or_gt a b with h | h
  · rw [frontier_Icc h]; exact (Set.toFinite _).countable
  · rw [Icc_eq_empty (not_le.2 h), frontier_empty]; exact countable_empty

theorem Dif.icc_lt {μ : Measure ℝ} (h : Dif μ) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : μ (Icc (-a) a) < μ (Icc (-b) b) := by
  have := h.fin
  have h1 : 0 < μ (Ioo a b) := h.supp _ isOpen_Ioo (nonempty_Ioo.2 hab)
  calc μ (Icc (-a) a) < μ (Icc (-a) a) + μ (Ioo a b) := ENNReal.lt_add_right (measure_ne_top _ _) h1.ne'
    _ = μ (Icc (-a) a ∪ Ioo a b) := (measure_union (by
          rw [Set.disjoint_left]; rintro x ⟨-, h2⟩ ⟨h3, -⟩; linarith) measurableSet_Ioo).symm
    _ ≤ μ (Icc (-b) b) := measure_mono (union_subset (Icc_subset_Icc (by linarith) hab.le) fun x hx => ⟨by linarith [hx.1], hx.2.le⟩)

theorem bdd_med (μ : Measure ℝ) : BddBelow {a | 0 < a ∧ μ univ ≤ 2 * μ (Icc (-a) a)} := ⟨0, fun _ h => h.1.le⟩

theorem Dif.ne {μ : Measure ℝ} (h : Dif μ) : (μ univ).toReal ≠ 0 := by
  have := h.fin
  exact ENNReal.toReal_ne_zero.2 ⟨(h.supp _ isOpen_univ univ_nonempty).ne', measure_ne_top _ _⟩

theorem icc_mono (μ : Measure ℝ) {a b : ℝ} (hab : a ≤ b) : μ (Icc (-a) a) ≤ μ (Icc (-b) b) := measure_mono (Icc_subset_Icc (by linarith) hab)

theorem Dif.nonempty {μ : Measure ℝ} (h : Dif μ) : {a | 0 < a ∧ μ univ ≤ 2 * μ (Icc (-a) a)}.Nonempty := by
  have := h.fin
  have h0 : 0 < μ univ := h.supp _ isOpen_univ univ_nonempty
  have h1 : Tendsto (fun n : ℕ => μ (Icc (-(n : ℝ)) n)) atTop (𝓝 (μ (⋃ n : ℕ, Icc (-(n : ℝ)) n))) :=
    tendsto_measure_iUnion_atTop fun a b hab => Icc_subset_Icc (by simpa using hab) (by exact_mod_cast hab)
  have h2 : (⋃ n : ℕ, Icc (-(n : ℝ)) n) = univ := eq_univ_of_forall fun x => by
    obtain ⟨n, hn⟩ := exists_nat_ge |x|
    exact mem_iUnion.2 ⟨n, abs_le.1 hn⟩
  rw [h2] at h1
  have h3 : μ univ / 2 < μ univ := ENNReal.half_lt_self h0.ne' (measure_ne_top _ _)
  obtain ⟨n, h4, h5⟩ := ((h1.eventually (lt_mem_nhds h3)).and (eventually_gt_atTop 0)).exists
  refine ⟨n, by exact_mod_cast h5, ?_⟩
  rw [mul_comm]
  exact (ENNReal.div_le_iff (by norm_num) (by norm_num)).1 h4.le

theorem med_below {μ : Measure ℝ} {a : ℝ} (ha : 0 < a) (hm : a < med μ) : 2 * μ (Icc (-a) a) < μ univ := by
  by_contra hc
  exact absurd (csInf_le (bdd_med μ) ⟨ha, not_lt.1 hc⟩) (not_le.2 hm)

theorem Dif.above {μ : Measure ℝ} (h : Dif μ) {a : ℝ} (hm : med μ < a) : 0 < a ∧ μ univ < 2 * μ (Icc (-a) a) := by
  obtain ⟨b, ⟨h1, h2⟩, h3⟩ := (csInf_lt_iff (bdd_med μ) h.nonempty).1 hm
  exact ⟨h1.trans h3, h2.trans_lt (ENNReal.mul_lt_mul_right (by norm_num) (by norm_num) (h.icc_lt h1.le h3))⟩

theorem Dif.med_pos {μ : Measure ℝ} (h : Dif μ) : 0 < med μ := by
  have := h.fin
  have h0 : 0 < μ univ := h.supp _ isOpen_univ univ_nonempty
  have h1 : Tendsto (fun n : ℕ => μ (Icc (-(1 / ((n : ℝ) + 1))) (1 / ((n : ℝ) + 1)))) atTop
      (𝓝 (μ (⋂ n : ℕ, Icc (-(1 / ((n : ℝ) + 1))) (1 / ((n : ℝ) + 1))))) :=
    tendsto_measure_iInter_atTop (fun n => measurableSet_Icc.nullMeasurableSet)
      (fun a b hab => Icc_subset_Icc (neg_le_neg (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hab)))
        (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hab))) ⟨0, measure_ne_top _ _⟩
  have h2 : (⋂ n : ℕ, Icc (-(1 / ((n : ℝ) + 1))) (1 / ((n : ℝ) + 1))) ⊆ {0} := fun x hx => by
    have h3 : ∀ n : ℕ, |x| ≤ 1 / ((n : ℝ) + 1) := fun n => abs_le.2 (mem_iInter.1 hx n)
    exact abs_eq_zero.1 (le_antisymm (ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat h3) (abs_nonneg _))
  rw [measure_mono_null h2 (h.atom 0)] at h1
  have h4 : (0 : ℝ≥0∞) < μ univ / 2 := ENNReal.div_pos h0.ne' (by norm_num)
  obtain ⟨n, h5⟩ := (h1.eventually (gt_mem_nhds h4)).exists
  refine (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity).trans_le (le_csInf h.nonempty fun a ha => ?_)
  by_contra hc
  refine absurd ha.2 (not_le.2 ?_)
  calc 2 * μ (Icc (-a) a) ≤ 2 * μ (Icc (-(1 / ((n : ℝ) + 1))) (1 / ((n : ℝ) + 1))) := mul_le_mul_right (icc_mono μ (not_le.1 hc).le) _
    _ < 2 * (μ univ / 2) := ENNReal.mul_lt_mul_right (by norm_num) (by norm_num) h5
    _ = μ univ := ENNReal.mul_div_cancel (by norm_num) (by norm_num)

/-- **The median radius is continuous.** -/
theorem tendsto_med (hμ : Dif (μ : Measure ℝ)) (h : Tendsto m l (𝓝 μ)) :
    Tendsto (fun t => med (m t : Measure ℝ)) l (𝓝 (med (μ : Measure ℝ))) := by
  have hI : ∀ a : ℝ, Tendsto (fun t => 2 * (m t : Measure ℝ) (Icc (-a) a)) l (𝓝 (2 * (μ : Measure ℝ) (Icc (-a) a))) := fun a =>
    ENNReal.Tendsto.const_mul (tendsto_set hμ.atom h (icc_countable _ _)) (Or.inr (by norm_num))
  have hU := tendsto_univ h
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨b, hb1, hb2⟩ := exists_between (max_lt ha hμ.med_pos)
    have hb0 : 0 < b := (le_max_right _ _).trans_lt hb1
    obtain ⟨c, hc1, hc2⟩ := exists_between hb2
    obtain ⟨d, hd1, hd2⟩ := exists_between (hμ.above (a := med (μ : Measure ℝ) + 1) (by linarith)).2
    filter_upwards [((hI c).prodMk_nhds hU).eventually (isOpen_lt continuous_fst continuous_snd |>.mem_nhds (med_below (hb0.trans hc1) hc2)),
      (hU.prodMk_nhds (hI (med (μ : Measure ℝ) + 1))).eventually
        (isOpen_lt continuous_fst continuous_snd |>.mem_nhds (hμ.above (a := med (μ : Measure ℝ) + 1) (by linarith)).2)] with t h1 h2
    refine ((le_max_left _ _).trans_lt hb1).trans (hc1.trans_le (le_csInf ⟨_, (hμ.above (a := med (μ : Measure ℝ) + 1) (by linarith)).1, h2.le⟩
      fun x hx => ?_))
    by_contra hx'
    have h3 : 2 * (m t : Measure ℝ) (Icc (-x) x) ≤ 2 * (m t : Measure ℝ) (Icc (-c) c) := mul_le_mul_right (icc_mono _ (not_le.1 hx').le) _
    exact absurd (hx.2.trans h3) (not_le.2 h1)
  · obtain ⟨b, hb1, hb2⟩ := exists_between ha
    obtain ⟨h1, h2⟩ := hμ.above hb1
    filter_upwards [(hU.prodMk_nhds (hI b)).eventually (isOpen_lt continuous_fst continuous_snd |>.mem_nhds h2)] with t h3
    exact (csInf_le (bdd_med _) ⟨h1, h3.le⟩).trans_lt hb2

end CriticalFK.P433
