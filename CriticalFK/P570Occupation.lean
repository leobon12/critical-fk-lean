import CriticalFK.P570Basic
import CriticalFK.P02Exhaustion
import CriticalFK.P375

/-! Two facts on minimizing paths for (9.10), p.168: the time spent in one hole is at most the internal diameter of
the circle around it, and the time near the two finite marks is short with large probability. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P570

/-- The time in a hole: the path crosses the circle of radius b before its first and after its last visit. -/
theorem hole_time {O : Window} {d : P02.Distance O} {W : Set O} {p q : O} {L κ : ℝ} {γ : C(ℝ, O)}
    (hγ : S18.ArcGeodesic d W p q L γ) {z : ℂ} {a b : ℝ} (hab : a ≤ b)
    (hp : b ≤ dist p.1 z) (hq : b ≤ dist q.1 z) {V : Set O} (hV : V ⊆ W) (hκ : 0 ≤ κ)
    (hd : ∀ p q : O, dist p.1 z = b → dist q.1 z = b → P02.internalDistance d V p q ≤ ENNReal.ofReal κ) :
    volume {t | t ∈ Icc 0 L ∧ (γ t).1 ∈ Metric.ball z a} ≤ ENNReal.ofReal κ := by
  obtain ⟨hL, h0, h1, -, -, -, hgeo, -⟩ := hγ
  have hf : Continuous fun t => dist (γ t).1 z := by fun_prop
  have key : ∀ s ∈ {t | t ∈ Icc 0 L ∧ (γ t).1 ∈ Metric.ball z a},
      ∀ t ∈ {t | t ∈ Icc 0 L ∧ (γ t).1 ∈ Metric.ball z a}, s ≤ t → t - s ≤ κ := by
    rintro s ⟨hs, hsa⟩ t ⟨ht, hta⟩ hst
    obtain ⟨s', hs', hs1⟩ := intermediate_value_Icc' hs.1 hf.continuousOn
      ⟨((Metric.mem_ball.1 hsa).le.trans hab), by simpa only [h0] using hp⟩
    obtain ⟨t', ht', ht1⟩ := intermediate_value_Icc ht.2 hf.continuousOn
      ⟨((Metric.mem_ball.1 hta).le.trans hab), by simpa only [h1] using hq⟩
    have h := (P02.internalDistance_anti d hV (γ s') (γ t')).trans (hd _ _ hs1 ht1)
    rw [hgeo s' ⟨hs'.1, hs'.2.trans hs.2⟩ t' ⟨ht.1.trans ht'.1, ht'.2⟩, ENNReal.ofReal_le_ofReal_iff hκ] at h
    linarith [neg_abs_le (s' - t'), hs'.2, ht'.1]
  refine (Real.volume_le_diam _).trans (Metric.ediam_le fun s hs t ht => ?_)
  rw [edist_dist, Real.dist_eq]
  refine ENNReal.ofReal_le_ofReal (abs_le.2 ?_)
  rcases le_total s t with h | h
  · have := key s hs t ht h; constructor <;> linarith
  · have := key t ht s hs h; constructor <;> linarith

theorem arc_injOn {O : Window} {d : P02.Distance O} {W : Set O} {p q : O} {L : ℝ} {γ : C(ℝ, O)}
    (hγ : S18.ArcGeodesic d W p q L γ) : InjOn γ (Icc 0 L) := by
  intro s hs t ht hst
  have h := hγ.2.2.2.2.2.2.1 s hs t ht
  rw [hst, hγ.2.2.2.2.2.2.1 t ht t ht, sub_self, abs_zero, ENNReal.ofReal_zero] at h
  have := ENNReal.ofReal_eq_zero.1 h.symm
  linarith [abs_nonneg (s - t), abs_eq_zero.1 (le_antisymm this (abs_nonneg _))]

/-- Outside an event of at most half the mass, injective paths are near the two marks only for a short time. -/
theorem short_near {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] {O : Window}
    {γ : X → C(ℝ, O)} (hγ : Measurable[_, borel _] γ) {E : Set X} (hE : MeasurableSet E) {a b : ℝ}
    (hinj : ∀ᵐ ω ∂μ, ω ∈ E → InjOn (γ ω) (Icc a b)) {δ : ℝ} (hδ : 0 < δ) (hpos : 0 < μ E) :
    ∃ r : ℝ, 0 < r ∧ ∃ E' ⊆ E, MeasurableSet E' ∧ μ E / 2 ≤ μ E' ∧ ∀ ω ∈ E',
      volume {t | t ∈ Icc a b ∧ (γ ω t).1 ∈ Metric.ball 0 r ∪ Metric.ball 1 r} ≤ ENNReal.ofReal δ := by
  let R : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hR : ∀ n, 0 < R n := fun n => Nat.one_div_pos_of_nat
  have hRa : Antitone R := fun m n h => Nat.one_div_le_one_div h
  let B : ℕ → Set (X × ℝ) := fun n =>
    {z | z.1 ∈ E ∧ z.2 ∈ Icc a b ∧ (γ z.1 z.2).1 ∈ Metric.ball 0 (R n) ∪ Metric.ball 1 (R n)}
  let _ : MeasurableSpace C(ℝ, O) := borel _
  have : BorelSpace C(ℝ, O) := ⟨rfl⟩
  have hev : Measurable fun z : X × ℝ => (γ z.1 z.2).1 :=
    (continuous_subtype_val.comp (continuous_eval (F := C(ℝ, O)))).measurable.comp
      ((hγ.comp measurable_fst).prodMk measurable_snd)
  have hB : ∀ n, MeasurableSet (B n) := fun n =>
    (measurable_fst hE).inter ((measurable_snd measurableSet_Icc).inter
      (hev (Metric.isOpen_ball.union Metric.isOpen_ball).measurableSet))
  have hBa : Antitone B := fun m n h z hz => ⟨hz.1, hz.2.1,
    hz.2.2.imp (fun k => Metric.ball_subset_ball (hRa h) k) (fun k => Metric.ball_subset_ball (hRa h) k)⟩
  let ν := μ.prod (volume.restrict (Icc a b))
  have hlim := tendsto_measure_iInter_atTop (μ := ν) (fun n => (hB n).nullMeasurableSet) hBa
    ⟨0, measure_ne_top _ _⟩
  have hz : ν (⋂ n, B n) = 0 := by
    rw [Measure.measure_prod_null (MeasurableSet.iInter hB)]
    filter_upwards [hinj] with ω hω
    refine measure_mono_null (t := {t | ω ∈ E ∧ t ∈ Icc a b ∧ ((γ ω t).1 = 0 ∨ (γ ω t).1 = 1)}) ?_ ?_
    · intro t ht
      have ht' := mem_iInter.1 ht
      refine ⟨(ht' 0).1, (ht' 0).2.1, ?_⟩
      by_contra hcon
      push Not at hcon
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt
        (lt_min (dist_pos.2 hcon.1) (dist_pos.2 hcon.2))
      rcases (ht' n).2.2 with h | h
      · exact absurd (Metric.mem_ball.1 h) (not_lt.2 (hn.le.trans (min_le_left _ _)))
      · exact absurd (Metric.mem_ball.1 h) (not_lt.2 (hn.le.trans (min_le_right _ _)))
    · refine le_antisymm ((Measure.restrict_apply_le _ _).trans (le_of_eq ?_)) bot_le
      by_cases hω' : ω ∈ E
      swap
      · simp [hω']
      have hsub : ∀ c : ℂ, ({t | t ∈ Icc a b ∧ (γ ω t).1 = c}).Subsingleton := fun c s hs t ht =>
        hω hω' hs.1 ht.1 (Subtype.ext (hs.2.trans ht.2.symm))
      refine measure_mono_null (t := {t | t ∈ Icc a b ∧ (γ ω t).1 = 0} ∪ {t | t ∈ Icc a b ∧ (γ ω t).1 = 1})
        ?_ (measure_union_null ((hsub 0).measure_zero _) ((hsub 1).measure_zero _))
      rintro t ⟨-, h1, h2 | h2⟩
      exacts [.inl ⟨h1, h2⟩, .inr ⟨h1, h2⟩]
  rw [hz] at hlim
  have hpp : 0 < ENNReal.ofReal δ * (μ E / 2) :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.2 hδ).ne' (ENNReal.half_pos hpos.ne').ne'
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hpp)).exists
  let f : X → ℝ≥0∞ := fun ω => volume.restrict (Icc a b) (Prod.mk ω ⁻¹' B n)
  have hf : Measurable f := measurable_measure_prodMk_left (hB n)
  refine ⟨R n, hR n, E \ {ω | ENNReal.ofReal δ ≤ f ω}, sdiff_subset, hE.diff (hf measurableSet_Ici), ?_, ?_⟩
  · have h1 : ENNReal.ofReal δ * μ {ω | ENNReal.ofReal δ ≤ f ω} ≤ ENNReal.ofReal δ * (μ E / 2) :=
      (mul_meas_ge_le_lintegral hf _).trans ((Measure.prod_apply (hB n)).symm.le.trans hn.le)
    have h2 := (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hδ).ne' ENNReal.ofReal_ne_top).1 h1
    calc μ E / 2 = μ E - μ E / 2 := (ENNReal.sub_half (measure_ne_top μ E)).symm
      _ ≤ μ E - μ {ω | ENNReal.ofReal δ ≤ f ω} := tsub_le_tsub_left h2 _
      _ ≤ _ := le_measure_sdiff
  · rintro ω ⟨hω, hlt⟩
    have hlt' : f ω < ENNReal.ofReal δ := not_le.1 hlt
    refine le_trans ?_ hlt'.le
    show _ ≤ volume.restrict (Icc a b) (Prod.mk ω ⁻¹' B n)
    rw [Measure.restrict_apply (measurable_prodMk_left (hB n))]
    exact measure_mono fun t ht => ⟨⟨hω, ht.1, ht.2⟩, ht.1⟩

end CriticalFK.P570
