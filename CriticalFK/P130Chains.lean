import CriticalFK.P130Geom
import CriticalFK.P120Paths
import CriticalFK.P126Paths
import CriticalFK.S06DefsLocal

/-! P130: two boundary sides of the strip are joined inside a fixed box. The cost has a bound which can be
read from countably many values of the distance. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.P130
open CriticalFK.S06 CriticalFK.P120

/-- The box around the middle segment. -/
def box : Set ℂ := Icc (-1 : ℝ) 1 ×ℂ Icc (1 / 2 : ℝ) (Real.pi - 1 / 2)

theorem box_compact : IsCompact box := isCompact_Icc.reProdIm isCompact_Icc

theorem box_strip : box ⊆ points quantumStrip := fun z hz => by
  have h := (Complex.mem_reProdIm.1 hz).2
  exact mem_strip.2 ⟨by linarith [h.1], by linarith [h.2]⟩

theorem exists_edge : ∃ t : Set ℂ, t.Countable ∧ t ⊆ frontier box ∧ frontier box ⊆ closure t :=
  TopologicalSpace.exists_countable_dense_subset _

/-- A countable dense part of the boundary of the box. -/
def edge : Set ℂ := exists_edge.choose

/-- Points of the middle segment. -/
def nd (m j : ℕ) : ℂ := ⟨0, 1 + (j : ℝ) / ((m : ℝ) + 1) * (Real.pi - 2)⟩

/-- The gap. -/
def gp (m : ℕ) : ℝ≥0∞ := ((m + 1 : ℕ) : ℝ≥0∞)⁻¹

/-- The countable condition. -/
def Fine (D : ℂ → ℂ → ℝ≥0∞) (m : ℕ) : Prop :=
  ∀ j ∈ Finset.range (m + 1), D (nd m j) (nd m (j + 1)) ≤ 1 ∧
    ∀ y ∈ edge, D (nd m j) (nd m (j + 1)) + gp m ≤ D (nd m j) y

theorem gp_pos (m : ℕ) : 0 < gp m := ENNReal.inv_pos.2 (ENNReal.natCast_ne_top _)
theorem gp_le (m : ℕ) : gp m ≤ 1 := by
  unfold gp; rw [ENNReal.inv_le_one]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)

theorem nd_im {m j : ℕ} (hj : j ≤ m + 1) : (nd m j).im ∈ Icc (1 : ℝ) (Real.pi - 1) := by
  have hp := Real.pi_gt_three
  have h1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h2 : (j : ℝ) / ((m : ℝ) + 1) ≤ 1 := by rw [div_le_one h1]; exact_mod_cast hj
  have h3 : (0 : ℝ) ≤ (j : ℝ) / ((m : ℝ) + 1) := by positivity
  constructor <;> simp only [nd] <;> nlinarith

theorem seg_interior {z : ℂ} (h0 : z.re = 0) (h : z.im ∈ Icc (1 : ℝ) (Real.pi - 1)) : z ∈ interior box := by
  rw [box, Complex.interior_reProdIm, interior_Icc, interior_Icc, Complex.mem_reProdIm, h0]
  exact ⟨⟨by norm_num, by norm_num⟩, ⟨by linarith [h.1], by linarith [h.2]⟩⟩

theorem nd_zero (m : ℕ) : nd m 0 = mid 0 false := by simp [nd, mid]
theorem nd_last (m : ℕ) : nd m (m + 1) = mid 0 true := by
  have h : ((m : ℝ) + 1) ≠ 0 := by positivity
  apply Complex.ext
  · simp [nd, mid]
  · simp only [nd, mid]; push_cast; rw [div_self h]; simp; ring

variable {D : ℂ → ℂ → ℝ≥0∞}

theorem piece (hD : InteriorMetric (points quantumStrip) D) {a b : ℂ} {η : ℝ≥0∞} (hη : 0 < η) (h1 : η ≤ 1)
    (ha : a ∈ interior box) (hb : b ∈ box) (h : D a b ≤ 1) (hF : ∀ y ∈ edge, D a b + η ≤ D a y) :
    Conn D box a b 2 := by
  have ha' := box_strip (interior_subset ha)
  have hlt : D a b < D a b + η := ENNReal.lt_add_right (h.trans_lt ENNReal.one_lt_top).ne hη.ne'
  have hx := hlt
  rw [hD.2.2.2.2.2.2 a ha' b (box_strip hb)] at hx
  conv_rhs at hx => rw [← hD.2.2.2.2.2.2 a ha' b (box_strip hb)]
  simp only [iInf_lt_iff] at hx
  obtain ⟨p, h0, h2, h3⟩ := hx
  obtain ⟨-, hQ, hQ'⟩ := exists_edge.choose_spec
  have hfr : ∀ y ∈ frontier box, D a b + η ≤ D a y := by
    intro y hy
    have hyb : y ∈ box := box_compact.isClosed.frontier_subset hy
    have hc : ContinuousWithinAt (D a) edge y := by
      have h4 := hD.2.2.2.2.1 (a, y) ⟨ha', box_strip hyb⟩
      refine ContinuousWithinAt.comp (f := fun y => (a, y)) (t := points quantumStrip ×ˢ points quantumStrip) h4
        (by fun_prop) fun z hz => ⟨ha', box_strip (box_compact.isClosed.frontier_subset (hQ hz))⟩
    exact isClosed_Ici.closure_subset (hc.mem_closure (hQ' hy) fun z hz => hF z hz)
  have hT : IsPreconnected (p.1 '' Icc (0 : ℝ) 1) := isPreconnected_Icc.image _ p.1.continuous.continuousOn
  have hin : p.1 '' Icc (0 : ℝ) 1 ⊆ interior box := by
    refine hT.subset_left_of_subset_union isOpen_interior box_compact.isClosed.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) ?_ ⟨a, ⟨0, by simp, h0⟩, ha⟩
    rintro _ ⟨t, ht, rfl⟩
    by_contra hn
    simp only [mem_union, mem_compl_iff, not_or, not_not] at hn
    have h5 := hfr (p.1 t) (by rw [box_compact.isClosed.frontier_eq]; exact ⟨hn.2, hn.1⟩)
    have h6 := conn_sub (semiMetric_of_interior hD) p (s := 0) (t := t) (by simp) ht
    obtain ⟨q, q0, q1, hq⟩ := h6
    have h7 := P126.le_length D q.1 zero_le_one
    rw [q0, q1, h0] at h7
    exact absurd (h5.trans (h7.trans hq)) (not_le.2 h3)
  refine ⟨⟨p.1, fun t ht => interior_subset (hin ⟨t, ht, rfl⟩)⟩, h0, h2, h3.le.trans ?_⟩
  calc D a b + η ≤ 1 + 1 := add_le_add h h1
    _ = 2 := one_add_one_eq_two

theorem semi_box (hD : InteriorMetric (points quantumStrip) D) : SemiMetric box D := by
  have h := semiMetric_of_interior hD
  exact ⟨fun x hx => h.1 x (box_strip hx), fun x hx y hy => h.2.1 x (box_strip hx) y (box_strip hy),
    fun x hx y hy z hz => h.2.2 x (box_strip hx) y (box_strip hy) z (box_strip hz)⟩

/-- The two sides are joined inside the box. -/
theorem fine_conn (hD : InteriorMetric (points quantumStrip) D) {m : ℕ} (h : Fine D m) :
    Conn D box (mid 0 false) (mid 0 true) (2 * ((m + 1 : ℕ) : ℝ≥0∞)) := by
  have hI : ∀ j ≤ m + 1, nd m j ∈ interior box := fun j hj => seg_interior rfl (nd_im hj)
  have key : ∀ j ≤ m + 1, Conn D box (nd m 0) (nd m j) (2 * (j : ℝ≥0∞)) := by
    intro j
    induction j with
    | zero =>
      intro _
      have h0 := interior_subset (hI 0 (Nat.zero_le _))
      refine ⟨⟨ContinuousMap.const _ (nd m 0), fun _ _ => h0⟩, rfl, rfl, ?_⟩
      refine iSup_le fun n => iSup_le fun t => iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => ?_
      simp [(semi_box hD).1 _ h0]
    | succ j ih =>
      intro hj
      have h1 := h j (Finset.mem_range.2 hj)
      have h2 := (ih (by omega)).trans (semi_box hD)
        (piece hD (gp_pos m) (gp_le m) (hI j (by omega)) (interior_subset (hI (j + 1) hj)) h1.1 h1.2)
      refine h2.mono (le_of_eq ?_)
      push_cast; ring
  have := key (m + 1) le_rfl
  rwa [nd_zero, nd_last] at this

/-- The countable condition holds for every fine subdivision. -/
theorem fine_eventually (hD : InteriorMetric (points quantumStrip) D) : ∀ᶠ m in atTop, Fine D m := by
  set S : Set ℂ := (fun t : ℝ => (⟨0, t⟩ : ℂ)) '' Icc 1 (Real.pi - 1) with hS
  have hSi : S ⊆ interior box := by rintro _ ⟨t, ht, rfl⟩; exact seg_interior rfl ht
  have hsc : Continuous fun t : ℝ => (⟨0, t⟩ : ℂ) := by
    have : (fun t : ℝ => (⟨0, t⟩ : ℂ)) = fun t : ℝ => (t : ℂ) * Complex.I := by
      funext t; apply Complex.ext <;> simp
    rw [this]; fun_prop
  have hSc : IsCompact S := isCompact_Icc.image hsc
  have hFc : IsCompact (frontier box) := box_compact.of_isClosed_subset isClosed_frontier box_compact.isClosed.frontier_subset
  have hSs : S ⊆ points quantumStrip := fun z hz => box_strip (interior_subset (hSi hz))
  have hFs : frontier box ⊆ points quantumStrip := fun z hz => box_strip (box_compact.isClosed.frontier_subset hz)
  obtain ⟨c, hc0, hcT, hc⟩ : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ ∀ x ∈ S, ∀ y ∈ frontier box, c ≤ D x y := by
    rcases (S ×ˢ frontier box).eq_empty_or_nonempty with he | hne
    · refine ⟨1, one_ne_zero, ENNReal.one_ne_top, fun x hx y hy => ?_⟩
      exact absurd (show (x, y) ∈ S ×ˢ frontier box from ⟨hx, hy⟩) (he ▸ notMem_empty _)
    · obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hmin⟩ := (hSc.prod hFc).exists_isMinOn hne
        (hD.2.2.2.2.1.mono (prod_mono hSs hFs))
      have hxy := hD.2.1 x (hSs hx) y (hFs hy)
      refine ⟨D x y, fun h => ?_, hxy.1.ne, fun x' hx' y' hy' => hmin (show (x', y') ∈ S ×ˢ frontier box from ⟨hx', hy'⟩)⟩
      have := hxy.2.1 h
      subst this
      exact hy.2 (hSi hx)
  have hopen : IsOpen ((points quantumStrip ×ˢ points quantumStrip) ∩
      (fun p : ℂ × ℂ => D p.1 p.2) ⁻¹' Iio (min 1 (c / 2))) := by
    have ho : IsOpen (points quantumStrip) := quantumStrip.isOpen
    exact hD.2.2.2.2.1.isOpen_inter_preimage (ho.prod ho) isOpen_Iio
  have hdc : IsCompact ((fun x : ℂ => (x, x)) '' S) := hSc.image (continuous_id.prodMk continuous_id)
  obtain ⟨δ, hδ, hth⟩ := hdc.exists_thickening_subset_open hopen (by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨⟨hSs hx, hSs hx⟩, ?_⟩
    show D x x < min 1 (c / 2)
    rw [hD.1 x (hSs hx)]
    exact lt_min one_pos (ENNReal.half_pos hc0))
  have hlim : Tendsto gp atTop (𝓝 0) := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  have hlim2 : Tendsto (fun m : ℕ => (Real.pi - 2) * (1 / ((m : ℝ) + 1))) atTop (𝓝 (0 : ℝ)) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (Real.pi - 2)
    rwa [mul_zero] at this
  filter_upwards [hlim.eventually (gt_mem_nhds (ENNReal.half_pos hc0)), hlim2.eventually (gt_mem_nhds hδ)] with m h1 h2
  intro j hj
  have hj := Finset.mem_range.1 hj
  have hmem : ∀ i ≤ m + 1, nd m i ∈ S := fun i hi => ⟨_, nd_im hi, rfl⟩
  have hlt : D (nd m j) (nd m (j + 1)) < min 1 (c / 2) := by
    have h3 : ((nd m j, nd m (j + 1)) : ℂ × ℂ) ∈ Metric.thickening δ ((fun x : ℂ => (x, x)) '' S) := by
      refine Metric.mem_thickening_iff.2 ⟨_, ⟨nd m j, hmem j hj.le, rfl⟩, ?_⟩
      rw [Prod.dist_eq]
      refine max_lt (by simpa using hδ) ?_
      have e : nd m (j + 1) - nd m j = (((Real.pi - 2) * (1 / ((m : ℝ) + 1)) : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext
        · simp [nd]
        · simp only [nd, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
            Complex.I_im]
          push_cast; ring
      show dist (nd m (j + 1)) (nd m j) < δ
      rw [dist_eq_norm, e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
      · exact h2
      · have := Real.pi_gt_three
        have : 0 < Real.pi - 2 := by linarith
        positivity
    exact (hth h3).2
  refine ⟨(hlt.trans_le (min_le_left _ _)).le, fun y hy => ?_⟩
  calc _ ≤ c / 2 + c / 2 := add_le_add (hlt.trans_le (min_le_right _ _)).le h1.le
    _ = c := ENNReal.add_halves c
    _ ≤ _ := hc _ (hmem j hj.le) y (exists_edge.choose_spec.2.1 hy)

theorem measurable_fine {Ω : Type} [MeasurableSpace Ω] {F : Ω → ℂ → ℂ → ℝ≥0∞} (hF : Measurable F) (m : ℕ) :
    MeasurableSet {ω | Fine (F ω) m} := by
  have h : ∀ x y, Measurable fun ω => F ω x y := fun x y =>
    (measurable_pi_apply y).comp ((measurable_pi_apply x).comp hF)
  have e : {ω | Fine (F ω) m} = ⋂ j ∈ Finset.range (m + 1), ({ω | F ω (nd m j) (nd m (j + 1)) ≤ 1} ∩
      ⋂ y ∈ edge, {ω | F ω (nd m j) (nd m (j + 1)) + gp m ≤ F ω (nd m j) y}) := by
    ext ω; simp only [Fine, mem_ofPred_eq, mem_iInter, mem_inter_iff]
  rw [e]
  refine Finset.measurableSet_biInter _ fun j _ => (measurableSet_le (h _ _) measurable_const).inter ?_
  exact MeasurableSet.biInter exists_edge.choose_spec.1 fun y _ =>
    measurableSet_le ((h _ _).add measurable_const) (h _ _)

end CriticalFK.P130
