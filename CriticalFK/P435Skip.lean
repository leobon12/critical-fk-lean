import CriticalFK.P435Ray

/-! P435, second cut, part 4: the length of a ray with one mark at which nothing is known of the field (the old opening of a bead whose opening was
moved): the length is added up over dyadic intervals, one of which is left out. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open CriticalFK.P291 (CG rf rf_apply sgn sgn_ne)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P435

/-! ## Dyadic intervals -/

def di (n i : ℕ) : Set ℝ := Ioo ((i : ℝ) / 2 ^ n) (((i : ℝ) + 1) / 2 ^ n)

theorem di_disj (n : ℕ) : Pairwise (Function.onFun Disjoint (di n)) := by
  have key : ∀ i j : ℕ, i < j → Disjoint (di n i) (di n j) := fun i j h => by
    refine disjoint_left.2 fun x hx hy => ?_
    have h1 : ((i : ℝ) + 1) / 2 ^ n ≤ (j : ℝ) / 2 ^ n := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact_mod_cast h
    exact absurd (hx.2.trans_le h1) (lt_asymm hy.1)
  intro i j h
  rcases lt_or_gt_of_ne h with h | h
  exacts [key i j h, (key j i h).symm]

theorem di_meas (n i : ℕ) : MeasurableSet (di n i) := measurableSet_Ioo

theorem di_pos (n i : ℕ) : di n i ⊆ Ioi 0 := fun x hx => lt_of_le_of_lt (by positivity) hx.1

/-- The points which lie in no interval are countably many. -/
theorem di_cover (n : ℕ) {x : ℝ} (hx : 0 < x) (h : x ∉ range fun i : ℕ => (i : ℝ) / 2 ^ n) : ∃ i, x ∈ di n i := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have h3 : 0 ≤ x * 2 ^ n := by positivity
  refine ⟨⌊x * 2 ^ n⌋₊, lt_of_le_of_ne ?_ fun e => h ⟨_, e⟩, ?_⟩
  · rw [div_le_iff₀ h2]; exact Nat.floor_le h3
  · rw [lt_div_iff₀ h2]; exact Nat.lt_floor_add_one _

variable {μ : Measure ℝ}

theorem di_sum [NullSingletonClass μ] (h0 : μ (Ioi 0)ᶜ = 0) (n : ℕ) : ∑' i, μ (di n i) = μ univ := by
  rw [← measure_iUnion (di_disj n) (di_meas n)]
  refine measure_congr (eventuallyEqSet_univ.2 (mem_ae_iff.2 ?_))
  have h1 : μ (range fun i : ℕ => (i : ℝ) / 2 ^ n) = 0 := (countable_range _).measure_zero μ
  refine measure_mono_null (fun x hx => ?_) (measure_union_null h0 h1)
  by_contra h
  rw [mem_union, not_or, notMem_compl_iff] at h
  obtain ⟨i, hi⟩ := di_cover n h.1 h.2
  exact hx (mem_iUnion.2 ⟨i, hi⟩)

/-- The intervals of a fine partition are small. -/
theorem di_small [IsFiniteMeasure μ] [NullSingletonClass μ] {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ n, ∀ i, μ (di n i) ≤ ε := by
  by_contra H
  push Not at H
  choose a ha using H
  obtain ⟨M, hM⟩ : ∃ M : ℝ, μ (Ici M) < ε := by
    have h1 := tendsto_measure_iInter_atTop (μ := μ) (s := fun M : ℝ => Ici M) (fun M => measurableSet_Ici.nullMeasurableSet)
      (fun M N h => Ici_subset_Ici.2 h) ⟨0, measure_ne_top _ _⟩
    have h2 : ⋂ M : ℝ, Ici M = ∅ := eq_empty_of_forall_notMem fun x hx => by
      have : x + 1 ≤ x := mem_iInter.1 hx (x + 1)
      linarith
    rw [h2, measure_empty] at h1
    exact (h1.eventually (gt_mem_nhds hε)).exists
  have hb : ∀ n, (a n : ℝ) / 2 ^ n ∈ Icc 0 M := fun n => by
    refine ⟨by positivity, le_of_not_gt fun h => ?_⟩
    exact absurd ((ha n).trans_le (measure_mono fun x hx => (h.trans hx.1).le)) hM.not_gt
  obtain ⟨x, -, φ, hφ, hx⟩ := isCompact_Icc.tendsto_subseq hb
  obtain ⟨U, hU, oU, mU⟩ := Set.exists_isOpen_lt_of_lt {x} ε (by rw [measure_singleton (μ := μ) x]; exact hε)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 oU x (hU rfl)
  have h1 : Tendsto (fun n => ((2 : ℝ) ^ φ n)⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))).comp hφ.tendsto_atTop
  obtain ⟨n, h2, h3⟩ := ((hx.eventually (Metric.ball_mem_nhds x (half_pos hδ))).and (h1.eventually (gt_mem_nhds (half_pos hδ)))).exists
  refine absurd (ha (φ n)) (not_lt.2 ((measure_mono ?_).trans mU.le))
  intro y hy
  refine hball ?_
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  have h4 : |(a (φ n) : ℝ) / 2 ^ φ n - x| < δ / 2 := h2
  rw [abs_lt] at h4
  have h5 := hy.2
  rw [add_div, one_div] at h5
  exact ⟨by linarith [hy.1], by linarith⟩

/-! ## The length with one interval left out -/

/-- The length of the interval number `i`, read from the field near this interval only. -/
def dv (s : Side) (n i : ℕ) (g : HField) : ℝ≥0∞ := P291.unit * S04.boundaryCritical hWin ((rf s) '' di n i) g univ

/-- **The length of a ray which may contain one bad mark.** -/
def sk (s : Side) (g : HField) : ℝ≥0∞ := ⨆ n, ⨅ j, ∑' i, if i = j then 0 else dv s n i g

theorem open_di (s : Side) (n i : ℕ) : IsOpen ((rf s) '' di n i) := (rf s).isOpenMap _ isOpen_Ioo

theorem measurable_sk (s : Side) : Measurable (sk s) := by
  refine Measurable.iSup fun n => Measurable.iInf fun j => Measurable.tsum fun i => Measurable.ite (MeasurableSet.const _) measurable_const ?_
  exact ((Measure.measurable_coe MeasurableSet.univ).comp (P88.measurable_boundaryCritical (P88.flat_half (open_di s n i)))).const_mul _

/-- The edge without the bad mark. -/
def edg (s : Side) (p : ℝ) : Set ℝ := s.ray \ {s.sign * p}

/-- The ray `s` has a finite critical length without atoms off the point at distance `p`. -/
structure Rq (s : Side) (p : ℝ) (g : HField) : Prop where
  cg : CG (edg s p) g
  fin : S04.boundaryCritical hWin (edg s p) g univ < ⊤
  atom : ∀ x, S04.boundaryCritical hWin (edg s p) g {x} = 0

variable {s : Side} {p : ℝ} {g : HField}

theorem open_edg (s : Side) (p : ℝ) : IsOpen (edg s p) := (open_ray s).sdiff isClosed_singleton
theorem flat_edg (s : Side) (p : ℝ) : FlatEdge hWin (edg s p) := P88.flat_half (open_edg s p)

/-- The critical length is local. -/
theorem crit_restrict {I J : Set ℝ} (hJ : FlatEdge hWin J) (H : CG J g) (hI : IsOpen I) (hIJ : I ⊆ J) :
    S04.boundaryCritical hWin I g = (S04.boundaryCritical hWin J g).restrict I := by
  have h := P62.Boundary.limit_restrict (U := hWin) (V := hWin) le_rfl (P88.flat_half hI) hIJ (H.spec hJ.1) H.event
  rw [P62.Boundary.restrict_self] at h
  exact P291.crit_eq hI h

/-- **The value.** -/
theorem Rq.sk_eq (H : Rq s p g) (_hp : 0 < p) : sk s g = P291.unit * S04.boundaryCritical hWin (edg s p) g univ := by
  set m := S04.boundaryCritical hWin (edg s p) g with hm
  have fm : IsFiniteMeasure m := ⟨H.fin⟩
  set μ := m.map (rf s) with hμ
  have fμ : IsFiniteMeasure μ := by rw [hμ]; infer_instance
  have hap : ∀ B, μ B = m ((rf s) '' B) := fun B => by rw [hμ, (rf s).measurableEmbedding.map_apply, image_rf]
  have nμ : NullSingletonClass μ := ⟨fun x => by rw [hap, image_singleton]; exact H.atom _⟩
  have hoff : m (edg s p)ᶜ = 0 := (P88.critical_fin (U := hWin) (edg s p) g).1
  have h0 : μ (Ioi 0)ᶜ = 0 := by
    rw [hap]
    refine measure_mono_null ?_ hoff
    rintro _ ⟨x, hx, rfl⟩ h
    refine hx ?_
    have : 0 < s.sign * (s.sign * x) := h.1
    rwa [sgn] at this
  have hu : μ univ = m univ := by rw [hμ, (rf s).measurableEmbedding.map_apply, preimage_univ]
  -- off the bad mark the readings are the lengths
  have hv : ∀ n i, p ∉ di n i → dv s n i g = P291.unit * μ (di n i) := fun n i hi => by
    unfold dv
    rw [crit_restrict (flat_edg s p) H.cg (open_di s n i), Measure.restrict_apply_univ, hap]
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨?_, fun e => hi ?_⟩
    · show 0 < s.sign * (s.sign * x)
      rw [sgn]; exact di_pos n i hx
    · have : x = p := mul_left_cancel₀ (sgn_ne s) e
      rwa [← this]
  have hj : ∀ n, ∃ j, ∀ i, i ≠ j → p ∉ di n i := fun n => by
    by_cases h : ∃ j, p ∈ di n j
    · obtain ⟨j, hj⟩ := h
      exact ⟨j, fun i hi h => disjoint_left.1 (di_disj n hi) h hj⟩
    · push Not at h; exact ⟨0, fun i _ => h i⟩
  rw [← hu]
  refine le_antisymm (iSup_le fun n => ?_) ?_
  · obtain ⟨j, hj⟩ := hj n
    refine iInf_le_of_le j ?_
    rw [← di_sum h0 n, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun i => ?_
    split_ifs with h
    · exact bot_le
    · exact (hv n i (hj i h)).le
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hU : P291.unit ≠ ⊤ := unit_top
    set δ : ℝ≥0∞ := ε / (2 * P291.unit) with hδ
    have h2 : 2 * P291.unit ≠ 0 := mul_ne_zero two_ne_zero P291.unit_ne
    have h3 : 2 * P291.unit ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hU
    have hδ0 : 0 < δ := ENNReal.div_pos (by exact_mod_cast hε.ne') h3
    obtain ⟨n, hn⟩ := di_small (μ := μ) hδ0
    obtain ⟨j₀, hj₀⟩ := hj n
    refine le_trans ?_ (add_le_add_left (le_iSup (fun n => ⨅ j, ∑' i, if i = j then 0 else dv s n i g) n) (ε : ℝ≥0∞))
    rw [ENNReal.iInf_add]
    refine le_iInf fun j => ?_
    have h4 : ∀ i, P291.unit * μ (di n i) ≤ (if i = j then 0 else dv s n i g) + ((if i = j then P291.unit * δ else 0) + if i = j₀ then P291.unit * δ else 0) :=
      fun i => by
        by_cases h5 : i = j
        · rw [ite_eq_left h5, ite_eq_left h5, zero_add]
          exact (mul_le_mul' le_rfl (hn i)).trans le_self_add
        · rw [ite_eq_right h5, ite_eq_right h5, zero_add]
          by_cases h6 : i = j₀
          · rw [ite_eq_left h6]; exact (mul_le_mul' le_rfl (hn i)).trans le_add_self
          · rw [ite_eq_right h6, add_zero, hv n i (hj₀ i h6)]
    calc P291.unit * μ univ = ∑' i, P291.unit * μ (di n i) := by rw [ENNReal.tsum_mul_left, di_sum h0 n]
      _ ≤ _ := ENNReal.tsum_le_tsum h4
      _ = (∑' i, if i = j then 0 else dv s n i g) + (P291.unit * δ + P291.unit * δ) := by
        rw [ENNReal.tsum_add, ENNReal.tsum_add, tsum_ite_eq, tsum_ite_eq]
      _ = _ := by
        congr 1
        rw [← two_mul, ← mul_assoc, hδ, ENNReal.mul_div_cancel h2 h3]

/-- The rule for charts which carry the ray without the bad mark into an edge. -/
theorem rq_chart {J : Set ℝ} (hJ : FlatEdge hWin J) {h : HField} (H : CG J h) (hat : ∀ x, S04.boundaryCritical hWin J h {x} = 0) {ψ : ℂ → ℂ} {q : ℝ → ℝ}
    (hψ : MoT.Anc.EdgeChart ψ hWin hWin (edg s p) J q) (hf : S04.boundaryCritical hWin J h (q '' edg s p) < ⊤) :
    Rq s p (chg 2 hWin ψ h) ∧ S04.boundaryCritical hWin (edg s p) (chg 2 hWin ψ h) univ = S04.boundaryCritical hWin J h (q '' edg s p) := by
  obtain ⟨h1, h2⟩ := P291.cg_chart hJ H hψ
  have hoff : S04.boundaryCritical hWin (edg s p) (chg 2 hWin ψ h) (edg s p)ᶜ = 0 := (P88.critical_fin (U := hWin) _ _).1
  have e : S04.boundaryCritical hWin (edg s p) (chg 2 hWin ψ h) univ = S04.boundaryCritical hWin J h (q '' edg s p) := by
    have := measure_inter_conull (s := univ) hoff
    rw [univ_inter] at this
    rw [← this, h2 _ subset_rfl (open_edg s p).measurableSet]
  refine ⟨⟨h1, by rw [e]; exact hf, fun x => ?_⟩, e⟩
  by_cases hx : x ∈ edg s p
  · rw [h2 _ (singleton_subset_iff.2 hx) (measurableSet_singleton x), image_singleton]; exact hat _
  · exact measure_mono_null (singleton_subset_iff.2 hx) hoff

theorem Rq.dil (H : Rq s p g) (hp : 0 < p) {a : ℝ} (ha : 0 < a) : Rq s (a⁻¹ * p) (dl a g) ∧ sk s (dl a g) = sk s g := by
  have e : (fun x => a * x) '' edg s (a⁻¹ * p) = edg s p := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨((dil_ray s ha).2.2 y hy.1).1, fun h => hy.2 ?_⟩
      have h' : a * y = s.sign * p := h
      show y = s.sign * (a⁻¹ * p)
      rw [mul_left_comm, ← h', inv_mul_cancel_left₀ ha.ne']
    · intro hx
      refine ⟨a⁻¹ * x, ⟨((dil_ray s (inv_pos.2 ha)).2.2 x hx.1).1, fun h => hx.2 ?_⟩, mul_inv_cancel_left₀ ha.ne' x⟩
      have h' : a⁻¹ * x = s.sign * (a⁻¹ * p) := h
      show x = s.sign * p
      rw [mul_left_comm] at h'
      exact mul_left_cancel₀ (inv_ne_zero ha.ne') h'
  have hc : MoT.Anc.EdgeChart (mulChart (a : ℂ)) hWin hWin (edg s (a⁻¹ * p)) (edg s p) fun x => a * x :=
    ⟨(dil_ray s ha).1, flat_edg s _, fun x hx => ⟨e ▸ mem_image_of_mem _ hx, ((dil_ray s ha).2.2 x hx.1).2⟩⟩
  obtain ⟨h1, h2⟩ := rq_chart (flat_edg s p) H.cg H.atom hc ((measure_mono (subset_univ _)).trans_lt H.fin)
  refine ⟨h1, ?_⟩
  have h3 := h1.sk_eq (mul_pos (inv_pos.2 ha) hp)
  have h4 : S04.boundaryCritical hWin (edg s p) g (edg s p) = S04.boundaryCritical hWin (edg s p) g univ := by
    have := measure_inter_conull (s := univ) (P88.critical_fin (U := hWin) (edg s p) g).1
    rwa [univ_inter] at this
  rw [e] at h2
  rw [H.sk_eq hp, ← h4, ← h2]; exact h3

theorem Rq.cls_sk (H : Rq s p g) (hp : 0 < p) : cls (sk s) (Bead.of 2 g) = sk s g := cls_of fun _ ha => (H.dil hp ha).2

/-- A good ray has no bad mark. -/
theorem Ry.rq (H : Ry s g) (p : ℝ) : Rq s p g ∧ P291.unit * S04.boundaryCritical hWin (edg s p) g univ = et s g := by
  have h1 : CG (edg s p) g := by
    have := (P291.cg_chart (flat_ray s) H.cg (ψ := mulChart ((1 : ℝ) : ℂ)) (V := hWin) (I := edg s p) (g := fun x => 1 * x)
      ⟨conf_mul_half one_pos, flat_edg s p, fun x hx => (dil_ray s one_pos).2.2 x hx.1⟩).1
    rwa [show chg 2 hWin (mulChart ((1 : ℝ) : ℂ)) g = g from dl_one g] at this
  have h2 : S04.boundaryCritical hWin (edg s p) g = (S04.boundaryCritical hWin s.ray g).restrict (edg s p) :=
    crit_restrict (flat_ray s) H.cg (open_edg s p) sdiff_subset
  refine ⟨⟨h1, by rw [h2]; exact (Measure.restrict_apply_le _ _).trans_lt H.fin, fun x => ?_⟩, ?_⟩
  · rw [h2]; exact le_zero_iff.1 ((Measure.restrict_apply_le _ _).trans (H.atom x).le)
  · unfold et
    rw [el_apply H.fin, h2, Measure.restrict_apply_univ, image_univ, (rf s).surjective.range_eq]
    congr 1
    have h3 : S04.boundaryCritical hWin s.ray g (edg s p) = S04.boundaryCritical hWin s.ray g s.ray := measure_sdiff_null (H.atom _)
    have h4 := measure_inter_conull (s := univ) (crit_off s g)
    rw [univ_inter] at h4
    rw [h3, h4]

theorem Ry.sk_eq (H : Ry s g) : sk s g = et s g := by
  obtain ⟨h1, h2⟩ := H.rq 1
  rw [h1.sk_eq one_pos, h2]

theorem Ry.cls_sk (H : Ry s g) : cls (sk s) (Bead.of 2 g) = et s g := by rw [(H.rq 1).1.cls_sk one_pos, H.sk_eq]

end CriticalFK.P435
