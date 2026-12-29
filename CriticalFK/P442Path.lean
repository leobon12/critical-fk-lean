import CriticalFK.P442Key

/-! The glued path and its law before the end of the bridge. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology Classical
namespace CriticalFK.P442
open F04

lemma cadlag_ite {E : Type*} [TopologicalSpace E] {x y : ℝ≥0 → E} (hx : IsCadlag x)
    (hy : IsCadlag y) (c : ℝ≥0) : IsCadlag (fun u => if u < c then x u else y u) where
  isRightContinuous u := by
    show Tendsto _ (𝓝[>] u) (𝓝 (if u < c then x u else y u))
    by_cases h : u < c
    · rw [ite_eq_left h]
      refine (hx.isRightContinuous u).tendsto.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT h] with v hv
      rw [ite_eq_left hv.2]
    · rw [ite_eq_right h]
      refine (hy.isRightContinuous u).tendsto.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with v hv
      rw [ite_eq_right (not_lt.2 ((not_lt.1 h).trans (le_of_lt hv)))]
  tendsto_nhdsLT u := by
    by_cases h : u ≤ c
    · obtain ⟨l, hl⟩ := hx.tendsto_nhdsLT u
      refine ⟨l, hl.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with v hv
      rw [ite_eq_left (lt_of_lt_of_le hv h)]
    · obtain ⟨l, hl⟩ := hy.tendsto_nhdsLT u
      refine ⟨l, hl.congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsLT (not_le.1 h)] with v hv
      rw [ite_eq_right (not_lt.2 hv.1.le)]

/-- `a` up to time `T`, then the increments of `d`. -/
def conc (T : ℝ≥0) (p : X × X) : X :=
  ⟨fun r => if r < T then p.1.val r else p.1.val T + p.2.val (r - T),
    cadlag_ite p.1.2 ((cadlag_comp p.2.2 (φ := fun r => r - T) (by fun_prop)
      (fun _ _ h => tsub_le_tsub_right h T)).continuous_comp
        (continuous_const.add continuous_id : Continuous fun y => p.1.val T + y)) T⟩

lemma measurable_conc (T : ℝ≥0) : Measurable (conc T) := by
  refine Measurable.subtype_mk (Measurable.of_eval fun r => ?_)
  by_cases h : r < T
  · simp only [h, ite_true]; exact (measurable_val r).comp measurable_fst
  · simp only [h, ite_false]
    exact ((measurable_val T).comp measurable_fst).add ((measurable_val _).comp measurable_snd)

lemma conc_after (T : ℝ≥0) (w : X) : conc T (w, after T w) = w := by
  refine Subtype.ext (funext fun r => ?_)
  change (if r < T then w.val r else w.val T + (w.val (T + (r - T)) - w.val T)) = _
  split_ifs with h
  · rfl
  · rw [add_tsub_cancel_of_le (not_lt.1 h), add_sub_cancel]

/-- The bridge in raw time on `[0,1)`, with the end value kept from time one. -/
def shape (t : ℝ≥0) (z : ℝ × ℝ) (w : X) : X :=
  ⟨fun u => if u < 1 then w.val (t * u) else z,
    cadlag_ite (cadlag_comp w.2 (φ := fun u => t * u) (by fun_prop)
      (fun _ _ h => mul_le_mul_right h t)) IsCadlag.const 1⟩

lemma measurable_shape (t : ℝ≥0) (z : ℝ × ℝ) : Measurable (shape t z) := by
  refine Measurable.subtype_mk (Measurable.of_eval fun u => ?_)
  by_cases h : u < 1
  · simp only [h, ite_true]; exact measurable_val _
  · simp only [h, ite_false]; exact measurable_const

lemma glued_late {T s b : ℝ≥0} (hb : 0 < b) (hTs : T = s + b) (z : ℝ × ℝ)
    {F : (Iic (T + s) → ℝ × ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ a, rho T (z - a.val T) *
        (∫⁻ d, F (past (T + s) (conc T (a, d))) ∂ker T (z - a.val T)) ∂PL =
      ∫⁻ w, rho b (z - w.val (T + s)) * F (past (T + s) w) ∂PL := by
  have hb' : (0 : ℝ) < b := hb
  have hle : ∀ r : Iic (T + s), (r : ℝ≥0) - T ∈ Iic s := fun r => mem_Iic.2 (tsub_le_iff_left.2 r.2)
  -- the functional on the first path and the past of the second
  let g : X × (Iic s → ℝ × ℝ) → Iic (T + s) → ℝ × ℝ := fun p r =>
    if (r : ℝ≥0) < T then p.1.val r else p.1.val T + p.2 ⟨(r : ℝ≥0) - T, hle r⟩
  have hg : Measurable g := by
    refine Measurable.of_eval fun r => ?_
    by_cases h : (r : ℝ≥0) < T
    · simp only [g, h, ite_true]; exact (measurable_val _).comp measurable_fst
    · simp only [g, h, ite_false]
      exact ((measurable_val T).comp measurable_fst).add
        ((measurable_pi_apply (⟨(r : ℝ≥0) - T, hle r⟩ : Iic s)).comp measurable_snd)
  have h1 := glue_identity hb hTs z (G := fun p => F (g p)) (hF.comp hg)
  refine h1.trans ?_
  -- the same functional on the past of the first path and the second path
  let k : (Iic T → ℝ × ℝ) × X → Iic (T + s) → ℝ × ℝ := fun p r =>
    if h : (r : ℝ≥0) < T then p.1 ⟨r, mem_Iic.2 h.le⟩ else
      p.1 ⟨T, mem_Iic.2 le_rfl⟩ + p.2.val ((r : ℝ≥0) - T)
  have hk : Measurable k := by
    refine Measurable.of_eval fun r => ?_
    by_cases h : (r : ℝ≥0) < T
    · simp only [k, h, dite_eq_left]
      exact (measurable_pi_apply (⟨r, mem_Iic.2 h.le⟩ : Iic T)).comp measurable_fst
    · simp only [k, h, dite_eq_right, not_false_eq_true]
      exact ((measurable_pi_apply (⟨T, mem_Iic.2 le_rfl⟩ : Iic T)).comp measurable_fst).add
        ((measurable_val _).comp measurable_snd)
  have hK : Measurable (fun p : (Iic T → ℝ × ℝ) × X =>
      rho b (z - p.1 ⟨T, mem_Iic.2 le_rfl⟩ - p.2.val s) * F (k p)) :=
    (measurable_rho_comp hb' ((measurable_const.sub
      ((measurable_pi_apply (⟨T, mem_Iic.2 le_rfl⟩ : Iic T)).comp measurable_fst)).sub
        ((measurable_val s).comp measurable_snd))).mul (hF.comp hk)
  refine Eq.trans ?_ ((restart_lintegral T hK).trans ?_)
  · rfl
  · refine lintegral_congr fun w => ?_
    have e1 : k (past T w, after T w) = past (T + s) w := by
      funext r
      have := congrArg (fun v : X => v.val r) (conc_after T w)
      exact this
    have e2 : z - w.val T - (after T w).val s = z - w.val (T + s) := by
      change z - w.val T - (w.val (T + s) - w.val T) = _
      abel
    simp only [e1]
    change rho b (z - w.val T - (after T w).val s) * _ = _
    rw [e2]

/-- Law of the glued path up to any time before the end. -/
theorem glued_prefix {T s : ℝ≥0} (hT : 0 < T) (hs : s < T + T) (z : ℝ × ℝ)
    {F : (Iic s → ℝ × ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ a, rho T (z - a.val T) *
        (∫⁻ d, F (past s (conc T (a, d))) ∂ker T (z - a.val T)) ∂PL =
      ∫⁻ w, rho ((T + T : ℝ≥0) - s) (z - w.val s) * F (past s w) ∂PL := by
  set q : ℝ≥0 := s - T with hq
  have hqT : q < T := by
    rcases le_total T s with h | h
    · exact (tsub_lt_iff_left h).2 hs
    · rw [hq, tsub_eq_zero_of_le h]; exact hT
  have hsq : s ≤ T + q := le_add_tsub
  obtain ⟨b, hb, hTb⟩ : ∃ b : ℝ≥0, 0 < b ∧ T = q + b :=
    ⟨T - q, tsub_pos_of_lt hqT, (add_tsub_cancel_of_le hqT.le).symm⟩
  have hR : Measurable (fun (p : Iic (T + q) → ℝ × ℝ) (r : Iic s) =>
      p ⟨r, mem_Iic.2 (r.2.trans hsq)⟩) := Measurable.of_eval fun r =>
    measurable_pi_apply (⟨r, mem_Iic.2 (r.2.trans hsq)⟩ : Iic (T + q))
  have h1 := glued_late hb hTb z (hF.comp hR)
  have h2 := density_consistent hsq (t := T + T) (by gcongr) z hF
  have e : ((T + T : ℝ≥0) : ℝ) - ((T + q : ℝ≥0) : ℝ) = b := by
    have : (T : ℝ) = q + b := by exact_mod_cast hTb
    push_cast; linarith
  rw [e] at h2
  exact h1.trans h2

end CriticalFK.P442
