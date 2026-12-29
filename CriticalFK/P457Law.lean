import CriticalFK.S42Statements
import CriticalFK.P143Transfer

/-! # P457, part 4. The bridge has no two linked times before its end -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P457
open S42 P143 F04

/-- The clock of P143. -/
def ck : ℝ≥0 := ⟨Real.pi / 2, by positivity⟩
lemma ck_pos : 0 < ck := NNReal.coe_pos.1 (by change 0 < Real.pi / 2; positivity)

def speed (w : SidePath) : SP := ⟨fun t => w.val (ck * t), cadlag_time_scale w.property ck_pos⟩

lemma measurable_speed : Measurable speed := by
  have h : ∀ t : ℝ≥0, Measurable fun w : SidePath => w.val (ck * t) := fun t =>
    (measurable_pi_apply (ck * t)).comp measurable_subtype_coe
  exact Measurable.subtype_mk (Measurable.of_eval h)

lemma isC_speed {μ : Measure SidePath} (h : IsCauchySide μ) : IsC (μ.map speed) := by
  have := h.prob
  have hev : ∀ t : ℝ≥0, Measurable fun w : SidePath => w.val t := fun t => (measurable_pi_apply t).comp measurable_subtype_coe
  have hL : Lev.IsLevy (fun t w => (speed w).val t) μ := by
    refine ⟨fun t => (hev _).aemeasurable, ?_, fun n t ht => ?_, fun s t hst => ?_, .of_forall fun w => (speed w).property⟩
    · simpa [speed] using h.levy.zero
    · exact h.levy.indep n (fun i => ck * t i) fun a b hab => mul_le_mul_right (ht hab) ck
    · have h1 := h.levy.stat (ck * s) (ck * t) (mul_le_mul_right hst ck)
      rwa [← mul_tsub] at h1
  refine ⟨(Measure.isProbabilityMeasure_map_iff measurable_speed.aemeasurable).mpr inferInstance,
    levy_map measurable_speed hL, fun t => ⟨(measurable_eval t).aemeasurable, ?_⟩⟩
  rw [Measure.map_map (measurable_eval t) measurable_speed]
  exact (h.law (ck * t)).map_eq

lemma leftLim_speed (w : SidePath) (t : ℝ≥0) : Function.leftLim (speed w).val t = Function.leftLim w.val (ck * t) := by
  rcases eq_or_lt_of_le (zero_le (a := t)) with h | h
  · subst h; rw [mul_zero, leftLim_zero, leftLim_zero]; simp [speed]
  · have := leftNeBot h
    refine leftLim_eq_of_tendsto ((w.property.tendsto_nhdsLT_leftLim (ck * t)).comp (tendsto_nhdsWithin_iff.2
      ⟨((show Continuous fun u : ℝ≥0 => ck * u by fun_prop).tendsto t).mono_left nhdsWithin_le_nhds, ?_⟩))
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact mul_lt_mul_of_pos_left hu ck_pos

lemma link_speed {w : SidePath} {s t : ℝ≥0} (h : LinkAt w.val s t) : LinkAt (speed w).val (ck⁻¹ * s) (ck⁻¹ * t) := by
  have e : ∀ u : ℝ≥0, ck * (ck⁻¹ * u) = u := fun u => mul_inv_cancel_left₀ ck_pos.ne' u
  have hv : ∀ {u : ℝ≥0} {h : ℝ}, Val w.val u h → Val (speed w).val (ck⁻¹ * u) h := by
    intro u h hu
    rw [Val, leftLim_speed]
    simp only [speed, e]
    exact hu
  obtain ⟨hst, g, h1, h2, h3⟩ := h
  have hc : 0 < ck⁻¹ := inv_pos.2 ck_pos
  refine ⟨mul_lt_mul_of_pos_left hst hc, g, hv h1, hv h2, fun r hr => h3 (ck * r) ⟨?_, ?_⟩⟩
  · have := mul_lt_mul_of_pos_left hr.1 ck_pos; rwa [e] at this
  · have := mul_lt_mul_of_pos_left hr.2 ck_pos; rwa [e] at this

theorem noLink_side {μ : Measure SidePath} (h : IsCauchySide μ) : ∀ᵐ w ∂μ, ∀ s t, ¬ LinkAt w.val s t := by
  filter_upwards [ae_of_ae_map measurable_speed.aemeasurable (no_link (isC_speed h))] with w hw s t hl
  obtain ⟨h1, g, h2, h3, h4⟩ := link_speed hl
  exact hw _ _ g h1 h2 h3 h4

/-! ## Stopping at `t`, start moved to 0 -/

def stop0 (t : ℝ≥0) (w : SidePath) : SidePath :=
  ⟨fun s => w.val (min s t) - w.val 0, by
    have h := IsCadlag.stoppedProcess (X := fun s (_ : Unit) => w.val s) (ω := ()) w.2 (fun _ => (t : WithTop ℝ≥0))
    have h1 : IsCadlag fun s => w.val (min s t) := by convert! h using 1
    exact h1.continuous_comp (continuous_id.sub continuous_const)⟩

lemma measurable_stop0 (t : ℝ≥0) : Measurable (stop0 t) :=
  Measurable.subtype_mk (Measurable.of_eval fun s => ((measurable_pi_apply (min s t)).comp measurable_subtype_coe).sub
    ((measurable_pi_apply 0).comp measurable_subtype_coe))

lemma sh_stop (t : ℝ≥0) (w : SidePath) : Sh t (-w.val 0) w.val (stop0 t w).val := fun r hr => by
  change w.val (min r t) - w.val 0 = _
  rw [min_eq_left hr.le]; ring

lemma sh_stop' (t : ℝ≥0) (w : SidePath) : Sh t (w.val 0) (stop0 t w).val w.val := fun r hr => by
  change _ = _ + (w.val (min r t) - w.val 0)
  rw [min_eq_left hr.le]; ring

/-- There are linked times before `t`. -/
def Linked (t : ℝ≥0) : Set SidePath := {w | ∃ q : ℝ≥0 × ℝ≥0, LinkAt w.val q.1 q.2 ∧ q.2 < t}

lemma linked_null (t : ℝ≥0) (μ : Measure SidePath) [SFinite μ] : NullMeasurableSet (Linked t) μ := by
  apply MoT.Pf.S18_N7m.nullMeasurableSet_proj (Y := ℝ≥0 × ℝ≥0) μ
    (E := {p : SidePath × (ℝ≥0 × ℝ≥0) | LinkAt p.1.val p.2.1 p.2.2 ∧ p.2.2 < t})
  have h2 : MeasurableSet {p : SidePath × (ℝ≥0 × ℝ≥0) | p.2.2 < t} := measurableSet_lt measurable_snd.snd measurable_const
  exact (meas_link (w := fun p : SidePath × (ℝ≥0 × ℝ≥0) => p.1) measurable_fst measurable_snd.fst measurable_snd.snd).inter h2

/-- A Borel set of functions which contains the stopped paths with linked times, and is null for the Cauchy path. -/
lemma exists_cover {μ : Measure SidePath} (h : IsCauchySide μ) (t : ℝ≥0) : ∃ A : Set (ℝ≥0 → ℝ), MeasurableSet A ∧
    (∀ x : SidePath, (∃ s e, LinkAt x.val s e ∧ e < t) → (stop0 t x).val ∈ A) ∧ ∀ᵐ w ∂μ, (stop0 t w).val ∉ A := by
  have := h.prob
  have hz : (μ.map (stop0 t)) (Linked t) = 0 := by
    rw [Measure.map_apply₀ (measurable_stop0 t).aemeasurable (linked_null t _)]
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [noLink_side h] with w hw
    rintro ⟨q, hq, hqt⟩
    exact hw _ _ ((sh_stop' t w).link (stop0 t w).property hqt hq)
  obtain ⟨B, hB, hBm, hB0⟩ := exists_measurable_superset_of_null hz
  change MeasurableSet[MeasurableSpace.comap (fun w : SidePath => w.val) MeasurableSpace.pi] B at hBm
  obtain ⟨A, hA, rfl⟩ := hBm
  refine ⟨A, hA, fun x hx => ?_, ?_⟩
  · obtain ⟨s, e, h1, h2⟩ := hx
    exact hB ⟨(s, e), (sh_stop t x).link x.property h2 h1, h2⟩
  · exact ae_of_ae_map (measurable_stop0 t).aemeasurable (measure_eq_zero_iff_ae_notMem.1 hB0)

/-! ## The bridge -/

/-- The bad event for the pair (lengths, path) is null. -/
lemma bridge_null {n1 : ℝ → ℝ → ℝ≥0∞} {μ : Measure SidePath} {M : ℝ × ℝ → Measure SidePath}
    (hm : Measurable fun p : ℝ × ℝ => n1 p.1 p.2) (hM : IsBridge n1 μ M) (t : ℝ≥0) {A : Set (ℝ≥0 → ℝ)}
    (hA : MeasurableSet A) (h0 : ∀ᵐ w ∂μ, (stop0 t w).val ∉ A) :
    ∀ᵐ q ∂bridgeLaw n1 M, (t : ℝ) < q.1.2 → (stop0 t q.2).val ∉ A := by
  let κ : Kernel (ℝ × ℝ) SidePath := ⟨M, hM.meas⟩
  have hκ : IsMarkovKernel κ := ⟨hM.prob⟩
  have hv : Measurable fun x : SidePath => (stop0 t x).val := measurable_subtype_coe.comp (measurable_stop0 t)
  let D : Set ((ℝ × ℝ) × SidePath) := {q | (t : ℝ) < q.1.2 ∧ (stop0 t q.2).val ∈ A}
  have hD : MeasurableSet D := (measurableSet_lt measurable_const measurable_fst.snd).inter ((hv.comp measurable_snd) hA)
  have hsec : ∀ (E : Set ((ℝ × ℝ) × SidePath)), MeasurableSet E → ∀ p, (M p).map (fun x => (p, x)) E = κ p (Prod.mk p ⁻¹' E) :=
    fun E hE p => Measure.map_apply measurable_prodMk_left hE
  have hmap : Measurable fun p : ℝ × ℝ => (M p).map fun x => (p, x) := by
    refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
    simp only [hsec E hE]
    exact Kernel.measurable_kernel_prodMk_left hE
  have key : bridgeLaw n1 M D = 0 := by
    rw [bridgeLaw, Measure.bind_apply hD hmap.aemeasurable]
    simp only [hsec D hD]
    rw [lintegral_withDensity_eq_lintegral_mul _ hm (Kernel.measurable_kernel_prodMk_left hD)]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [hM.pre t] with p hp
    by_cases hpt : (t : ℝ) < p.2
    swap
    · have : Prod.mk p ⁻¹' D = ∅ := by ext x; simp [D, hpt]
      simp [this]
    let F : (ℝ≥0 → ℝ) → ℝ≥0∞ := ({y | (fun s => y s - y 0) ∈ A} : Set (ℝ≥0 → ℝ)).indicator 1
    have hsh : Measurable fun y : ℝ≥0 → ℝ => fun s => y s - y 0 :=
      Measurable.of_eval fun s => (measurable_pi_apply s).sub (measurable_pi_apply 0)
    have hF : Measurable F := measurable_one.indicator (hsh hA)
    have h1 := hp hpt F hF
    have h2 : ∫⁻ x, F (fun s => x.val (min s t)) ∂M p = κ p (Prod.mk p ⁻¹' D) := by
      have e : (fun x : SidePath => F fun s => x.val (min s t)) = (Prod.mk p ⁻¹' D).indicator 1 := by
        funext x
        simp only [F, indicator, mem_ofPred_eq, mem_preimage, D, hpt, true_and, stop0, min_eq_left (zero_le (a := t)), Pi.one_apply]
      rw [e, lintegral_indicator_one (measurable_prodMk_left hD)]; rfl
    have h3 : ∫⁻ w, (if ∀ s ≤ t, 0 < p.1 + w.val s then
        F (fun s => p.1 + w.val (min s t)) * n1 (p.1 + w.val t) (p.2 - t) else 0) ∂μ = 0 := by
      refine lintegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [h0] with w hw
      have : F (fun s => p.1 + w.val (min s t)) = 0 := by
        refine indicator_of_notMem (fun hmem => hw ?_) _
        have h4 : (fun s => w.val (min s t) - w.val 0) ∈ A := by
          simpa only [mem_ofPred_eq, min_eq_left (zero_le (a := t)), add_sub_add_left_eq_sub] using hmem
        exact h4
      simp [this]
    rw [h3, h2] at h1
    exact h1
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 key] with q hq h1 h2 using hq ⟨h1, h2⟩

/-- **No linked times before the end of the bridge.** -/
theorem bridge_noLink {n1 : ℝ → ℝ → ℝ≥0∞} {μ : Measure SidePath} {M : ℝ × ℝ → Measure SidePath}
    (hm : Measurable fun p : ℝ × ℝ => n1 p.1 p.2) (hμ : IsCauchySide μ) (hM : IsBridge n1 μ M) :
    ∀ᵐ q ∂bridgeLaw n1 M, ∀ s t : ℝ≥0, (t : ℝ) < q.1.2 → ¬ LinkAt q.2.val s t := by
  choose A hA h1 h2 using fun i : ℕ => exists_cover hμ (TopologicalSpace.denseSeq ℝ≥0 i)
  filter_upwards [ae_all_iff.2 fun i => bridge_null hm hM _ (hA i) (h2 i)] with q hq s t ht hl
  have ht' : t < q.1.2.toNNReal := Real.lt_toNNReal_iff_coe_lt.2 ht
  obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr ht')
  exact hq i (Real.lt_toNNReal_iff_coe_lt.1 hi.2) (h1 i q.2 ⟨s, t, hl, hi.1⟩)

end CriticalFK.P457
