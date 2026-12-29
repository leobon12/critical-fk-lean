import CriticalFK.S41DefsCut

/-! P430, part F: the point at a given length. For a finite measure `m` without atoms, `q m b = inf {x > 0 | b ≤ m (0,x]}`: the
image of `db` on `(0, m(0,∞))` is `m`, and `m (0, q b] = b` (`quantile`). Measurability of `q` in all variables. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.P430

def level (m : Measure ℝ) (b : ℝ) : Set ℝ := {x : ℝ | 0 < x ∧ ENNReal.ofReal b ≤ m (Ioc 0 x)}
def q (m : Measure ℝ) (b : ℝ) : ℝ := sInf (level m b)

theorem level_bdd (m : Measure ℝ) (b : ℝ) : BddBelow (level m b) := ⟨0, fun _ h => h.1.le⟩

theorem level_up {m : Measure ℝ} {b x y : ℝ} (hx : x ∈ level m b) (h : x ≤ y) : y ∈ level m b :=
  ⟨hx.1.trans_le h, hx.2.trans (measure_mono (Ioc_subset_Ioc_right h))⟩

theorem q_lt_iff (m : Measure ℝ) (b c : ℝ) : q m b < c ↔ (∃ r : ℚ, (r : ℝ) ∈ level m b ∧ (r : ℝ) < c) ∨
    ((∀ r : ℚ, (r : ℝ) ∉ level m b) ∧ 0 < c) := by
  by_cases hS : (level m b).Nonempty
  · have h1 : ¬∀ r : ℚ, (r : ℝ) ∉ level m b := fun h => by
      obtain ⟨x, hx⟩ := hS
      obtain ⟨r, hr, -⟩ := exists_rat_btwn (lt_add_one x)
      exact h r (level_up hx hr.le)
    simp only [h1, false_and, or_false]
    rw [q, csInf_lt_iff (level_bdd m b) hS]
    constructor
    · rintro ⟨x, hx, hxc⟩
      obtain ⟨r, h2, h3⟩ := exists_rat_btwn hxc
      exact ⟨r, level_up hx h2.le, h3⟩
    · rintro ⟨r, hr, hc⟩
      exact ⟨r, hr, hc⟩
  · rw [not_nonempty_iff_eq_empty] at hS
    simp [q, hS]

theorem measurable_q {Ω : Type} [MeasurableSpace Ω] {μ : Ω → Measure ℝ} (hμ : ∀ x : ℝ, Measurable fun ω => μ ω (Ioc 0 x)) {b : Ω → ℝ}
    (hb : Measurable b) : Measurable fun ω => q (μ ω) (b ω) := by
  have h1 : ∀ x : ℝ, MeasurableSet {ω | x ∈ level (μ ω) (b ω)} := fun x =>
    (MeasurableSet.const (0 < x)).inter (measurableSet_le hb.ennreal_ofReal (hμ x))
  refine measurable_of_Iio fun c => ?_
  have e : (fun ω => q (μ ω) (b ω)) ⁻¹' Iio c = (⋃ r : ℚ, {ω | (r : ℝ) ∈ level (μ ω) (b ω)} ∩ {_ω | (r : ℝ) < c}) ∪
      ((⋂ r : ℚ, {ω | (r : ℝ) ∈ level (μ ω) (b ω)}ᶜ) ∩ {_ω | 0 < c}) := by
    ext ω
    simp only [mem_preimage, mem_Iio, q_lt_iff, mem_union, mem_iUnion, mem_inter_iff, mem_iInter, mem_compl_iff, mem_ofPred_eq]
  rw [e]
  exact (MeasurableSet.iUnion fun r : ℚ => (h1 (r : ℝ)).inter (MeasurableSet.const _)).union
    ((MeasurableSet.iInter fun r : ℚ => (h1 (r : ℝ)).compl).inter (MeasurableSet.const _))

section One
variable {m : Measure ℝ} [IsFiniteMeasure m] {b : ℝ}

omit [IsFiniteMeasure m] in
theorem level_nonempty (hb : ENNReal.ofReal b < m (Ioi 0)) : (level m b).Nonempty := by
  have e : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioc 0 ((n : ℝ) + 1) := by
    ext y
    simp only [mem_iUnion, mem_Ioc, mem_Ioi]
    refine ⟨fun h => ?_, fun ⟨n, h⟩ => h.1⟩
    obtain ⟨n, hn⟩ := exists_nat_gt y
    exact ⟨n, h, by linarith⟩
  have hm : Monotone fun n : ℕ => Ioc (0 : ℝ) ((n : ℝ) + 1) := fun i j h =>
    Ioc_subset_Ioc_right (by have : (i : ℝ) ≤ j := Nat.cast_le.2 h
                             linarith)
  rw [e, hm.measure_iUnion] at hb
  obtain ⟨n, hn⟩ := lt_iSup_iff.1 hb
  exact ⟨(n : ℝ) + 1, by positivity, hn.le⟩

theorem q_mem (hb : ENNReal.ofReal b < m (Ioi 0)) (h0 : 0 < b) : q m b ∈ level m b := by
  have hq : 0 ≤ q m b := le_csInf (level_nonempty hb) fun x hx => hx.1.le
  have h1 : ∀ x, q m b < x → x ∈ level m b := fun x hx => by
    obtain ⟨y, hy, hyx⟩ := (csInf_lt_iff (level_bdd m b) (level_nonempty hb)).1 hx
    exact level_up hy hyx.le
  have h2 : Tendsto (m ∘ fun x => Ioc 0 x) (𝓝[>] (q m b)) (𝓝 (m (⋂ x > q m b, Ioc 0 x))) :=
    tendsto_measure_biInter_gt (fun _ _ => measurableSet_Ioc.nullMeasurableSet) (fun _ _ _ h => Ioc_subset_Ioc_right h)
      ⟨q m b + 1, lt_add_one _, measure_ne_top _ _⟩
  have e : (⋂ x > q m b, Ioc 0 x) = Ioc 0 (q m b) := by
    ext y
    simp only [mem_iInter, mem_Ioc]
    refine ⟨fun h => ⟨(h (q m b + 1) (lt_add_one _)).1, le_of_forall_gt_imp_ge_of_dense fun x hx => (h x hx).2⟩, fun h x hx => ⟨h.1, h.2.trans (le_of_lt hx)⟩⟩
  rw [e] at h2
  have h3 : ENNReal.ofReal b ≤ m (Ioc 0 (q m b)) :=
    ge_of_tendsto h2 (eventually_nhdsWithin_of_forall fun x hx => (h1 x hx).2)
  refine ⟨lt_of_le_of_ne hq fun h => ?_, h3⟩
  rw [← h, Ioc_self, measure_empty] at h3
  exact (ENNReal.ofReal_pos.2 h0).not_ge h3

theorem q_le_iff (hb : ENNReal.ofReal b < m (Ioi 0)) (h0 : 0 < b) {x : ℝ} (hx : 0 < x) : q m b ≤ x ↔ ENNReal.ofReal b ≤ m (Ioc 0 x) :=
  ⟨fun h => (level_up (q_mem hb h0) h).2, fun h => csInf_le (level_bdd m b) ⟨hx, h⟩⟩

theorem q_len (ha : ∀ x, m {x} = 0) (hb : ENNReal.ofReal b < m (Ioi 0)) (h0 : 0 < b) : m (Ioc 0 (q m b)) = ENNReal.ofReal b := by
  have hq := q_mem hb h0
  refine le_antisymm ?_ hq.2
  have e1 : m (Ioc 0 (q m b)) = m (Ioo 0 (q m b)) := by
    rw [← Ioo_union_right hq.1]
    exact le_antisymm ((measure_union_le _ _).trans (by rw [ha, add_zero])) (measure_mono subset_union_left)
  obtain ⟨u, hu, hlt, hlim⟩ := exists_seq_strictMono_tendsto (q m b)
  have e2 : Ioo 0 (q m b) = ⋃ n, Ioc 0 (u n) := by
    ext y
    simp only [mem_iUnion, mem_Ioc, mem_Ioo]
    refine ⟨fun h => ?_, fun ⟨n, h⟩ => ⟨h.1, h.2.trans_lt (hlt n)⟩⟩
    obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds h.2)).exists
    exact ⟨n, h.1, hn.le⟩
  have hm : Monotone fun n => Ioc 0 (u n) := fun i j h => Ioc_subset_Ioc_right (hu.monotone h)
  rw [e1, e2, hm.measure_iUnion]
  refine iSup_le fun n => ?_
  by_cases hn : 0 < u n
  · by_contra h
    exact (hlt n).not_ge ((q_le_iff hb h0 hn).2 (le_of_lt (not_le.1 h)))
  · rw [Ioc_eq_empty hn, measure_empty]; exact zero_le

theorem lt_total (hb : b ∈ Ioo 0 (m (Ioi 0)).toReal) : ENNReal.ofReal b < m (Ioi 0) :=
  (ENNReal.ofReal_lt_iff_lt_toReal hb.1.le (measure_ne_top _ _)).2 hb.2

theorem map_q : (volume.restrict (Ioo 0 (m (Ioi 0)).toReal)).map (q m) = m.restrict (Ioi 0) := by
  have mq : Measurable (q m) := measurable_q (Ω := ℝ) (μ := fun _ => m) (fun _ => measurable_const) measurable_id
  have : IsFiniteMeasure (volume.restrict (Ioo 0 (m (Ioi 0)).toReal)) := ⟨by simp⟩
  refine Measure.ext_of_Iic _ _ fun x => ?_
  rw [Measure.map_apply mq measurableSet_Iic, Measure.restrict_apply (mq measurableSet_Iic), Measure.restrict_apply measurableSet_Iic]
  by_cases hx : 0 < x
  · have hle : (m (Ioc 0 x)).toReal ≤ (m (Ioi 0)).toReal := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Ioc_subset_Ioi_self)
    have e1 : Iic x ∩ Ioi 0 = Ioc 0 x := by ext y; simp [and_comm]
    have key : ∀ b ∈ Ioo 0 (m (Ioi 0)).toReal, q m b ≤ x ↔ b ≤ (m (Ioc 0 x)).toReal := fun b hb => by
      rw [q_le_iff (lt_total hb) hb.1 hx, ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
    rw [e1, ← ENNReal.ofReal_toReal (measure_ne_top m (Ioc 0 x))]
    refine le_antisymm ?_ ?_
    · refine (measure_mono (t := Ioc 0 (m (Ioc 0 x)).toReal) fun b hb => ⟨hb.2.1, (key b hb.2).1 hb.1⟩).trans ?_
      rw [Real.volume_Ioc, sub_zero]
    · refine le_trans (by rw [Real.volume_Ioo, sub_zero]) (measure_mono (s := Ioo 0 (m (Ioc 0 x)).toReal) fun b hb => ?_)
      have h2 : b ∈ Ioo 0 (m (Ioi 0)).toReal := ⟨hb.1, hb.2.trans_le hle⟩
      exact ⟨(key b h2).2 hb.2.le, h2⟩
  · have e1 : Iic x ∩ Ioi 0 = (∅ : Set ℝ) := by
      ext y; simp only [mem_inter_iff, mem_Iic, mem_Ioi, mem_empty_iff_false, iff_false, not_and, not_lt]; intro h; linarith
    rw [e1, measure_empty]
    refine measure_mono_null (t := ∅) (fun b hb => ?_) measure_empty
    exact hx ((q_mem (lt_total hb.2) hb.2.1).1.trans_le hb.1)

/-- **A point chosen by length**: `db` at the point `q b` is the measure itself, and `b` is the length up to the point. -/
theorem quantile (ha : ∀ x, m {x} = 0) {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ b in Ioo 0 (m (Ioi 0)).toReal, f (q m b, b) = ∫⁻ c, if 0 < c then f (c, (m (Ioc 0 c)).toReal) else 0 ∂m := by
  have mq : Measurable (q m) := measurable_q (Ω := ℝ) (μ := fun _ => m) (fun _ => measurable_const) measurable_id
  have mG : Measurable fun c : ℝ => (m (Ioc 0 c)).toReal := ENNReal.measurable_toReal.comp
    (Monotone.measurable fun x y h => measure_mono (Ioc_subset_Ioc_right h))
  have mg : Measurable fun c : ℝ => f (c, (m (Ioc 0 c)).toReal) := hf.comp (measurable_id.prodMk mG)
  have e1 : ∫⁻ b in Ioo 0 (m (Ioi 0)).toReal, f (q m b, b) = ∫⁻ b in Ioo 0 (m (Ioi 0)).toReal, f (q m b, (m (Ioc 0 (q m b))).toReal) :=
    setLIntegral_congr_fun measurableSet_Ioo fun b hb => by
      rw [q_len ha (lt_total hb) hb.1, ENNReal.toReal_ofReal hb.1.le]
  have e2 := lintegral_map (μ := volume.restrict (Ioo 0 (m (Ioi 0)).toReal)) mg mq
  rw [e1, ← e2, map_q, ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun c => ?_
  rw [indicator_apply]; rfl

end One

end CriticalFK.P430
