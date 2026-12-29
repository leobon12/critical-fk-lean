import CriticalFK.P287Mass
import CriticalFK.P287Main

/-! P287, 7: **Q4, one bead dominates**. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P287
open CriticalFK.S41

/-! ## Bounds for one length -/

theorem coef_le (h1 : Q3_lengths) (h2 : Q3_limit) :
    ∀ᶠ γ in limB, ∀ s, ENNReal.ofReal (2 / γ) * mom γ 2 (len γ s) ≤ ENNReal.ofReal 2 := by
  have h : ∀ s, ∀ᶠ γ in limB, ENNReal.ofReal (2 / γ) * mom γ 2 (len γ s) ≤ ENNReal.ofReal 2 := fun s => by
    have t1 : Tendsto (fun γ : ℝ => 2 / γ) limB (𝓝 (2 / 2)) :=
      ((tendsto_const_nhds (x := (2 : ℝ))).div tendsto_id (by norm_num)).mono_left (limB_le.trans lim2_le)
    have t2 := t1.mul ((mom_len_one h1 h2 s).mono_left limB_le)
    filter_upwards [below_lim, t2 (Iic_mem_nhds (show (2 / 2 * 1 : ℝ) < 2 by norm_num))] with γ hγ h3
    have := near_pos (below_near hγ)
    rw [← ENNReal.ofReal_toReal (mom_lt h1 beadW_two (below_near hγ) s).ne, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal h3
  filter_upwards [h .left, h .right] with γ h3 h4 s
  cases s <;> assumption

variable {γ : ℝ}

theorem bead_Icc (h1 : Q3_lengths) (hγ : NearBelow γ) (s : Side) (hc : ENNReal.ofReal (2 / γ) * mom γ 2 (len γ s) ≤ ENNReal.ofReal 2)
    (ha : rate γ 2 ≤ 1) {x₀ x y : ℝ} (h0 : 0 < x₀) (h01 : x₀ ≤ 1) (hx : x₀ ≤ x) (hxy : x ≤ y) :
    beadLaw γ 2 {h | len γ s h ∈ Icc (ENNReal.ofReal x) (ENNReal.ofReal y)} ≤ ENNReal.ofReal (2 * ((y - x) * (x₀ ^ 2)⁻¹)) := by
  have hs : MeasurableSet (Icc (ENNReal.ofReal x) (ENNReal.ofReal y)) := measurableSet_Icc
  have h := lint_hom (near_pos (below_near hγ)) (hom_len γ s) (shape_pos h1 beadW_two (below_near hγ) s)
    (F := (Icc (ENNReal.ofReal x) (ENNReal.ofReal y)).indicator 1) (measurable_one.indicator hs)
  rw [show (fun h => (Icc (ENNReal.ofReal x) (ENNReal.ofReal y)).indicator (1 : ℝ≥0∞ → ℝ≥0∞) (len γ s h)) =
    (len γ s ⁻¹' Icc (ENNReal.ofReal x) (ENNReal.ofReal y)).indicator 1 from rfl, lintegral_indicator_one (measurable_len γ s hs)] at h
  refine (le_of_eq h).trans ?_
  rw [ENNReal.ofReal_mul (by norm_num)]
  refine mul_le_mul' hc ?_
  have hr := rate_two_pos hγ
  calc _ ≤ ∫⁻ z in Ioi (0 : ℝ), (Icc x y).indicator (fun _ => ENNReal.ofReal ((x₀ ^ 2)⁻¹)) z := by
        refine setLIntegral_mono' measurableSet_Ioi fun z hz => ?_
        have hz0 : (0 : ℝ) < z := hz
        by_cases h3 : ENNReal.ofReal z ∈ Icc (ENNReal.ofReal x) (ENNReal.ofReal y)
        · have h4 : z ∈ Icc x y := ⟨(ENNReal.ofReal_le_ofReal_iff hz0.le).1 h3.1, (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 h3.2⟩
          rw [indicator_of_mem h3, indicator_of_mem h4, Pi.one_apply, one_mul]
          refine ENNReal.ofReal_le_ofReal ?_
          have h5 : z ^ (-1 - rate γ 2) ≤ x₀ ^ (-1 - rate γ 2) := Real.rpow_le_rpow_of_nonpos h0 (hx.trans h4.1) (by linarith)
          have h6 : x₀ ^ (-1 - rate γ 2) ≤ x₀ ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge h0 h01 (by linarith)
          refine (h5.trans h6).trans (le_of_eq ?_)
          rw [Real.rpow_neg h0.le, Real.rpow_two]
        · rw [indicator_of_notMem h3, zero_mul]; exact zero_le
    _ ≤ ∫⁻ z, (Icc x y).indicator (fun _ => ENNReal.ofReal ((x₀ ^ 2)⁻¹)) z := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = _ := by
        rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc, mul_comm, ENNReal.ofReal_mul (by linarith)]

theorem bead_first (h1 : Q3_lengths) (hγ : NearBelow γ) (s : Side) (hc : ENNReal.ofReal (2 / γ) * mom γ 2 (len γ s) ≤ ENNReal.ofReal 2)
    (ha : rate γ 2 ≤ 1 / 2) {B : ℝ} (hB : 0 < B) :
    ∫⁻ h, (Iic (ENNReal.ofReal B)).indicator id (len γ s h) ∂beadLaw γ 2 ≤ ENNReal.ofReal (4 * (1 + B)) := by
  have h := lint_hom (near_pos (below_near hγ)) (hom_len γ s) (shape_pos h1 beadW_two (below_near hγ) s)
    (F := (Iic (ENNReal.ofReal B)).indicator id) (measurable_id.indicator measurableSet_Iic)
  rw [h, show (4 * (1 + B) : ℝ) = 2 * (2 * (1 + B)) by ring, ENNReal.ofReal_mul (by norm_num)]
  refine mul_le_mul' hc ?_
  have hr := rate_two_pos hγ
  calc _ ≤ ∫⁻ z in Ioi (0 : ℝ), (Ioc 0 B).indicator (fun z => ENNReal.ofReal (z ^ ((1 - rate γ 2) - 1))) z := by
        refine setLIntegral_mono' measurableSet_Ioi fun z hz => ?_
        have hz0 : (0 : ℝ) < z := hz
        by_cases h3 : ENNReal.ofReal z ∈ Iic (ENNReal.ofReal B)
        · have h4 : z ∈ Ioc 0 B := ⟨hz0, (ENNReal.ofReal_le_ofReal_iff hB.le).1 h3⟩
          rw [indicator_of_mem h3, indicator_of_mem h4, id, ← ENNReal.ofReal_mul hz0.le]
          refine le_of_eq (congrArg _ ?_)
          rw [show (1 - rate γ 2 - 1 : ℝ) = 1 + (-1 - rate γ 2) by ring, Real.rpow_add hz0, Real.rpow_one]
        · rw [indicator_of_notMem h3, zero_mul]; exact zero_le
    _ = ENNReal.ofReal (B ^ (1 - rate γ 2) / (1 - rate γ 2)) := by
        rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
          inter_eq_left.2 (show Ioc 0 B ⊆ Ioi 0 from fun z hz => hz.1), lint_head (by linarith) hB.le]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_le_iff₀ (by linarith)]
        have h5 : B ^ (1 - rate γ 2) ≤ 1 + B := by
          rcases le_total B 1 with hb | hb
          · linarith [Real.rpow_le_one hB.le hb (show (0 : ℝ) ≤ 1 - rate γ 2 by linarith)]
          · have := Real.rpow_le_rpow_of_exponent_le hb (show 1 - rate γ 2 ≤ 1 by linarith)
            rw [Real.rpow_one] at this; linarith
        nlinarith

/-! ## The boundary of the square -/

/-- Some length lies between `x` and `y`. -/
def Edge (γ x y : ℝ) : Set HField :=
  {h | len γ .left h ∈ Icc (ENNReal.ofReal x) (ENNReal.ofReal y)} ∪ {h | len γ .right h ∈ Icc (ENNReal.ofReal x) (ENNReal.ofReal y)}

theorem measurableSet_Edge (γ x y : ℝ) : MeasurableSet (Edge γ x y) :=
  (measurable_len γ _ measurableSet_Icc).union (measurable_len γ _ measurableSet_Icc)

theorem edge_le (h1 : Q3_lengths) (hγ : NearBelow γ) (hc : ∀ s, ENNReal.ofReal (2 / γ) * mom γ 2 (len γ s) ≤ ENNReal.ofReal 2)
    (ha : rate γ 2 ≤ 1) {x₀ x y : ℝ} (h0 : 0 < x₀) (h01 : x₀ ≤ 1) (hx : x₀ ≤ x) (hxy : x ≤ y) :
    beadLaw γ 2 (Edge γ x y) ≤ ENNReal.ofReal (4 * ((y - x) * (x₀ ^ 2)⁻¹)) := by
  have hn : 0 ≤ (y - x) * (x₀ ^ 2)⁻¹ := mul_nonneg (by linarith) (by positivity)
  refine (measure_union_le _ _).trans ((add_le_add (bead_Icc h1 hγ _ (hc _) ha h0 h01 hx hxy) (bead_Icc h1 hγ _ (hc _) ha h0 h01 hx hxy)).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

variable {α β ε : ℝ}

/-- Adding small lengths: into the square only from the square or its lower edge. -/
theorem into_sq (hε : 0 < ε) {y : HField} {z : E2} (hz : sm z ≤ ENNReal.ofReal ε) (h : z + two γ y ∈ sq2 α β) :
    two γ y ∈ sq2 α β ∨ y ∈ Edge γ (α - ε) α := by
  have key : ∀ a b : ℝ≥0∞, a ≤ ENNReal.ofReal ε → a + b ∈ Icc (ENNReal.ofReal α) (ENNReal.ofReal β) →
      b ∈ Icc (ENNReal.ofReal α) (ENNReal.ofReal β) ∨ b ∈ Icc (ENNReal.ofReal (α - ε)) (ENNReal.ofReal α) := by
    intro a b ha hab
    rcases le_total (ENNReal.ofReal α) b with hb | hb
    · exact Or.inl ⟨hb, le_add_self.trans hab.2⟩
    · refine Or.inr ⟨?_, hb⟩
      rw [ENNReal.ofReal_sub _ hε.le, tsub_le_iff_left]
      exact hab.1.trans (add_le_add_left ha _)
  rcases key z.1 (len γ .left y) (le_self_add.trans hz) h.1 with h1 | h1
  · rcases key z.2 (len γ .right y) (le_add_self.trans hz) h.2 with h2 | h2
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inr h2)
  · exact Or.inr (Or.inl h1)

/-- Out of the square only from its upper edge. -/
theorem out_sq (hε : 0 < ε) (hεβ : ε ≤ β) {y : HField} {z : E2} (hz : sm z ≤ ENNReal.ofReal ε) (h : two γ y ∈ sq2 α β) :
    z + two γ y ∈ sq2 α β ∨ y ∈ Edge γ (β - ε) β := by
  have key : ∀ a b : ℝ≥0∞, a ≤ ENNReal.ofReal ε → b ∈ Icc (ENNReal.ofReal α) (ENNReal.ofReal β) →
      a + b ∈ Icc (ENNReal.ofReal α) (ENNReal.ofReal β) ∨ b ∈ Icc (ENNReal.ofReal (β - ε)) (ENNReal.ofReal β) := by
    intro a b ha hb
    rcases le_total (ENNReal.ofReal (β - ε)) b with h1 | h1
    · exact Or.inr ⟨h1, hb.2⟩
    · refine Or.inl ⟨hb.1.trans le_add_self, (add_le_add ha h1).trans ?_⟩
      rw [← ENNReal.ofReal_add hε.le (by linarith), add_sub_cancel]
  rcases key z.1 (len γ .left y) (le_self_add.trans hz) h.1 with h1 | h1
  · rcases key z.2 (len γ .right y) (le_add_self.trans hz) h.2 with h2 | h2
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inr h2)
  · exact Or.inr (Or.inl h1)

/-! ## The weights at a shifted point -/

theorem sm_add (z : E2) (y : HField) : (z + two γ y).1 + (z + two γ y).2 = sm z + per γ y := by
  show (z.1 + len γ .left y) + (z.2 + len γ .right y) = (z.1 + z.2) + (len γ .left y + len γ .right y)
  exact add_add_add_comm _ _ _ _

theorem per_fin (hα : 0 < α) (hαβ : α < β) {z : E2} {y : HField} (h : z + two γ y ∈ sq2 α β) :
    sm z + per γ y ≤ ENNReal.ofReal (2 * β) ∧ per γ y ≠ ⊤ := by
  have h1 := (sq2_sum hα hαβ h).2
  rw [sm_add] at h1
  exact ⟨h1, ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_add_self.trans h1)⟩

/-- The set of pairs of small lengths. -/
def Sm (ε : ℝ) : Set E2 := {z | sm z ≤ ENNReal.ofReal ε}
theorem measurableSet_Sm (ε : ℝ) : MeasurableSet (Sm ε) := measurableSet_le measurable_sm measurable_const

theorem smallRest_eq (hα : 0 < α) (hαβ : α < β) (z : E2) (y : HField) :
    smallRest γ α β ε (y, z + two γ y) = {z | z ∈ Sm ε ∧ z + two γ y ∈ sq2 α β}.indicator 1 z := by
  by_cases h : z + two γ y ∈ sq2 α β
  · obtain ⟨-, h2⟩ := per_fin hα hαβ h
    by_cases h3 : z ∈ Sm ε
    · rw [indicator_of_mem (by exact ⟨h3, h⟩), smallRest, indicator_of_mem]; · rfl
      exact ⟨h, by show (z + two γ y).1 + (z + two γ y).2 ≤ _; rw [sm_add]; exact add_le_add_left h3 _⟩
    · rw [indicator_of_notMem (fun h4 => h3 h4.1), smallRest, indicator_of_notMem]
      rintro ⟨-, h4⟩
      change (z + two γ y).1 + (z + two γ y).2 ≤ ENNReal.ofReal ε + per γ y at h4
      rw [sm_add] at h4
      exact h3 ((ENNReal.add_le_add_iff_right h2).1 h4)
  · rw [indicator_of_notMem (fun h4 => h h4.2), smallRest, indicator_of_notMem fun h4 => h h4.1]

theorem bigRest_le (hα : 0 < α) (hαβ : α < β) (z : E2) (y : HField) :
    bigRest γ α β ε (y, z + two γ y) ≤ (Iic (ENNReal.ofReal (2 * β))).indicator id (per γ y) *
      {z : E2 | ENNReal.ofReal ε < sm z ∧ sm z ≤ ENNReal.ofReal (2 * β)}.indicator 1 z := by
  by_cases h : z + two γ y ∈ sq2 α β ∧ ENNReal.ofReal ε + per γ y < (z + two γ y).1 + (z + two γ y).2
  · obtain ⟨h1, h2⟩ := per_fin hα hαβ h.1
    have h3 := h.2
    rw [sm_add] at h3
    have h4 : ENNReal.ofReal ε < sm z := lt_of_add_lt_add_right h3
    rw [indicator_of_mem (show per γ y ∈ Iic (ENNReal.ofReal (2 * β)) from le_add_self.trans h1),
      indicator_of_mem (by exact ⟨h4, le_self_add.trans h1⟩), bigRest, indicator_of_mem (by exact h)]
    simp [per]
  · rw [bigRest, indicator_of_notMem (by exact h)]; exact zero_le

theorem measurable_smallRest (γ α β ε : ℝ) : Measurable (smallRest γ α β ε) := by
  have m : MeasurableSet {q : HField × E2 | sm q.2 ≤ ENNReal.ofReal ε + per γ q.1} :=
    measurableSet_le (measurable_sm.comp measurable_snd) (measurable_const.add ((hom_per γ).meas.comp measurable_fst))
  exact measurable_one.indicator ((measurable_snd (measurableSet_sq2 α β)).inter m)

theorem measurable_bigRest (γ α β ε : ℝ) : Measurable (bigRest γ α β ε) := by
  have m : MeasurableSet {q : HField × E2 | ENNReal.ofReal ε + per γ q.1 < sm q.2} :=
    measurableSet_lt (measurable_const.add ((hom_per γ).meas.comp measurable_fst)) (measurable_sm.comp measurable_snd)
  exact Measurable.indicator ((hom_per γ).meas.comp measurable_fst) ((measurable_snd (measurableSet_sq2 α β)).inter m)

/-! ## The integrals -/

/-- The factor `a^{-2}`. -/
def kk (γ : ℝ) : ℝ≥0∞ := ENNReal.ofReal (rate γ 2 ^ (-2 : ℝ))

theorem lint_count (h1 : Q3_lengths) (hγ : NearBelow γ) {f : D1Bead → ℝ≥0∞} (hf : Measurable f) {g : HField × E2 → ℝ≥0∞} (hg : Measurable g) :
    kk γ * ∫⁻ r, count γ f g r ∂disksUpTo γ = ∫⁻ y, ∫⁻ z, avg γ f y * g (y, z + two γ y) ∂Qm γ ∂beadLaw γ 2 := by
  have := sf_two h1 hγ
  rw [lint_disks hγ (measurable_len γ) hf hg, kk, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun y => ?_
  rw [Qm, lintegral_smul_measure]; rfl

/-- The tail. -/
theorem tail_bound (h1 : Q3_lengths) (hγ : NearBelow γ) (hc : ∀ s, ENNReal.ofReal (2 / γ) * mom γ 2 (len γ s) ≤ ENNReal.ofReal 2)
    (ha : rate γ 2 ≤ 1 / 2) (hα : 0 < α) (hαβ : α < β) {η : ℝ} (hη : 0 ≤ η)
    (hQ : Qm γ {z | ENNReal.ofReal ε < sm z ∧ sm z ≤ ENNReal.ofReal (2 * β)} ≤ ENNReal.ofReal η) :
    ENNReal.ofReal (2 * α) * (kk γ * disksUpTo γ (Tail γ α β ε)) ≤ ENNReal.ofReal (8 * (1 + 2 * β) * η) := by
  have hβ : 0 < β := hα.trans hαβ
  have mc : Measurable (count γ (fun _ => 1) (bigRest γ α β ε)) :=
    measurable_count (measurable_len γ) measurable_const (measurable_bigRest γ α β ε)
  have m3 : MeasurableSet {z : E2 | ENNReal.ofReal ε < sm z ∧ sm z ≤ ENNReal.ofReal (2 * β)} :=
    (measurableSet_lt measurable_const measurable_sm).inter (measurableSet_le measurable_sm measurable_const)
  have := trunk_prob hγ
  have a1 : ENNReal.ofReal (2 * α) * disksUpTo γ (Tail γ α β ε) ≤ ∫⁻ r, count γ (fun _ => 1) (bigRest γ α β ε) r ∂disksUpTo γ :=
    (mul_le_mul_right (measure_mono fun r hr => tail_le hα hαβ hr) _).trans (mul_meas_ge_le_lintegral mc _)
  have a2 : ∀ y, ∫⁻ z, avg γ (fun _ => 1) y * bigRest γ α β ε (y, z + two γ y) ∂Qm γ ≤
      ENNReal.ofReal η * (Iic (ENNReal.ofReal (2 * β))).indicator id (per γ y) := by
    intro y
    have e : avg γ (fun _ => 1) y = 1 := by simp [avg]
    simp only [e, one_mul]
    refine (lintegral_mono fun z => bigRest_le hα hαβ z y).trans ?_
    rw [lintegral_const_mul _ (measurable_one.indicator m3), lintegral_indicator_one m3, mul_comm]
    exact mul_le_mul_left hQ _
  have a3 : ∀ y, (Iic (ENNReal.ofReal (2 * β))).indicator id (per γ y) ≤
      (Iic (ENNReal.ofReal (2 * β))).indicator id (len γ .left y) + (Iic (ENNReal.ofReal (2 * β))).indicator id (len γ .right y) := by
    intro y
    by_cases h : per γ y ∈ Iic (ENNReal.ofReal (2 * β))
    · rw [indicator_of_mem h, indicator_of_mem (show len γ .left y ∈ Iic _ from (show len γ .left y ≤ per γ y from le_self_add).trans h),
        indicator_of_mem (show len γ .right y ∈ Iic _ from (show len γ .right y ≤ per γ y from le_add_self).trans h)]; rfl
    · rw [indicator_of_notMem h]; exact zero_le
  have mi : ∀ s, Measurable fun y => (Iic (ENNReal.ofReal (2 * β))).indicator id (len γ s y) := fun s =>
    (measurable_id.indicator measurableSet_Iic).comp (measurable_len γ s)
  calc ENNReal.ofReal (2 * α) * (kk γ * disksUpTo γ (Tail γ α β ε)) = kk γ * (ENNReal.ofReal (2 * α) * disksUpTo γ (Tail γ α β ε)) := by ring
    _ ≤ kk γ * ∫⁻ r, count γ (fun _ => 1) (bigRest γ α β ε) r ∂disksUpTo γ := mul_le_mul_right a1 _
    _ = _ := lint_count h1 hγ measurable_const (measurable_bigRest γ α β ε)
    _ ≤ ∫⁻ y, ENNReal.ofReal η * ((Iic (ENNReal.ofReal (2 * β))).indicator id (len γ .left y) +
          (Iic (ENNReal.ofReal (2 * β))).indicator id (len γ .right y)) ∂beadLaw γ 2 :=
        lintegral_mono fun y => (a2 y).trans (mul_le_mul_right (a3 y) _)
    _ ≤ ENNReal.ofReal η * (ENNReal.ofReal (4 * (1 + 2 * β)) + ENNReal.ofReal (4 * (1 + 2 * β))) := by
        rw [lintegral_const_mul _ (f := fun y => (Iic (ENNReal.ofReal (2 * β))).indicator id (len γ .left y) +
          (Iic (ENNReal.ofReal (2 * β))).indicator id (len γ .right y)) ((mi _).add (mi _)), lintegral_add_left (mi _)]
        exact mul_le_mul_right (add_le_add (bead_first h1 hγ _ (hc _) ha (by linarith)) (bead_first h1 hγ _ (hc _) ha (by linarith))) _
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hη]
        congr 1; ring

end CriticalFK.P287
