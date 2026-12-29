import CriticalFK.P1268Window
import CriticalFK.P1268Support
import CriticalFK.P398Scales
import CriticalFK.P511Plan

/-! P1268: dilation of the right and left readouts of the joint main tangent
limits (`P511.Gap8`), without hypotheses. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P1268
open S20

/-- Every shifted level of the logarithmic interval has a depth in the range of
the scale estimates. -/
lemma depth_mem {c : ScaleParameters} {s : ℕ → LargeParameters} (hs : AdmissibleSequence c s)
    {l : ℕ → ℤ} (hl : ∀ᶠ n in atTop, l n ∈ logLevels c (s n)) (h : ℤ) :
    ∀ᶠ n in atTop, Real.log c.shellRatio * (l n + h : ℤ) ∈
      Icc (0 : ℝ) (c.exponents.b * (s n).N + |Real.log c.shellRatio * h|) := by
  obtain ⟨-, -, -, -, -, ha, hb, hR⟩ := P398.valid_facts hs.1
  have hg : 0 < Real.log (c.shellRatio : ℝ) := Real.log_pos (by exact_mod_cast hR)
  have hN : Tendsto (fun n => ((s n).N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hs.2.2.2.1
  filter_upwards [hl, hN.eventually_ge_atTop |Real.log c.shellRatio * h|] with n hn h1
  obtain ⟨h2, h3⟩ := Finset.mem_Icc.mp hn
  have h4 := (div_le_iff₀ hg).mp (Int.ceil_le.mp h2)
  have h5 := (le_div_iff₀ hg).mp (Int.le_floor.mp h3)
  have hN0 : (0 : ℝ) ≤ (s n).N := Nat.cast_nonneg _
  have h6 := neg_abs_le (Real.log c.shellRatio * h)
  have h7 := le_abs_self (Real.log c.shellRatio * h)
  push_cast
  constructor <;> nlinarith

/-- The time unit diverges, one more level divides it by `R`, and the ratio of
the perimeter units tends to `R`. -/
lemma units_shift {c : ScaleParameters} {s : ℕ → LargeParameters} (hs : AdmissibleSequence c s)
    {l : ℕ → ℤ} (hl : ∀ᶠ n in atTop, l n ∈ logLevels c (s n)) (h : ℤ) :
    Tendsto (fun n => tangentTime (s n) (Real.log c.shellRatio * (l n + h : ℤ))) atTop atTop ∧
    (∀ n, tangentTime (s n) (Real.log c.shellRatio * (l n + (h + 1) : ℤ)) =
      tangentTime (s n) (Real.log c.shellRatio * (l n + h : ℤ)) / c.shellRatio) ∧
    Tendsto (fun n => tangentPerimeter (s n) (Real.log c.shellRatio * (l n + (h + 1) : ℤ)) /
      tangentPerimeter (s n) (Real.log c.shellRatio * (l n + h : ℤ))) atTop
        (𝓝 (c.shellRatio : ℝ)⁻¹) := by
  have hR := (P398.valid_facts hs.1).2.2.2.2.2.2.2
  have hR0 : (0 : ℝ) < c.shellRatio := by exact_mod_cast (by omega : 0 < c.shellRatio)
  have he : ∀ n, Real.log c.shellRatio * (l n + (h + 1) : ℤ) =
      Real.log c.shellRatio * (l n + h : ℤ) + Real.log c.shellRatio := by
    intro n; push_cast; ring
  have hx : Real.exp (-Real.log c.shellRatio) = (c.shellRatio : ℝ)⁻¹ := by
    rw [Real.exp_neg, Real.exp_log hR0]
  have hm := depth_mem hs hl h
  refine ⟨tendsto_atTop.mpr fun M => ?_, fun n => ?_, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  · filter_upwards [hm, P398.logs_large hs |Real.log c.shellRatio * h| M] with n h1 h2
    obtain ⟨h3, h4⟩ := h2 _ h1
    linarith [Real.log_le_sub_one_of_pos h3]
  · rw [he, tangentTime, tangentTime, neg_add, Real.exp_add, hx]
    ring
  · filter_upwards [hm, P398.shifts hs (Real.log c.shellRatio) |Real.log c.shellRatio * h| hε]
      with n h1 h2
    rw [he, Real.dist_eq, ← hx]
    exact (h2 _ h1).1

/-- Two observations of one path at units whose ratio is `R` give the same
state, at every time which is a continuity time of both windows. -/
theorem value_dilate {X : ℕ → IntegerPath} {t : ℕ → ℤ} {r r' P P' : ℕ → ℝ}
    {w w' : TangentRecord} {R : ℝ} (hR : 0 < R) (hr : Tendsto r atTop atTop)
    (hrr : ∀ n, r' n = r n / R) (hP : Tendsto (fun n => P' n / P n) atTop (𝓝 R⁻¹))
    (hw : Tendsto (fun n => observeTangent (X n) (t n) (r n) (P n)) atTop (𝓝 w))
    (hw' : Tendsto (fun n => observeTangent (X n) (t n) (r' n) (P' n)) atTop (𝓝 w'))
    (j j' : ℕ) (b : S21.Bit) {σ : ℝ} (h1 : windowInner j' < σ) (h2 : windowInner j < σ / R)
    (hb' : σ ∉ badTimes w' j' b) (hb : σ / R ∉ badTimes w j b) :
    value w' j' b σ = (R : EReal) * value w j b (σ / R) := by
  have hr' : Tendsto r' atTop atTop := by
    simpa only [funext hrr] using hr.atTop_div_const hR
  have hm := floor_ratio σ hr'
  have hm2 : Tendsto (fun n => (⌊σ * r' n⌋ : ℝ) / r n) atTop (𝓝 (σ / R)) := by
    refine (hm.div_const R).congr fun n => ?_
    rw [hrr]; field_simp
  have h3 := reading_tendsto hr' hw' j' b h1 hm hb'
  have h4 := reading_tendsto hr hw j b h2 hm2 hb
  have hq : Tendsto (fun n => ((P n / P' n : ℝ) : EReal)) atTop (𝓝 (R : EReal)) := by
    refine (continuous_coe_real_ereal.tendsto R).comp ?_
    simpa using hP.inv₀ (inv_ne_zero hR.ne')
  have hR1 : (R : EReal) ≠ 0 := by exact_mod_cast hR.ne'
  have h5 := EReal.Tendsto.mul hq h4 (Or.inl hR1) (Or.inl hR1)
    (Or.inl (EReal.coe_ne_bot R)) (Or.inl (EReal.coe_ne_top R))
  refine tendsto_nhds_unique h3 (h5.congr' ?_)
  filter_upwards [hP.eventually_ne (inv_ne_zero hR.ne')] with n hn
  have hPn : P n ≠ 0 := fun h => hn (by rw [h, div_zero])
  rw [← EReal.coe_mul]
  congr 1
  field_simp

lemma frequently_good {S : Set ℝ} (hS : S.Countable) (t : ℝ) :
    (∃ᶠ σ in 𝓝[>] t, σ ∉ S) ∧ ∃ᶠ σ in 𝓝[<] t, σ ∉ S := by
  have hd : Dense Sᶜ := hS.dense_compl ℝ
  constructor
  · rw [frequently_iff]
    intro U hU
    obtain ⟨u, hu, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hU
    obtain ⟨x, hx, hx'⟩ := hd.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr (mem_Ioi.mp hu))
    exact ⟨x, hs hx', hx⟩
  · rw [frequently_iff]
    intro U hU
    obtain ⟨u, hu, hs⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hU
    obtain ⟨x, hx, hx'⟩ := hd.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr (mem_Iio.mp hu))
    exact ⟨x, hs hx', hx⟩

lemma mul_tendsto {α : Type*} {F : Filter α} {R : ℝ} {f : α → EReal} {y : EReal}
    (h : Tendsto f F (𝓝 y)) : Tendsto (fun i => (R : EReal) * f i) F (𝓝 ((R : EReal) * y)) :=
  EReal.Tendsto.const_mul h (Or.inl (EReal.coe_ne_bot R)) (Or.inl (EReal.coe_ne_top R))

/-- Equality at all but countably many times gives equality of the right and of
the left states at every time. -/
theorem value_dilate_all {w w' : TangentRecord} {R : ℝ} (hR : 0 < R) (j j' : ℕ) (b : S21.Bit)
    (h : ∀ σ, windowInner j' < σ → windowInner j < σ / R → σ ∉ badTimes w' j' b →
      σ / R ∉ badTimes w j b → value w' j' b σ = (R : EReal) * value w j b (σ / R))
    {t : ℝ} (h1 : windowInner j' < t) (h2 : windowInner j < t / R) :
    value w' j' b t = (R : EReal) * value w j b (t / R) ∧
      valueLeft w' j' b t = (R : EReal) * valueLeft w j b (t / R) := by
  have hc : (badTimes w' j' b ∪ (fun σ => σ / R) ⁻¹' badTimes w j b).Countable :=
    (badTimes_countable w' j' b).union ((badTimes_countable w j b).preimage
      (div_left_injective₀ hR.ne'))
  have hdc : Tendsto (fun σ : ℝ => σ / R) (𝓝 t) (𝓝 (t / R)) :=
    (continuous_id.div_const R).tendsto t
  have hev : ∀ᶠ σ in 𝓝 t, windowInner j' < σ ∧ windowInner j < σ / R :=
    (eventually_gt_nhds h1).and (hdc.eventually_const_lt h2)
  obtain ⟨hg, hl⟩ := frequently_good hc t
  constructor
  · have hd : Tendsto (fun σ : ℝ => σ / R) (𝓝[>] t) (𝓝[>] (t / R)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hdc.mono_left nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with σ hσ
        exact div_lt_div_of_pos_right hσ hR⟩
    refine tendsto_nhds_unique_of_frequently_eq (value_right w' j' b h1)
      (mul_tendsto ((value_right w j b h2).comp hd)) ?_
    refine (hg.and_eventually (hev.filter_mono nhdsWithin_le_nhds)).mono fun σ hσ => ?_
    exact h σ hσ.2.1 hσ.2.2 (fun h => hσ.1 (Or.inl h)) fun h => hσ.1 (Or.inr h)
  · have hd : Tendsto (fun σ : ℝ => σ / R) (𝓝[<] t) (𝓝[<] (t / R)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hdc.mono_left nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with σ hσ
        exact div_lt_div_of_pos_right hσ hR⟩
    refine tendsto_nhds_unique_of_frequently_eq (value_left w' j' b h1)
      (mul_tendsto ((value_left w j b h2).comp hd)) ?_
    refine (hl.and_eventually (hev.filter_mono nhdsWithin_le_nhds)).mono fun σ hσ => ?_
    exact h σ hσ.2.1 hσ.2.2 (fun h => hσ.1 (Or.inl h)) fun h => hσ.1 (Or.inr h)

/-- The window chosen by `tangentAt` begins before the time. -/
lemma index_inner {t : ℝ} (ht : 0 < t) : windowInner (⌈t⌉₊ + ⌈1 / t⌉₊ + 1) < t := by
  have h2 := Nat.le_ceil (1 / t)
  have h3 : (0 : ℝ) ≤ ⌈t⌉₊ := Nat.cast_nonneg _
  unfold windowInner
  rw [div_lt_comm₀ (by positivity) ht]
  push_cast
  linarith

lemma tangentAt_right (w : TangentRecord) (b : S21.Bit) (t : ℝ) :
    tangentAt w b false t = value w (⌈t⌉₊ + ⌈1 / t⌉₊ + 1) b t := by
  simp [tangentAt, value]

lemma tangentAt_left (w : TangentRecord) (b : S21.Bit) (t : ℝ) :
    tangentAt w b true t = valueLeft w (⌈t⌉₊ + ⌈1 / t⌉₊ + 1) b t := by
  simp [tangentAt, valueLeft]

/-- Dilation of the reconstructed right and left readouts, at every real time. -/
theorem dilation_all (c : ScaleParameters) (buffers : S19.Buffers)
    (s : ℕ → LargeParameters) (interval φ : ℕ → ℕ)
    (μ : Measure (I01.MainTangentArray c.moment)) (hs : AdmissibleSequence c s)
    (hx : I01.IsMainTangentExtraction c buffers s interval φ μ) :
    ∀ᵐ w ∂μ, ∀ a h (t : ℝ) (b : S21.Bit) (left : Bool), 0 < t →
      tangentAt (w (h + 1) a) b left t =
        (c.shellRatio : EReal) * tangentAt (w h a) b left (t / c.shellRatio) := by
  have hR := (P398.valid_facts hs.1).2.2.2.2.2.2.2
  have hR0 : (0 : ℝ) < c.shellRatio := by exact_mod_cast (by omega : 0 < c.shellRatio)
  filter_upwards [extraction_readings c buffers s interval φ μ hx] with w ⟨X, t₀, l, hl, hw⟩
  intro a h t b left ht
  obtain ⟨h1, h2, h3⟩ := units_shift (P511.admissible_comp hs hx.1) hl h
  have h4 := value_dilate_all (w := w h a) (w' := w (h + 1) a) hR0
    (⌈t / c.shellRatio⌉₊ + ⌈1 / (t / c.shellRatio)⌉₊ + 1) (⌈t⌉₊ + ⌈1 / t⌉₊ + 1) b
    (fun σ g1 g2 g3 g4 => value_dilate hR0 h1 h2 h3 (hw h a) (hw (h + 1) a) _ _ b g1 g2 g3 g4)
    (index_inner ht) (index_inner (div_pos ht hR0))
  rw [EReal.coe_coe_eq_natCast] at h4
  cases left
  · rw [tangentAt_right, tangentAt_right]; exact h4.1
  · rw [tangentAt_left, tangentAt_left]; exact h4.2

theorem Gap8_of : CriticalFK.P511.Gap8 := by
  intro c buffers s interval φ μ hs _ hx
  filter_upwards [dilation_all c buffers s interval φ μ hs hx] with w hw
  intro a h t b left ht
  exact hw a h t b left (by exact_mod_cast ht)

end CriticalFK.P1268
