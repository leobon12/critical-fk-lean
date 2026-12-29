import CriticalFK.P34Survival
import CriticalFK.P34Maximal
import MoT.S32L6CG

/-! Pages 207–208: survival and a large maximum together. -/

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
namespace CriticalFK.P34

/-! ### One path -/

/-- `t_j = 2^{-j-1}`. -/
def tj (j : ℕ) : ℝ≥0 := 1 / 2 ^ (j + 1)

lemma tj_pos (j : ℕ) : 0 < tj j := by unfold tj; positivity

lemma tj_mem (j : ℕ) : tj j ∈ dy := mem_iUnion.2 ⟨j + 1, 1, by simp [tj]⟩

lemma tj_succ (j : ℕ) : tj (j + 1) + tj (j + 1) = tj j := by
  unfold tj; rw [pow_succ 2 (j + 1)]; field_simp; norm_num

lemma tendsto_tj : Tendsto tj atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (1 / 2 : ℝ≥0) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one zero_le (by rw [div_lt_one (by norm_num)]; norm_num)
  refine (h.comp (tendsto_add_atTop_nat 1)).congr fun n => ?_
  simp [tj]

/-- The dyadic block of a time in `(0,1]`. -/
lemma exists_block {s : ℝ≥0} (h0 : 0 < s) (h1 : s ≤ 1) : ∃ j, tj j ≤ s ∧ s ≤ tj j + tj j := by
  have hex : ∃ j, tj j ≤ s := (tendsto_tj.eventually_le_const h0).exists
  classical
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
  · rw [h]; refine h1.trans (le_of_eq ?_)
    unfold tj; norm_num
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    have := Nat.find_min hex (m := k) (by omega)
    rw [hk, Nat.succ_eq_add_one, tj_succ]
    exact (not_le.1 this).le

/-- Small oscillations in every dyadic block bound the maximum. -/
lemma max_le_of_blocks {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (h0 : x 0 = 0) {ρ z : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ < 1) (h : ∀ j, ∀ s ≤ tj j, |x (tj j + s) - x (tj j)| ≤ (1 - ρ) * z * ρ ^ j)
    (hz : 0 ≤ z) : S22.pathMaximum x 1 ≤ z := by
  have step (j : ℕ) : |x (tj j)| ≤ (1 - ρ) * z * ρ ^ (j + 1) + |x (tj (j + 1))| := by
    have := h (j + 1) (tj (j + 1)) le_rfl
    rw [tj_succ] at this
    have h2 := abs_sub_abs_le_abs_sub (x (tj j)) (x (tj (j + 1)))
    linarith
  have hmono : Monotone fun j => |x (tj j)| - z * ρ ^ (j + 1) := by
    refine monotone_nat_of_le_succ fun j => ?_
    have := step j
    have e : (1 - ρ) * z * ρ ^ (j + 1) = z * ρ ^ (j + 1) - z * ρ ^ (j + 1 + 1) := by ring
    rw [e] at this
    linarith
  have hlim : Tendsto (fun j => |x (tj j)| - z * ρ ^ (j + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j => x (tj j)) atTop (𝓝 (x 0)) := by
      have : ContinuousWithinAt x (Ioi 0) 0 := hx.isRightContinuous 0
      exact this.tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨tendsto_tj, Eventually.of_forall fun j => tj_pos j⟩)
    have h2 := ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hρ1).comp
      (tendsto_add_atTop_nat 1)).const_mul z
    have h3 := h1.abs.sub h2
    simpa [h0] using h3
  have hpt (j : ℕ) : |x (tj j)| ≤ z * ρ ^ (j + 1) := by
    have := hmono.ge_of_tendsto hlim j
    linarith
  refine csSup_le ⟨|x 0|, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_
  rintro _ ⟨s, hs, rfl⟩
  dsimp only
  rcases eq_or_ne s 0 with rfl | hs0
  · rw [h0, abs_zero]; exact hz
  obtain ⟨j, h1, h2⟩ := exists_block (pos_iff_ne_zero.2 hs0) hs.2
  have h3 := h j (s - tj j) (tsub_le_iff_left.2 h2)
  rw [add_tsub_cancel_of_le h1] at h3
  have h4 := abs_sub_abs_le_abs_sub (x s) (x (tj j))
  have h5 := hpt j
  have h6 : ρ ^ j ≤ 1 := pow_le_one₀ hρ.le hρ1.le
  have h7 : (1 - ρ) * z * ρ ^ j + z * ρ ^ (j + 1) = z * ρ ^ j := by ring
  nlinarith

/-! ### Independence -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Y : ℝ≥0 → Ω → ℝ}

/-- Survival up to `t` and the increments after `t` are independent. -/
lemma past_future (hm : ∀ t, Measurable (Y t)) (h0 : ∀ ω, Y 0 ω = 0) (hY : MoT.Lev.IsLevy Y μ)
    (t : ℝ≥0) (u b : ℝ) :
    μ ({ω | ∀ s ∈ dy, s ≤ t → -u ≤ Y s ω} ∩
        {ω | ∃ s ∈ dy, s ≤ t ∧ b < |Y (t + s) ω - Y t ω|}) =
      μ {ω | ∀ s ∈ dy, s ≤ t → -u ≤ Y s ω} *
        μ {ω | ∃ s ∈ dy, s ≤ t ∧ b < |Y (t + s) ω - Y t ω|} := by
  have hi := MoT.S32L6C.indep_past hm (ae_of_all _ h0) hY.indep t
  refine (Indep_iff _ _ _).1 hi _ _ ?_ ?_
  · have : {ω | ∀ s ∈ dy, s ≤ t → -u ≤ Y s ω} = ⋂ s ∈ dy, ⋂ (_ : s ≤ t), {ω | -u ≤ Y s ω} := by
      ext ω; simp
    rw [this]
    refine .biInter countable_dy fun s _ => .iInter fun hs => ?_
    have h1 : Measurable[⨆ s : Iic t, MeasurableSpace.comap (Y s) inferInstance] (Y s) :=
      Measurable.of_comap_le (le_iSup (fun s : Iic t =>
        MeasurableSpace.comap (Y s) inferInstance) ⟨s, hs⟩)
    exact h1 measurableSet_Ici
  · refine ⟨{x | ∃ s ∈ dy, s ≤ t ∧ b < |x s|}, ?_, rfl⟩
    have : {x : ℝ≥0 → ℝ | ∃ s ∈ dy, s ≤ t ∧ b < |x s|} =
        ⋃ s ∈ dy, ⋃ (_ : s ≤ t), {x | b < |x s|} := by
      ext x; simp only [mem_iUnion, exists_prop, mem_ofPred_eq]
    rw [this]
    exact .biUnion countable_dy fun s _ => .iUnion fun _ =>
      measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_pi_apply s))

/-! ### The joint tail -/

/-- The joint bound with an abstract survival estimate. -/
theorem joint_tail (hm : ∀ t, Measurable (Y t)) (hc : ∀ ω, IsCadlag fun t => Y t ω)
    (h0 : ∀ ω, Y 0 ω = 0) (hY : MoT.Lev.IsLevy Y μ) {c : ℝ≥0}
    (hlaw : ∀ t, μ.map (Y t) = cauchyMeasure 0 (c * t)) {l C u z : ℝ} (hl1 : l < 1) (hC : 0 < C)
    (hu : 0 < u) (hz : 0 < z)
    (hsurv : ∀ t : ℝ≥0, 0 < t →
      μ {ω | S22.pathSurvives (fun s => Y s ω) t u} ≤ ENNReal.ofReal (C * (u / t) ^ l)) :
    μ {ω | S22.pathSurvives (fun s => Y s ω) 1 u ∧ z < S22.pathMaximum (fun s => Y s ω) 1} ≤
      ENNReal.ofReal (C * 16 * c / (1 - (2 : ℝ) ^ (-((1 - l) / 2))) ^ 2 * (u ^ l / z)) := by
  set η : ℝ := (1 - l) / 2 with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  set ρ : ℝ := (2 : ℝ) ^ (-η) with hρd
  have hρ : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h1ρ : 0 < 1 - ρ := by linarith
  let S : ℕ → Set Ω := fun j => {ω | ∀ s ∈ dy, s ≤ tj j → -u ≤ Y s ω}
  let O : ℕ → Set Ω := fun j =>
    {ω | ∃ s ∈ dy, s ≤ tj j ∧ (1 - ρ) * z * ρ ^ j < |Y (tj j + s) ω - Y (tj j) ω|}
  have hcover : {ω | S22.pathSurvives (fun s => Y s ω) 1 u ∧
      z < S22.pathMaximum (fun s => Y s ω) 1} ⊆ ⋃ j, S j ∩ O j := by
    rintro ω ⟨h1, h2⟩
    by_contra hne
    refine absurd h2 (not_lt.2 (max_le_of_blocks (hc ω) (h0 ω) hρ hρ1 (fun j s hs => ?_) hz.le))
    have hSj : ω ∈ S j := fun s _ hs => h1 s ⟨zero_le, hs.trans (by
      unfold tj; rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num))⟩
    have hOj : ω ∉ O j := fun h => hne (mem_iUnion.2 ⟨j, hSj, h⟩)
    have hcad : IsCadlag fun s => |Y (tj j + s) ω - Y (tj j) ω| := by
      have := (levy_shift hY hc (tj j))
      have hsh : IsCadlag fun s => Y (tj j + s) ω - Y (tj j) ω := by
        refine ⟨fun s => ?_, fun s => ?_⟩
        · have h1 : ContinuousWithinAt (fun r => Y r ω) (Ioi (tj j + s)) (tj j + s) :=
            (hc ω).isRightContinuous _
          have h2 : Tendsto (fun r : ℝ≥0 => tj j + r) (𝓝[>] s) (𝓝[>] (tj j + s)) :=
            tendsto_nhdsWithin_iff.2 ⟨((continuous_const_add (tj j)).tendsto s).mono_left
              nhdsWithin_le_nhds,
              eventually_nhdsWithin_of_forall fun r hr => add_lt_add_right hr (tj j)⟩
          exact (h1.tendsto.comp h2).sub_const _
        · obtain ⟨l, hl⟩ := (hc ω).tendsto_nhdsLT (tj j + s)
          have h2 : Tendsto (fun r : ℝ≥0 => tj j + r) (𝓝[<] s) (𝓝[<] (tj j + s)) :=
            tendsto_nhdsWithin_iff.2 ⟨((continuous_const_add (tj j)).tendsto s).mono_left
              nhdsWithin_le_nhds,
              eventually_nhdsWithin_of_forall fun r hr => add_lt_add_right hr (tj j)⟩
          exact ⟨l - Y (tj j) ω, (hl.comp h2).sub_const _⟩
      exact hsh.continuous_comp continuous_abs
    refine (le_sup hcad hs).trans (sup_le_dyadic hcad (tj_mem j) fun r hr hrj => ?_)
    by_contra hlt
    exact hOj ⟨r, hr, hrj, not_le.1 hlt⟩
  -- one block
  have hblock (j : ℕ) : μ (S j ∩ O j) ≤
      ENNReal.ofReal (C * 16 * c / (1 - ρ) * (u ^ l / z) * ρ ^ j) := by
    have e1 : μ (S j ∩ O j) = μ (S j) * μ (O j) := past_future hm h0 hY (tj j) u _
    have htp : (0 : ℝ) < tj j := NNReal.coe_pos.2 (tj_pos j)
    have hS : μ (S j) ≤ ENNReal.ofReal (C * (u / tj j) ^ l) := by
      refine (measure_mono fun ω hω => ?_).trans (hsurv _ (tj_pos j))
      intro s hs
      have hcad : IsCadlag fun s => -Y s ω := (hc ω).continuous_comp continuous_neg
      have := (le_sup hcad hs.2).trans (sup_le_dyadic hcad (tj_mem j) (b := u) fun r hr hrj => by
        have := hω r hr hrj; linarith)
      linarith
    have hZlaw (s : ℝ≥0) : μ.map (fun ω => Y (tj j + s) ω - Y (tj j) ω) =
        cauchyMeasure 0 (c * s) := by
      have := (hY.stat (tj j) (tj j + s) le_self_add).map_eq
      rw [add_tsub_cancel_left, hlaw] at this
      exact this
    have hO : μ (O j) ≤ ENNReal.ofReal (16 * c * tj j / ((1 - ρ) * z * ρ ^ j)) :=
      maximal (Y := fun s ω => Y (tj j + s) ω - Y (tj j) ω) (fun s => (hm _).sub (hm _))
        (fun ω => by simp) (levy_shift hY hc (tj j)) hZlaw (tj j) (by positivity)
    rw [e1]
    refine (mul_le_mul' hS hO).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    -- `t_j^(1-l) = ρ^(2(j+1))`
    have e2 : (tj j : ℝ) = ((2 : ℝ) ^ (j + 1))⁻¹ := by simp [tj]
    have e3 : (tj j : ℝ) ^ (1 - l) = ρ ^ (2 * (j + 1)) := by
      rw [e2, Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_neg (by norm_num), hρd, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1; push_cast; rw [hη]; ring
    have e4 : (tj j : ℝ) = (tj j : ℝ) ^ (1 - l) * (tj j : ℝ) ^ l := by
      rw [← Real.rpow_add htp]; simp
    have hρj : 0 < ρ ^ j := by positivity
    have htl : 0 < (tj j : ℝ) ^ l := by positivity
    have e5 : C * (u / tj j) ^ l * (16 * c * tj j / ((1 - ρ) * z * ρ ^ j)) =
        C * 16 * c / (1 - ρ) * (u ^ l / z) * (ρ ^ (2 * (j + 1)) / ρ ^ j) := by
      rw [Real.div_rpow hu.le htp.le]
      nth_rewrite 2 [e4]
      rw [e3]; field_simp
    rw [e5]
    have hle : ρ ^ (2 * (j + 1)) / ρ ^ j ≤ ρ ^ j := by
      rw [div_le_iff₀ hρj, ← pow_add]
      exact pow_le_pow_of_le_one hρ.le hρ1.le (by omega)
    have : 0 ≤ C * 16 * c / (1 - ρ) * (u ^ l / z) := by positivity
    exact mul_le_mul_of_nonneg_left hle this
  refine (measure_mono hcover).trans ((measure_iUnion_le _).trans
    ((ENNReal.tsum_le_tsum hblock).trans ?_))
  have hsum := (hasSum_geometric_of_lt_one hρ.le hρ1).mul_left
    (C * 16 * c / (1 - ρ) * (u ^ l / z))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hsum.summable, hsum.tsum_eq]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  field_simp

end CriticalFK.P34
