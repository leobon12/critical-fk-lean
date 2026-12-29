import CriticalFK.P1490Lower
import CriticalFK.P1817Window
import CriticalFK.P514

/-! P1490, eighth part: the lower bound for the ordinary weight, summed over a window of perimeters,
and its total mass. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1490
open I01 S03 P579

/-- The volume is of the usual order. -/
def Mid (a A : ℝ) {p : ℕ} (D : Disk p) : Prop := a ≤ v p * diskVolume D ∧ v p * diskVolume D ≤ A

/-- The share of the perimeters `(k,l)` in an integral over the code. -/
def share (Q : ℝ) (F : P191.CutCode → ℝ≥0∞) (k l : ℕ) : ℝ≥0∞ :=
  if 0 < k ∧ centralWindow k l then
    ENNReal.ofReal (perimeterDensity Q k * ringKernel k l) * ∫⁻ q, F ⟨(k,l), q⟩ ∂ringFillings k l else 0

theorem share_sum (red : Bool) (Q : ℝ) (F : P191.CutCode → ℝ≥0∞) :
    ∑' p : ℕ, ∑' s : ℕ, (bif red then share Q F s p else share Q F p s) =
      ∫⁻ c, F c ∂P659.codeIntensity Q := by
  rw [code_integral]
  cases red
  · rfl
  · exact ENNReal.tsum_comm

/-- One pair of perimeters. -/
theorem share_ge {Q c₀ e : ℝ} {p s : ℕ} (hp : 0 < p) (hm : Mate p s) (he0 : 0 ≤ e)
    (he : ∀ k, p ≤ k → k ≤ 2 * p → e ≤ perimeterDensity Q k) {a A a' A' : ℝ}
    (hc : ∀ V W : ℕ, a ≤ v p * V → v p * V ≤ A → a' ≤ v s * W → v s * W ≤ A' →
      c₀ ≤ (V:ℝ) * W / (V + W + (p + s : ℕ)) ^ 2)
    (hs : ENNReal.ofReal (1/2) ≤ criticalDisk s {E | Mid a' A' E}) (red : Bool) (G : S08.Filling → ℝ≥0∞) :
    ENNReal.ofReal e * ENNReal.ofReal (ringKernel p s) * (ENNReal.ofReal c₀ *
      (∫⁻ D, (if Mid a A D then G ⟨p, D⟩ else 0) ∂criticalDisk p) * ENNReal.ofReal (1/2)) ≤
      bif red then share Q (fun c => low c * G (codeDisk red c)) s p
        else share Q (fun c => low c * G (codeDisk red c)) p s := by
  have hK : 0 ≤ ringKernel p s := by unfold ringKernel; positivity
  have h2 : ∫⁻ E, (if Mid a' A' E then 1 else 0) ∂criticalDisk s = criticalDisk s {E | Mid a' A' E} := by
    rw [← lintegral_indicator_one .of_discrete]; rfl
  have h1 : ∫⁻ D, ENNReal.ofReal c₀ * (if Mid a A D then G ⟨p, D⟩ else 0) ∂criticalDisk p =
      ENNReal.ofReal c₀ * ∫⁻ D, (if Mid a A D then G ⟨p, D⟩ else 0) ∂criticalDisk p :=
    lintegral_const_mul _ .of_discrete
  have key : ∀ (D : Disk p) (E : Disk s) (x : ℝ≥0∞), (Mid a A D → Mid a' A' E → ENNReal.ofReal c₀ ≤ x) →
      ENNReal.ofReal c₀ * (if Mid a A D then G ⟨p, D⟩ else 0) * (if Mid a' A' E then 1 else 0) ≤
        x * G ⟨p, D⟩ := by
    intro D E x hx
    by_cases hD : Mid a A D
    · by_cases hE : Mid a' A' E
      · rw [ite_eq_left hD, ite_eq_left hE, mul_one]; exact mul_le_mul_left (hx hD hE) _
      · rw [ite_eq_right hE, mul_zero]; exact bot_le
    · rw [ite_eq_right hD, mul_zero, zero_mul]; exact bot_le
  cases red
  · change _ ≤ share Q (fun c => low c * G (codeDisk false c)) p s
    rw [share, ite_eq_left (show 0 < p ∧ centralWindow p s from ⟨hp, hm.2⟩)]
    refine mul_le_mul' ?_ ?_
    · rw [← ENNReal.ofReal_mul he0]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (he p le_rfl (by omega)) hK)
    · refine le_trans ?_ (fill_ge (fun c => low c * G (codeDisk false c))
        (fun D => ENNReal.ofReal c₀ * if Mid a A D then G ⟨p, D⟩ else 0)
        (fun E => if Mid a' A' E then 1 else 0) fun w D E => key D E _ fun hD hE => ?_)
      · rw [h1, h2]; exact mul_le_mul_right hs _
      · exact ENNReal.ofReal_le_ofReal (hc _ _ hD.1 hD.2 hE.1 hE.2)
  · change _ ≤ share Q (fun c => low c * G (codeDisk true c)) s p
    rw [share, ite_eq_left (show 0 < s ∧ centralWindow s p from ⟨lt_of_lt_of_le hp hm.1, hm.swap⟩)]
    refine mul_le_mul' ?_ ?_
    · rw [← ENNReal.ofReal_mul he0, P1817.ring_symm p s]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (he s hm.1 (hm.le hp)) hK)
    · refine le_trans ?_ (fill_ge (fun c => low c * G (codeDisk true c))
        (fun E => if Mid a' A' E then 1 else 0)
        (fun D => ENNReal.ofReal c₀ * if Mid a A D then G ⟨p, D⟩ else 0) fun w E D => ?_)
      · rw [h1, h2, mul_comm]; exact mul_le_mul_left hs _
      · rw [mul_comm]
        refine key D E _ fun hD hE => ENNReal.ofReal_le_ofReal ?_
        refine (hc _ _ hD.1 hD.2 hE.1 hE.2).trans (le_of_eq ?_)
        change _ = (diskVolume E : ℝ) * diskVolume D / (diskVolume E + diskVolume D + (s + p : ℕ)) ^ 2
        rw [add_comm s p, mul_comm (diskVolume E : ℝ), add_comm (diskVolume E : ℝ)]

/-- **Lower bound on a window of perimeters.** -/
theorem window_ge {a A α β : ℝ} (ha : 0 < a) (hA : 0 < A) (hα : 0 < α) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ Q : ℝ in atTop, ∀ (red : Bool) (S : Finset ℕ),
      (∀ p ∈ S, α * Q ≤ p ∧ p ≤ β * Q) → ∀ G : S08.Filling → ℝ≥0∞,
        ∑ p ∈ S, ENNReal.ofReal (c / Q) * ∫⁻ D, (if Mid a A D then G ⟨p, D⟩ else 0) ∂criticalDisk p ≤
          ∫⁻ x, ordinaryWeight Q x * G (zDisk red x) ∂palmSource := by
  obtain ⟨a', A', ha', hA', hmid⟩ := P1782.middle
  obtain ⟨c₀, hc₀, hratio⟩ := ratio_ge ha ha' hA hA'
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hratio.and (mate_mass.and (eventually_gt_atTop 0)))
  obtain ⟨N', hN'⟩ := eventually_atTop.1 hmid
  set e := Real.exp (-(2 * β) - 1 / α) with he
  have he0 : 0 < e := Real.exp_pos _
  refine ⟨e * c₀ / 4, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop ((max N N' : ℕ) / α)] with Q hQ hQN red S hS G
  have hlow : ∫⁻ c, low c * G (codeDisk red c) ∂P659.codeIntensity Q ≤
      ∫⁻ x, ordinaryWeight Q x * G (zDisk red x) ∂palmSource := by
    refine (ordinary_ge Q fun c => G (codeDisk red c)).trans (le_of_eq (lintegral_congr fun x => ?_))
    by_cases h : palmWeight Q x = 0
    · have : ordinaryWeight Q x = 0 := le_antisymm ((P514.ordinaryWeight_le Q x).trans h.le) bot_le
      rw [this, zero_mul, zero_mul]
    · rw [zDisk_code red h]
  refine le_trans ?_ hlow
  rw [← share_sum red]
  refine le_trans (Finset.sum_le_sum fun p hp => ?_) (ENNReal.sum_le_tsum S)
  obtain ⟨p1, p2⟩ := hS p hp
  have p3 : max N N' ≤ p := by
    have : ((max N N' : ℕ) : ℝ) ≤ p := by
      rw [div_le_iff₀ hα] at hQN; linarith
    exact_mod_cast this
  obtain ⟨n1, n2, n3⟩ := hN p ((le_max_left _ _).trans p3)
  set I := ∫⁻ D, (if Mid a A D then G ⟨p, D⟩ else 0) ∂criticalDisk p
  calc ENNReal.ofReal (e * c₀ / 4 / Q) * I
      = ENNReal.ofReal (1/2) * (ENNReal.ofReal (e / Q) * (ENNReal.ofReal c₀ * I * ENNReal.ofReal (1/2))) := by
        have : e * c₀ / 4 / Q = 1/2 * (e / Q) * (c₀ * (1/2)) := by ring
        rw [this, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_mul hc₀.le]
        ring
    _ ≤ (∑' s : ℕ, if Mate p s then ENNReal.ofReal (ringKernel p s) else 0) *
          (ENNReal.ofReal (e / Q) * (ENNReal.ofReal c₀ * I * ENNReal.ofReal (1/2))) := mul_le_mul_left n2 _
    _ = ∑' s : ℕ, (if Mate p s then ENNReal.ofReal (ringKernel p s) else 0) *
          (ENNReal.ofReal (e / Q) * (ENNReal.ofReal c₀ * I * ENNReal.ofReal (1/2))) := ENNReal.tsum_mul_right.symm
    _ ≤ _ := by
        refine ENNReal.tsum_le_tsum fun s => ?_
        split_ifs with hm
        · refine le_trans (le_of_eq ?_) (share_ge (Q := Q) (c₀ := c₀) (e := e / Q) n3 hm (by positivity)
            (fun k k1 k2 => density_ge hα hQ p1 p2 k1 k2) (n1 s hm.1 (hm.le n3))
            (hN' s (((le_max_right _ _).trans p3).trans hm.1)) red G)
          ring
        · rw [zero_mul]; exact bot_le

/-- The weight of the first perimeters `k ≤ K`, and the whole weight. -/
theorem weight_le {Q : ℝ} (T : Set ℕ) :
    ∫⁻ x, ordinaryWeight Q x * (if palmBlue x ∈ T then 1 else 0) ∂palmSource ≤
      ∑' k : ℕ, if k ∈ T then ENNReal.ofReal (perimeterDensity Q k) * 2 else 0 := by
  calc _ ≤ ∫⁻ x, palmWeight Q x * (if (P659.readCode x).1.1 ∈ T then 1 else 0) ∂palmSource := by
        refine lintegral_mono fun x => ?_
        by_cases h : palmWeight Q x = 0
        · have : ordinaryWeight Q x = 0 := le_antisymm ((P514.ordinaryWeight_le Q x).trans h.le) bot_le
          simp only [this, zero_mul]; exact bot_le
        · have e := congrArg Prod.fst (P659.readCode_perimeters P505.ring_law h)
          simp only [e]
          exact mul_le_mul_left (P514.ordinaryWeight_le Q x) _
    _ = ∫⁻ c, (if c.1.1 ∈ T then 1 else 0) ∂P659.codeIntensity Q := by
        have hm : Measurable fun x => (if (P659.readCode x).1.1 ∈ T then (1:ℝ≥0∞) else 0) :=
          (Measurable.of_discrete (f := fun c : P191.CutCode => if c.1.1 ∈ T then (1:ℝ≥0∞) else 0)).comp
            P659.readCode_measurable
        rw [← P659.weighted_readCode P505.ring_law, lintegral_map .of_discrete P659.readCode_measurable,
          lintegral_withDensity_eq_lintegral_mul _ (P659.palmWeight_measurable Q) hm]
        rfl
    _ ≤ _ := by
        rw [code_integral]
        refine ENNReal.tsum_le_tsum fun k => ?_
        by_cases hk : k ∈ T
        · rw [ite_eq_left hk, ← P659.ring_mass k, ← ENNReal.tsum_mul_left]
          refine ENNReal.tsum_le_tsum fun l => ?_
          have : IsProbabilityMeasure (ringFillings k l) := (P505.ring_law.2.2.2 k l).2.2
          simp only [hk, ite_true, lintegral_const, measure_univ, mul_one]
          rw [← ENNReal.ofReal_mul (P659.density_nonneg Q k)]
          split_ifs
          · exact le_rfl
          · exact bot_le
        · simp [hk]

theorem weight_total {Q : ℝ} (hQ : 1 ≤ Q) : ∫⁻ x, ordinaryWeight Q x ∂palmSource ≤ 4 := by
  have h := weight_le (Q := Q) univ
  simp only [mem_univ, ite_true, mul_one] at h
  refine h.trans ?_
  rw [ENNReal.tsum_mul_right]
  calc _ ≤ (2:ℝ≥0∞) * 2 := mul_le_mul_left ((ENNReal.tsum_le_tsum fun k =>
        P1817.density_le (by linarith) le_rfl).trans (P1817.geo_sum hQ)) _
    _ = 4 := by norm_num

end CriticalFK.P1490

#print axioms CriticalFK.P1490.window_ge
#print axioms CriticalFK.P1490.weight_total
