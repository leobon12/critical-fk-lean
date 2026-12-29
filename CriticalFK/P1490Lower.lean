import CriticalFK.P1490Half
import CriticalFK.P1490Marks
import CriticalFK.P1782Volume
import CriticalFK.P1161Area
import CriticalFK.H19Kernel

/-! P1490, seventh part: the ordinary weight puts on every perimeter `p` of order `Q` at least a
constant over `Q` times the critical law of the disk, restricted to volumes of the usual order. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1490
open I01 S03 P579

/-- The disk with the rim of the given colour, read from the code. -/
def codeDisk (red : Bool) (c : P191.CutCode) : S08.Filling :=
  bif red then ⟨c.1.2, c.2.2.2⟩ else ⟨c.1.1, c.2.2.1⟩

theorem cut_filling {x : PalmSample} {pair} (h : embeddedCut (markedLoop x) = some pair) (red : Bool) :
    (cutSide red pair).filling = codeDisk red (P659.readCode x) := by
  unfold embeddedCut at h
  dsimp only at h
  cases hq : selectedCut (markedLoop x)
      (bluePerimeter (ST1.representative (markedLoop x).map) (markedLoop x).loop)
      (redPerimeter (ST1.representative (markedLoop x).map) (markedLoop x).loop) with
  | none => rw [hq] at h; simp only [Bind.bind, Option.bind] at h; contradiction
  | some q =>
    rw [hq] at h
    simp only [Bind.bind, Option.bind] at h
    split at h
    · cases Option.some.inj h
      rw [P659.readCode_of_selected hq]
      cases red <;> rfl
    · contradiction

theorem zDisk_code (red : Bool) {P : ℝ} {x : PalmSample} (h : palmWeight P x ≠ 0) :
    zDisk red x = codeDisk red (P659.readCode x) := by
  obtain ⟨pair, hp⟩ := P505.embeddedCut_exists P505.ring_law (markedLoop x) (P659.weight_support h).1
  unfold zDisk
  rw [hp]
  exact cut_filling hp red

theorem code_integral (Q : ℝ) (F : P191.CutCode → ℝ≥0∞) : ∫⁻ c, F c ∂P659.codeIntensity Q =
    ∑' k : ℕ, ∑' l : ℕ, if 0 < k ∧ centralWindow k l then
      ENNReal.ofReal (perimeterDensity Q k * ringKernel k l) * ∫⁻ q, F ⟨(k,l), q⟩ ∂ringFillings k l else 0 := by
  rw [P659.codeIntensity, lintegral_sum_measure, ENNReal.tsum_prod']
  refine tsum_congr fun k => tsum_congr fun l => ?_
  dsimp only
  split_ifs with h
  · rw [lintegral_smul_measure, lintegral_map .of_discrete .of_discrete, smul_eq_mul]
  · simp

theorem fill_ge {k l : ℕ} (F : P191.CutCode → ℝ≥0∞) (g : Disk k → ℝ≥0∞) (h : Disk l → ℝ≥0∞)
    (H : ∀ w D E, g D * h E ≤ F ⟨(k,l), w, D, E⟩) :
    (∫⁻ D, g D ∂criticalDisk k) * ∫⁻ E, h E ∂criticalDisk l ≤ ∫⁻ q, F ⟨(k,l), q⟩ ∂ringFillings k l := by
  have h1 := P484.volume_limit.1 k
  have h2 := P484.volume_limit.1 l
  have h3 : IsProbabilityMeasure (ringFillings k l) := (P505.ring_law.2.2.2 k l).2.2
  have h4 : IsProbabilityMeasure (independentDisks k l) := by unfold independentDisks; infer_instance
  have h5 : SFinite (ringWordLaw k l) := by unfold ringWordLaw; infer_instance
  have h6 : ringWordLaw k l univ = 1 := by
    have := h3.measure_univ
    rwa [ringFillings, ← univ_prod_univ, Measure.prod_prod,
      measure_univ (μ := independentDisks k l), mul_one] at this
  calc _ = ∫⁻ z : Disk k × Disk l, g z.1 * h z.2 ∂independentDisks k l :=
        (lintegral_prod_mul (Measurable.of_discrete).aemeasurable (Measurable.of_discrete).aemeasurable).symm
    _ = ∫⁻ q : RingWord k l × (Disk k × Disk l), g q.2.1 * h q.2.2 ∂ringFillings k l := by
        rw [ringFillings, lintegral_prod _ (Measurable.of_discrete).aemeasurable]
        simp only [lintegral_const, h6, mul_one]
    _ ≤ _ := lintegral_mono fun q => H q.1 q.2.1 q.2.2

theorem log_small : ∀ᶠ p : ℕ in atTop, Real.log p ^ 2 / p ≤ 1 := by
  have h : Tendsto (fun P : ℝ => Real.log P ^ 2 / P) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  exact (h.comp tendsto_natCast_atTop_atTop).eventually_le_const one_pos

theorem v_compare {p s : ℕ} (hp : 2 ≤ p) (h1 : p ≤ s) (h2 : s ≤ 2 * p) :
    0 < v p ∧ v p / 4 ≤ v s ∧ v s ≤ 4 * v p := by
  have p2 : (2:ℝ) ≤ p := by exact_mod_cast hp
  have p0 : (0:ℝ) < p := by linarith
  have s1 : (p:ℝ) ≤ s := by exact_mod_cast h1
  have s2 : (s:ℝ) ≤ 2 * p := by exact_mod_cast h2
  have s0 : (0:ℝ) < s := by linarith
  have l0 : 0 < Real.log p := Real.log_pos (by linarith)
  have l1 : Real.log p ≤ Real.log s := Real.log_le_log p0 s1
  have l2 : Real.log s ≤ 2 * Real.log p := by
    have a := Real.log_le_log s0 s2
    rw [Real.log_mul (by norm_num) p0.ne'] at a
    have b := Real.log_le_log (by norm_num) p2
    linarith
  unfold v
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    exact mul_le_mul (by gcongr) (by nlinarith) (by positivity) (by positivity)
  · rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    exact mul_le_mul (by nlinarith) (by gcongr) (by positivity) (by positivity)

/-- The two disks have comparable volumes, and the ring is small. -/
theorem ratio_ge {a A a' A' : ℝ} (ha : 0 < a) (ha' : 0 < a') (hA : 0 < A) (hA' : 0 < A') :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ p : ℕ in atTop, ∀ s : ℕ, p ≤ s → s ≤ 2 * p → ∀ V W : ℕ,
      a ≤ v p * V → v p * V ≤ A → a' ≤ v s * W → v s * W ≤ A' →
        c ≤ (V:ℝ) * W / (V + W + (p + s : ℕ)) ^ 2 := by
  refine ⟨a * (a' / 4) / (A + 4 * A' + 3) ^ 2, by positivity, ?_⟩
  filter_upwards [log_small, eventually_ge_atTop 2] with p hl hp s h1 h2 V W v1 v2 v3 v4
  obtain ⟨x0, x1, x2⟩ := v_compare hp h1 h2
  have p0 : (0:ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hp1 : v p * p ≤ 1 := by
    have : v p * p = Real.log p ^ 2 / p := by unfold v; field_simp
    rw [this]; exact hl
  have s2 : (s:ℝ) ≤ 2 * p := by exact_mod_cast h2
  set X := v p
  have w1 : a' / 4 ≤ X * W := by nlinarith [Nat.cast_nonneg (α := ℝ) W]
  have w2 : X * W ≤ 4 * A' := by nlinarith [Nat.cast_nonneg (α := ℝ) W]
  have r1 : X * (p + s : ℕ) ≤ 3 := by push_cast; nlinarith
  have e : (V:ℝ) * W / (V + W + (p + s : ℕ)) ^ 2 =
      (X * V) * (X * W) / (X * V + X * W + X * (p + s : ℕ)) ^ 2 := by
    rw [← mul_add, ← mul_add, mul_pow, show X * V * (X * W) = X ^ 2 * (V * W) by ring,
      mul_div_mul_left _ _ (by positivity)]
  rw [e]
  have q0 : (0:ℝ) ≤ X * (p + s : ℕ) := by positivity
  have : 0 < X * V + X * W + X * (p + s : ℕ) := by linarith
  refine div_le_div₀ (by nlinarith) (mul_le_mul v1 w1 (by positivity) (by linarith)) (by positivity) ?_
  exact pow_le_pow_left₀ this.le (by linarith) 2

theorem density_ge {α β Q : ℝ} (hα : 0 < α) (hQ : 0 < Q) {p k : ℕ} (h1 : α * Q ≤ p) (h2 : p ≤ β * Q)
    (h3 : p ≤ k) (h4 : k ≤ 2 * p) :
    Real.exp (-(2 * β) - 1 / α) / Q ≤ perimeterDensity Q k := by
  have p0 : (0:ℝ) < p := lt_of_lt_of_le (by positivity) h1
  have k1 : (p:ℝ) ≤ k := by exact_mod_cast h3
  have k2 : (k:ℝ) ≤ 2 * p := by exact_mod_cast h4
  have k0 : (0:ℝ) < k := by linarith
  rw [perimeterDensity, ite_eq_left (show 0 < Q ∧ 0 < k from ⟨hQ, by exact_mod_cast k0⟩)]
  refine div_le_div_of_nonneg_right (Real.exp_le_exp.2 ?_) hQ.le
  have c1 : (k:ℝ) / Q ≤ 2 * β := (div_le_iff₀ hQ).2 (by linarith)
  have c2 : Q / (k:ℝ) ≤ 1 / α := by
    rw [div_le_div_iff₀ k0 hα]; linarith
  linarith

end CriticalFK.P1490
