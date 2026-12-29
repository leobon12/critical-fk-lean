import CriticalFK.P488Rings
import CriticalFK.P483Step
import CriticalFK.P1302Steps
import CriticalFK.P1302BlockMass
import CriticalFK.P1598Sum

/-! P1598: the weight of one step. A forgotten step cuts off a disk without a triangle: total weight below 1,
also with a factor (6/5)^(perimeter). A designated jump costs 1/(T P). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1598
open I01

/-- One explored step with the disk which it cuts off. -/
abbrev Item := F14.Step × S08.Filling

def atom (z : Item) : ℝ≥0∞ := S13.terminalAtomMass (some z.1.child) z.2

def mark (z : Item) : ℝ≥0∞ := ENNReal.ofReal (S08.markedWeight z.1)

theorem f_pos (p : ℕ) : 0 < S03.f p := (P488.disk_bounds.1 p).2.2

theorem f_ratio : ∃ C : ℝ, 0 < C ∧ ∀ (M : ℝ) (p q : ℕ), 1 ≤ M → (q : ℝ) + 1 ≤ M * ((p : ℝ) + 1) →
    S03.f p ≤ C * M ^ 2 * S03.f q := by
  obtain ⟨-, -, ⟨C₁, C₂, h1, h2, H⟩, -⟩ := P488.disk_bounds
  refine ⟨C₂ / C₁, by positivity, fun M p q hM h => ?_⟩
  have hp : S03.f p ≤ C₂ * P488.envelope p := by
    have := (H p).2; unfold P488.envelope; rwa [← mul_div_assoc]
  have hq : C₁ * P488.envelope q ≤ S03.f q := by
    have := (H q).1; unfold P488.envelope; rwa [← mul_div_assoc]
  have he : P488.envelope p ≤ M ^ 2 * P488.envelope q := by
    rcases le_total q p with hqp | hpq
    · exact (P488.envelope_anti hqp).trans (le_mul_of_one_le_left (P488.envelope_pos q).le (one_le_pow₀ hM))
    · have hpq' : (p : ℝ) ≤ q := by exact_mod_cast hpq
      have h3 : Real.log ((p : ℝ) + 2) ≤ Real.log ((q : ℝ) + 2) := Real.log_le_log (by positivity) (by linarith)
      have h4 := P488.half_le_log q
      unfold P488.envelope
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      calc Real.log ((p : ℝ) + 2) * ((q : ℝ) + 1) ^ 2
          ≤ Real.log ((q : ℝ) + 2) * (M * ((p : ℝ) + 1)) ^ 2 := by gcongr
        _ = _ := by ring
  calc S03.f p ≤ C₂ * (M ^ 2 * P488.envelope q) := hp.trans (by gcongr)
    _ = C₂ / C₁ * M ^ 2 * (C₁ * P488.envelope q) := by field_simp
    _ ≤ _ := by gcongr

/-- A function comparable with f which decreases slowly from the first step on. -/
theorem potential : ∃ (h : ℕ → ℝ) (C : ℝ), 0 < C ∧ (∀ p, 0 < h p) ∧ (∀ p, S03.f p ≤ C * h p ∧ h p ≤ C * S03.f p) ∧
    ∀ p m, h p ≤ (6/5 : ℝ) ^ m * h (p + m) := by
  obtain ⟨C, P, hC, hP, hs⟩ := (P82.U3_smooth_of P483.endpoint P483.disk_bounds).1
  obtain ⟨D, hD, hf⟩ := P488.f_compare
  set p₁ := max P (⌈6 * C⌉₊ + 1) with hp₁
  refine ⟨fun p => S03.f (max p p₁), max 1 (D * (1 + (p₁ : ℝ)) ^ 2), by positivity, fun p => f_pos _, fun p => ?_, ?_⟩
  · have h1 := f_pos p
    have h2 := f_pos p₁
    rcases le_total p₁ p with h | h
    · simp only [max_eq_left h]
      exact ⟨le_mul_of_one_le_left h1.le (le_max_left _ _), le_mul_of_one_le_left h1.le (le_max_left _ _)⟩
    · simp only [max_eq_right h]
      have h3 := hf p p₁ p₁ (by omega)
      have h4 := hf p₁ p 0 (by omega)
      constructor
      · exact h3.trans (by gcongr; exact le_max_right _ _)
      · refine h4.trans ?_
        gcongr
        refine le_trans ?_ (le_max_right _ _)
        gcongr
        simp
  · have step : ∀ p, S03.f (max p p₁) ≤ 6/5 * S03.f (max (p+1) p₁) := by
      intro p
      rcases le_or_gt p₁ p with h | h
      · rw [max_eq_left h, max_eq_left (by omega)]
        have h1 := (abs_le.1 (hs p ((le_max_left _ _).trans h)).1).1
        have h2 := f_pos p
        have h3 : 6 * C ≤ p := by
          have : ⌈6 * C⌉₊ + 1 ≤ p := (le_max_right _ _).trans h
          exact (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈6 * C⌉₊ ≤ p))
        have h4 : C * S03.f p / p ≤ S03.f p / 6 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]
          nlinarith
        linarith
      · rw [max_eq_right h.le, max_eq_right (by omega)]
        linarith [f_pos p₁]
    intro p m
    induction m with
    | zero => simp
    | succ m ih =>
      refine ih.trans ?_
      rw [pow_succ, mul_assoc]
      exact mul_le_mul_of_nonneg_left (step (p+m)) (by positivity)

/-- A designated jump. -/
theorem jump_weight {K : ℝ} (hK : 1 ≤ K) : ∃ D P₀ : ℝ, 0 < D ∧ 1 < P₀ ∧ ∀ P ≥ P₀, ∀ j : ℕ, P / K ≤ j → j ≤ K * P →
    S03.cStar⁻¹ ^ 2 * S03.f j ≤ D * ((F05.peelingTime P)⁻¹ * P⁻¹) := by
  obtain ⟨-, -, ⟨C₁, C₂, h1, h2, H⟩, -⟩ := P488.disk_bounds
  have hc := P75.cStar_pos
  refine ⟨S03.cStar⁻¹ ^ 2 * (C₂ * (2 * K ^ 2) * (Real.pi ^ 2 / 2)), K + 2, by positivity, by linarith, fun P hP j hj hj' => ?_⟩
  have hP0 : 0 < P := by linarith
  have hl : 0 < Real.log P := Real.log_pos (by linarith)
  have e : (F05.peelingTime P)⁻¹ * P⁻¹ = Real.log P / P ^ 2 / (Real.pi ^ 2 / 2) := by
    unfold F05.peelingTime; field_simp
  rw [e, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h3 : Real.log ((j : ℝ) + 2) ≤ 2 * Real.log P := by
    rw [show 2 * Real.log P = Real.log (P ^ 2) by rw [Real.log_pow]; norm_num]
    refine Real.log_le_log (by positivity) ?_
    nlinarith
  have h4 : P / K ≤ (j : ℝ) + 1 := by linarith
  calc S03.f j ≤ C₂ * Real.log ((j : ℝ) + 2) / ((j : ℝ) + 1) ^ 2 := (H j).2
    _ ≤ C₂ * (2 * Real.log P) / (P / K) ^ 2 := by gcongr
    _ = _ := by field_simp

theorem mark_total : ∑' s : F14.Step, ENNReal.ofReal (S08.markedWeight s) = 1 := by
  have h := P1302.raw_law.2.2.1
  rw [← h]
  simp only [← P529.marked_fiber_mass]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun s => by rw [tsum_eq_single (S08.forgetStep s) fun a ha => by simp [Ne.symm ha]]; simp

/-! ## Disks without a triangle -/

/-- Weights of the disks of volume 0. -/
def bare (p : ℕ) : ℝ≥0∞ := S03.diskPartition p 0

theorem bare_zero : bare 0 = 1 := S03.diskPartition_zero 0

theorem bare_rec (p : ℕ) (hp : 1 ≤ p) : bare p = ∑ i ∈ Finset.range (p-1), bare i * bare (p-2-i) := by
  have h := P73.E3_3_of.1 p hp 0 le_rfl
  have h0 : ∑' j : ℕ, S03.gasketWeight (j+1) 0 * S03.diskPartition (p+j-1) 0 = 0 := by
    rw [ENNReal.tsum_eq_zero]
    intro j
    simp [S03.gasketWeight]
  rw [h0, add_zero] at h
  exact h

theorem bare_partial : ∀ N, ∑ p ∈ Finset.range N, bare p * (1/2) ^ p ≤ 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    match N, ih with
    | 0, _ => simp
    | 1, _ => simp [bare_zero]
    | N+2, ih =>
      obtain ⟨u, hu⟩ : ∃ u : ℕ → ℝ≥0∞, u = fun p => bare p * (1/2) ^ p := ⟨_, rfl⟩
      have ih : ∀ m < N+2, (Finset.range m).sum u ≤ 2 := by rw [hu]; exact ih
      have h0 : u 0 = 1 := by simp [hu, bare_zero]
      have h1 : u 1 = 0 := by simp [hu, bare_rec 1 le_rfl]
      have h2 : ∀ p, u (p+2) = 1/4 * ∑ i ∈ Finset.range (p+1), u i * u (p-i) := by
        intro p
        simp only [hu]
        rw [bare_rec (p+2) (by omega), Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi := Finset.mem_range.1 hi
        rw [show p + 2 - 2 - i = p - i by omega]
        have e : (1/2 : ℝ≥0∞) ^ (p+2) = 1/4 * ((1/2) ^ i * (1/2) ^ (p-i)) := by
          rw [← pow_add, show i + (p - i) = p by omega, pow_add, mul_comm]
          congr 1
          rw [one_div, one_div, ← ENNReal.inv_pow]; norm_num
        rw [e]; ring
      have hg : (Finset.range (N+2)).sum u ≤ 2 → ∑ p ∈ Finset.range (N+2), bare p * (1/2) ^ p ≤ 2 := by
        rw [hu]; exact id
      refine hg ?_
      clear hg hu
      rw [Finset.sum_range_succ', Finset.sum_range_succ', show u (0+1) = 0 from h1, h0, add_zero]
      simp only [add_assoc, show (1:ℕ) + 1 = 2 from rfl]
      rw [Finset.sum_congr rfl fun p _ => h2 p, ← Finset.mul_sum, Finset.sum_range_diag_flip N fun a b => u a * u b]
      have h3 : ∑ m ∈ Finset.range N, ∑ k ∈ Finset.range (N-m), u m * u k ≤ 2 * 2 := by
        refine le_trans (Finset.sum_le_sum fun m _ => Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.sub_le N m))) ?_
        rw [← Finset.sum_mul_sum]
        exact mul_le_mul' (ih N (by omega)) (ih N (by omega))
      calc _ ≤ 1/4 * (2*2 : ℝ≥0∞) + 1 := by gcongr
        _ = 2 := by
          rw [show (2 * 2 : ℝ≥0∞) = 4 by norm_num, one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
          norm_num

theorem bare_sum : ∑' p, bare p * (1/2) ^ p ≤ 2 := by
  rw [ENNReal.tsum_eq_iSup_nat]
  exact iSup_le bare_partial

/-- A step which cuts off a disk without a triangle. -/
def Bare (z : Item) : Prop := (∃ s j, z.1 = .bridge s j) ∧ S03.diskVolume z.2.2 = 0

/-- Weight of a forgotten step with the growth of the potential. -/
def bareWeight (z : Item) : ℝ≥0∞ := mark z * atom z * ENNReal.ofReal ((6/5) ^ (z.1.child + 2))

theorem bridge_bare (s : F14.Side) (j : ℕ) :
    ∑' D : S08.Filling, {z : Item | Bare z}.indicator bareWeight (.bridge s j, D) ≤
      ENNReal.ofReal (9/50) * (bare j * (1/2) ^ j) := by
  obtain ⟨hz, hz', -⟩ := P488.disk_bounds.1 j
  have hc := P75.cStar_pos
  have hc2 : S03.cStar ^ 2 = 8 := by
    change Real.sqrt 8 ^ 2 = 8; exact Real.sq_sqrt (by norm_num)
  have hc3 : (12/5 : ℝ) ≤ S03.cStar := by nlinarith
  rw [ENNReal.tsum_sigma', tsum_eq_single j]
  · have e : ∀ D : S03.Disk j, {z : Item | Bare z}.indicator bareWeight (.bridge s j, ⟨j,D⟩) =
        ENNReal.ofReal (S03.cStar⁻¹ ^ 2 * S03.f j * (6/5) ^ (j+2)) * (S03.diskPartition j S03.X)⁻¹ * S03.diskWeight 0 D := by
      intro D
      by_cases h : S03.diskVolume D = 0
      · rw [indicator_of_mem (show ((.bridge s j, ⟨j,D⟩) : Item) ∈ {z | Bare z} from ⟨⟨s, j, rfl⟩, h⟩)]
        have hw : S03.diskWeight 0 D = S03.diskWeight S03.X D := by simp [S03.diskWeight, h]
        have hf := (f_pos j).le
        rw [hw, bareWeight, mark, atom, S08.markedWeight, S13.terminalAtomMass, F14.Step.child, ite_eq_left rfl,
          ENNReal.ofReal_mul (show 0 ≤ S03.cStar⁻¹ ^ 2 * S03.f j by positivity), div_eq_mul_inv]
        ac_rfl
      · rw [indicator_of_notMem (show ((.bridge s j, ⟨j,D⟩) : Item) ∉ {z | Bare z} from fun h' => h h'.2)]
        simp [S03.diskWeight, h]
    simp only [e]
    rw [ENNReal.tsum_mul_left, ← S03.diskPartition, ← bare]
    have e2 : S03.cStar⁻¹ ^ 2 * S03.f j * (6/5) ^ (j+2) = (9/50 * (6/5 / S03.cStar) ^ j) * S03.F j S03.X := by
      unfold S03.f
      rw [zpow_neg, zpow_natCast, inv_pow, hc2, div_eq_mul_inv (6/5 : ℝ) S03.cStar, mul_pow, inv_pow]
      ring
    have hF : S03.F j S03.X = (S03.diskPartition j S03.X).toReal := rfl
    rw [e2, ENNReal.ofReal_mul (by positivity), hF, ENNReal.ofReal_toReal hz', mul_assoc (ENNReal.ofReal _),
      ENNReal.mul_inv_cancel hz.ne' hz', mul_one, ENNReal.ofReal_mul (by norm_num), mul_assoc]
    refine mul_le_mul_right ?_ _
    rw [mul_comm]
    refine mul_le_mul_right ?_ _
    rw [ENNReal.ofReal_pow (by positivity)]
    refine pow_le_pow_left₀ zero_le ?_ _
    rw [show (1/2 : ℝ≥0∞) = ENNReal.ofReal (1/2) by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ hc]; linarith
  · intro q hq
    rw [ENNReal.tsum_eq_zero]
    intro D
    rw [indicator_apply]
    split_ifs
    · simp [bareWeight, atom, S13.terminalAtomMass, F14.Step.child, Ne.symm hq]
    · rfl

/-- **Total weight of a forgotten step.** -/
theorem bare_total : ∑' z, {z : Item | Bare z}.indicator bareWeight z ≤ ENNReal.ofReal (18/25) := by
  rw [ENNReal.tsum_prod', P160.tsum_step]
  have hface : ∀ s r, ∑' D : S08.Filling, {z : Item | Bare z}.indicator bareWeight (.face s r, D) = 0 := by
    intro s r
    rw [ENNReal.tsum_eq_zero]
    intro D
    refine indicator_of_notMem ?_ _
    rintro ⟨⟨_, _, h⟩, -⟩
    cases h
  have hb : ∀ s, ∑' j, ∑' D : S08.Filling, {z : Item | Bare z}.indicator bareWeight (.bridge s j, D) ≤
      ENNReal.ofReal (9/50) * 2 := by
    intro s
    refine (ENNReal.tsum_le_tsum fun j => bridge_bare s j).trans ?_
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_right bare_sum _
  simp only [hface, tsum_zero, add_zero]
  refine (add_le_add (hb _) (hb _)).trans (le_of_eq ?_)
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

end CriticalFK.P1598
