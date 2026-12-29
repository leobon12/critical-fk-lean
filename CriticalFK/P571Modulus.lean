import CriticalFK.P30Sph
import CriticalFK.P30Flow

/-! P571: extremal length is continuous along increasing families of curves. The proof uses near minimizers with
summable differences and one function which dominates them all; no convergence of line integrals is needed. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
namespace CriticalFK.P571
open CriticalFK.S15

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Unit-charge modulus. -/
def mod (A : Measure X) (Γ : Set (Curve X)) : ℝ≥0∞ :=
  ⨅ (ρ : X → ℝ≥0∞) (_ : Measurable ρ ∧ ∀ γ ∈ Γ, 1 ≤ lineIntegral ρ γ), energy A ρ

theorem mod_le {A : Measure X} {Γ : Set (Curve X)} {ρ : X → ℝ≥0∞} (hm : Measurable ρ)
    (h : ∀ γ ∈ Γ, 1 ≤ lineIntegral ρ γ) : mod A Γ ≤ energy A ρ := iInf₂_le ρ ⟨hm, h⟩

theorem mod_mono (A : Measure X) {Γ Δ : Set (Curve X)} (h : Γ ⊆ Δ) : mod A Γ ≤ mod A Δ :=
  le_iInf₂ fun _ hρ => mod_le hρ.1 fun γ hγ => hρ.2 γ (h hγ)

theorem lineIntegral_smul (c : ℝ≥0∞) {ρ : X → ℝ≥0∞} (hρ : Measurable ρ) (γ : Curve X) :
    lineIntegral (fun x => c * ρ x) γ = c * lineIntegral ρ γ := lintegral_const_mul c hρ

theorem energy_smul (A : Measure X) (c : ℝ≥0∞) {ρ : X → ℝ≥0∞} (hρ : Measurable ρ) :
    energy A (fun x => c * ρ x) = c ^ 2 * energy A ρ := by
  simp only [energy, mul_pow]; exact lintegral_const_mul _ (hρ.pow_const 2)

theorem extremalLength_le_inv (A : Measure X) (Γ : Set (Curve X)) :
    extremalLength A Γ ≤ (mod A Γ)⁻¹ := by
  refine iSup₂_le fun ρ hρ => ?_
  have key : ∀ c : ℝ≥0, 0 < c → (c : ℝ≥0∞) ≤ (⨅ γ ∈ Γ, lineIntegral ρ γ) →
      (c : ℝ≥0∞) ^ 2 / energy A ρ ≤ (mod A Γ)⁻¹ := by
    intro c hc h
    have hc0 : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc.ne'
    have h1 : mod A Γ ≤ (c : ℝ≥0∞)⁻¹ ^ 2 * energy A ρ := by
      rw [← energy_smul A _ hρ.1]
      refine mod_le (hρ.1.const_mul _) fun γ hγ => ?_
      rw [lineIntegral_smul _ hρ.1, ← ENNReal.inv_mul_cancel hc0 ENNReal.coe_ne_top]
      gcongr
      exact h.trans (iInf₂_le γ hγ)
    rw [ENNReal.le_inv_iff_mul_le]
    calc _ ≤ (c : ℝ≥0∞) ^ 2 / energy A ρ * ((c : ℝ≥0∞)⁻¹ ^ 2 * energy A ρ) := by gcongr
      _ = ((c : ℝ≥0∞) * (c : ℝ≥0∞)⁻¹) ^ 2 * ((energy A ρ)⁻¹ * energy A ρ) := by
        rw [div_eq_mul_inv]; ring
      _ ≤ 1 := by
        rw [ENNReal.mul_inv_cancel hc0 ENNReal.coe_ne_top,
          ENNReal.inv_mul_cancel hρ.2.1.ne' hρ.2.2.ne]; simp
  set l := ⨅ γ ∈ Γ, lineIntegral ρ γ
  have hsq : l ^ 2 = ⨆ c : {c : ℝ≥0 // (c : ℝ≥0∞) < l}, ((c : ℝ≥0) : ℝ≥0∞) ^ 2 := by
    apply le_antisymm
    · refine le_of_forall_lt fun a ha => ?_
      have hcont : Tendsto (fun x : ℝ≥0∞ => x ^ 2) (𝓝[<] l) (𝓝 (l ^ 2)) :=
        ((ENNReal.continuous_pow 2).tendsto l).mono_left nhdsWithin_le_nhds
      have hl : l ≠ 0 := by rintro h; simp [h] at ha
      have hne : (𝓝[<] l).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 hl⟩
      obtain ⟨x, hx, hxl⟩ := ((hcont.eventually (lt_mem_nhds ha)).and self_mem_nhdsWithin).exists
      have hx' : x ≠ ∞ := (lt_of_lt_of_le hxl le_top).ne
      lift x to ℝ≥0 using hx'
      exact lt_of_lt_of_le hx (le_iSup (fun c : {c : ℝ≥0 // (c : ℝ≥0∞) < l} =>
        ((c : ℝ≥0) : ℝ≥0∞) ^ 2) ⟨x, hxl⟩)
    · exact iSup_le fun c => by gcongr; exact c.2.le
  rw [hsq, ENNReal.iSup_div]
  refine iSup_le fun c => ?_
  rcases eq_or_ne c.1 0 with h | h
  · simp [h]
  · exact key c.1 (pos_iff_ne_zero.2 h) c.2.le

theorem inv_le_extremalLength {A : Measure X} (hA : ∃ ρ, AdmissibleDensity A ρ)
    (Γ : Set (Curve X)) : (mod A Γ)⁻¹ ≤ extremalLength A Γ := by
  rw [mod, ENNReal.inv_iInf]
  refine iSup_le fun ρ => ?_
  rw [ENNReal.inv_iInf]
  refine iSup_le fun hρ => ?_
  rcases eq_or_ne (energy A ρ) ∞ with h | h
  · simp [h]
  have hpos : ∀ n : ℕ, (energy A ρ + ((n : ℝ≥0∞) + 1)⁻¹)⁻¹ ≤ extremalLength A Γ := by
    intro n
    have h1 := P30.le_extremalLength hA (Γ := Γ) hρ.1 (E := energy A ρ + ((n : ℝ≥0∞) + 1)⁻¹)
      (ℓ := 1) (by simp) (by simp [h]) le_self_add hρ.2
    simpa using h1
  have ht : Tendsto (fun n : ℕ => (energy A ρ + ((n : ℝ≥0∞) + 1)⁻¹)⁻¹) atTop
      (𝓝 (energy A ρ + 0)⁻¹) := by
    refine (continuous_inv.tendsto _).comp (tendsto_const_nhds.add ?_)
    have := (ENNReal.tendsto_inv_nat_nhds_zero).comp (tendsto_add_atTop_nat 1)
    refine this.congr fun n => ?_
    simp
  rw [add_zero] at ht
  exact le_of_tendsto' ht hpos

theorem extremalLength_eq {A : Measure X} (hA : ∃ ρ, AdmissibleDensity A ρ) (Γ : Set (Curve X)) :
    extremalLength A Γ = (mod A Γ)⁻¹ :=
  le_antisymm (extremalLength_le_inv A Γ) (inv_le_extremalLength hA Γ)

/-- Parallelogram law, infinite values allowed. -/
theorem parallelogram (a b : ℝ≥0∞) :
    ((a + b) / 2) ^ 2 + (((a - b) + (b - a)) / 2) ^ 2 = (a ^ 2 + b ^ 2) / 2 := by
  wlog hab : a ≤ b generalizing a b
  · have := this b a (le_of_not_ge hab)
    rw [add_comm b a, add_comm (b - a), add_comm (b ^ 2)] at this; exact this
  rw [tsub_eq_zero_of_le hab, zero_add]
  rcases eq_or_ne b ∞ with rfl | hb
  · simp [ENNReal.top_div_of_ne_top]
  have ha : a ≠ ∞ := ne_top_of_le_ne_top hb hab
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  have hab' : a ≤ b := by exact_mod_cast hab
  obtain ⟨c, rfl⟩ := exists_add_of_le hab'
  have e : ((a + c : ℝ≥0) : ℝ≥0∞) - a = c := by push_cast; simp
  rw [e]
  have h2 : (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) := rfl
  rw [h2]
  rw [← ENNReal.coe_add, ← ENNReal.coe_div two_ne_zero, ← ENNReal.coe_div two_ne_zero,
    ← ENNReal.coe_pow, ← ENNReal.coe_pow, ← ENNReal.coe_pow, ← ENNReal.coe_pow, ← ENNReal.coe_add,
    ← ENNReal.coe_add, ← ENNReal.coe_div two_ne_zero, ENNReal.coe_inj]
  ext; push_cast; ring

/-- Absolute difference. -/
def adiff (ρ σ : X → ℝ≥0∞) (x : X) : ℝ≥0∞ := (ρ x - σ x) + (σ x - ρ x)

theorem adiff_meas {ρ σ : X → ℝ≥0∞} (hρ : Measurable ρ) (hσ : Measurable σ) :
    Measurable (adiff ρ σ) := (hρ.sub hσ).add (hσ.sub hρ)

theorem le_add_adiff (ρ σ : X → ℝ≥0∞) (x : X) : σ x ≤ ρ x + adiff ρ σ x := by
  calc σ x ≤ ρ x + (σ x - ρ x) := le_add_tsub
    _ ≤ _ := by unfold adiff; gcongr; exact le_add_self

theorem young {t : ℝ≥0} (ht : 0 < t) (a b : ℝ≥0∞) :
    (a + b) ^ 2 ≤ (1 + t : ℝ≥0) * a ^ 2 + (1 + t⁻¹ : ℝ≥0) * b ^ 2 := by
  rcases eq_or_ne a ∞ with rfl | ha
  · have : ((1 + t : ℝ≥0) : ℝ≥0∞) ≠ 0 := by simp
    simp
  rcases eq_or_ne b ∞ with rfl | hb
  · have : ((1 + t⁻¹ : ℝ≥0) : ℝ≥0∞) ≠ 0 := by simp
    simp
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  norm_cast
  rw [← NNReal.coe_le_coe]
  push_cast
  have ht' : (0 : ℝ) < t := ht
  have h : 0 ≤ (t : ℝ)⁻¹ * (t * a - b) ^ 2 := by positivity
  have e : (t : ℝ)⁻¹ * (t * a - b) ^ 2 = t * a ^ 2 - 2 * a * b + (t : ℝ)⁻¹ * b ^ 2 := by
    field_simp; ring
  nlinarith

/-- Cauchy-Schwarz for sums with geometric weights. -/
theorem sq_tsum_le (d : ℕ → ℝ≥0∞) :
    (∑' i, d i) ^ 2 ≤ 2 * ∑' i, (4 : ℝ≥0∞) ^ i * d i ^ 2 := by
  have h := P30.cauchy_schwarz (X := ℕ) Measure.count (ρ := fun i => (2 : ℝ≥0∞)⁻¹ ^ i)
    (σ := fun i => 2 ^ i * d i) (measurable_of_countable _) (measurable_of_countable _)
  simp only [energy, lintegral_count] at h
  have e1 : ∀ i : ℕ, (2 : ℝ≥0∞)⁻¹ ^ i * (2 ^ i * d i) = d i := fun i => by
    rw [← mul_assoc, ← mul_pow, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, one_mul]
  have e2 : ∀ i : ℕ, ((2 : ℝ≥0∞) ^ i * d i) ^ 2 = 4 ^ i * d i ^ 2 := fun i => by
    rw [mul_pow, ← pow_mul, mul_comm i 2, pow_mul]; norm_num
  simp only [e1, e2] at h
  refine h.trans ?_
  gcongr
  calc ∑' i : ℕ, ((2 : ℝ≥0∞)⁻¹ ^ i) ^ 2 ≤ ∑' i : ℕ, (2 : ℝ≥0∞)⁻¹ ^ i := by
        refine ENNReal.tsum_le_tsum fun i => ?_
        rw [pow_two]
        exact mul_le_of_le_one_right' (pow_le_one' (by simp) i)
    _ = 2 := by rw [ENNReal.tsum_geometric]; simp

theorem energy_tsum_le (A : Measure X) {d : ℕ → X → ℝ≥0∞} (hd : ∀ i, Measurable (d i)) (δ : ℝ≥0∞)
    (h : ∀ i, energy A (d i) ≤ δ * (8 : ℝ≥0∞)⁻¹ ^ i) :
    energy A (fun x => ∑' i, d i x) ≤ 4 * δ := by
  calc energy A (fun x => ∑' i, d i x) ≤ ∫⁻ x, 2 * ∑' i, (4 : ℝ≥0∞) ^ i * d i x ^ 2 ∂A :=
        lintegral_mono fun x => sq_tsum_le _
    _ = 2 * ∑' i, (4 : ℝ≥0∞) ^ i * energy A (d i) := by
        rw [lintegral_const_mul' _ _ (by simp), lintegral_tsum fun i =>
          (((hd i).pow_const 2).const_mul _).aemeasurable]
        congr 1
        refine tsum_congr fun i => ?_
        rw [lintegral_const_mul _ ((hd i).pow_const 2)]; rfl
    _ ≤ 2 * ∑' i, δ * (2 : ℝ≥0∞)⁻¹ ^ i := by
        refine mul_le_mul_right (ENNReal.tsum_le_tsum fun i => ?_) 2
        calc (4 : ℝ≥0∞) ^ i * energy A (d i) ≤ 4 ^ i * (δ * (8 : ℝ≥0∞)⁻¹ ^ i) := by gcongr; exact h i
          _ = δ * (4 * 8⁻¹) ^ i := by rw [mul_pow]; ring
          _ = _ := by
            congr 2
            rw [show (8 : ℝ≥0∞) = 4 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
              ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
    _ = 4 * δ := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
        simp only [ENNReal.one_sub_inv_two, inv_inv]; ring

theorem mod_iUnion_le (A : Measure X) (Γ : ℕ → Set (Curve X)) (hΓ : Monotone Γ) {m : ℝ≥0}
    (hm : ∀ n, mod A (Γ n) ≤ m) (hsup : ⨆ n, mod A (Γ n) = m) {t : ℝ≥0} (ht : 0 < t) :
    mod A (⋃ n, Γ n) ≤ (1 + t : ℝ≥0) * (m + t ^ 2 : ℝ≥0) + (1 + t⁻¹ : ℝ≥0) * (32 * t ^ 2 : ℝ≥0) := by
  set ε : ℕ → ℝ≥0 := fun n => t ^ 2 * (8⁻¹) ^ n with hε
  have hεp : ∀ n, 0 < ε n := fun n => by positivity
  have hεa : ∀ n, ε (n + 1) ≤ ε n := fun n => by
    simp only [hε, pow_succ]
    have : (0 : ℝ≥0) ≤ t ^ 2 * 8⁻¹ ^ n := zero_le
    calc _ = t ^ 2 * 8⁻¹ ^ n * 8⁻¹ := by ring
      _ ≤ t ^ 2 * 8⁻¹ ^ n * 1 := by gcongr; exact inv_le_one_of_one_le₀ (by norm_num)
      _ = _ := mul_one _
  have hmono : Monotone fun n => mod A (Γ n) := fun i j h => mod_mono A (hΓ h)
  have hlim : Tendsto (fun n => mod A (Γ n)) atTop (𝓝 (m : ℝ≥0∞)) := hsup ▸ tendsto_atTop_iSup hmono
  have hk : ∀ n, ∃ k, ∀ l ≥ k, (m : ℝ≥0∞) ≤ mod A (Γ l) + ε n := by
    intro n
    have h1 : Tendsto (fun l => mod A (Γ l) + ε n) atTop (𝓝 ((m : ℝ≥0∞) + ε n)) :=
      hlim.add tendsto_const_nhds
    have h2 : (m : ℝ≥0∞) < m + ε n := by
      norm_cast; exact lt_add_of_pos_right _ (hεp n)
    exact eventually_atTop.1 ((h1.eventually (lt_mem_nhds h2)).mono fun _ h => h.le)
  choose k0 hk0 using hk
  let k : ℕ → ℕ := fun n => n + ∑ i ∈ Finset.range (n + 1), k0 i
  have hkm : Monotone k := fun i j h => add_le_add h
    (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega)))
  have hkk : ∀ n, (m : ℝ≥0∞) ≤ mod A (Γ (k n)) + ε n := fun n => hk0 n _
    ((Finset.single_le_sum (f := k0) (fun _ _ => Nat.zero_le _)
      (Finset.self_mem_range_succ n)).trans (Nat.le_add_left _ _))
  have hρ : ∀ n, ∃ ρ : X → ℝ≥0∞, (Measurable ρ ∧ ∀ γ ∈ Γ (k n), 1 ≤ lineIntegral ρ γ) ∧
      energy A ρ ≤ m + ε n := by
    intro n
    have h1 : mod A (Γ (k n)) < m + ε n := by
      refine (hm _).trans_lt ?_
      norm_cast; exact lt_add_of_pos_right _ (hεp n)
    simp only [mod, iInf_lt_iff] at h1
    obtain ⟨ρ, h2, h3⟩ := h1
    exact ⟨ρ, h2, h3.le⟩
  choose ρ hρ1 hρ2 using hρ
  have hdiff : ∀ n, energy A (adiff (ρ n) (ρ (n + 1))) ≤ (8 * t ^ 2 : ℝ≥0) * (8 : ℝ≥0∞)⁻¹ ^ n := by
    intro n
    have hd := adiff_meas (hρ1 n).1 (hρ1 (n + 1)).1
    have h1 : energy A (fun x => (ρ n x + ρ (n + 1) x) / 2) +
        energy A (fun x => adiff (ρ n) (ρ (n + 1)) x / 2) =
        (energy A (ρ n) + energy A (ρ (n + 1))) / 2 := by
      simp only [energy, div_eq_mul_inv]
      rw [← lintegral_add_right _ ((hd.mul_const _).pow_const 2),
        ← lintegral_add_right _ ((hρ1 (n + 1)).1.pow_const 2), ← lintegral_mul_const' _ _ (by simp)]
      refine lintegral_congr fun x => ?_
      simp only [← div_eq_mul_inv]
      exact parallelogram _ _
    have h2 : mod A (Γ (k n)) ≤ energy A (fun x => (ρ n x + ρ (n + 1) x) / 2) := by
      refine mod_le (((hρ1 n).1.add (hρ1 (n + 1)).1).div_const 2) fun γ hγ => ?_
      have h3 := (hρ1 n).2 γ hγ
      have h4 := (hρ1 (n + 1)).2 γ (hΓ (hkm (Nat.le_succ n)) hγ)
      have h5 : lineIntegral (fun x => (ρ n x + ρ (n + 1) x) / 2) γ =
          (lineIntegral (ρ n) γ + lineIntegral (ρ (n + 1)) γ) / 2 := by
        simp only [lineIntegral, div_eq_mul_inv]
        rw [← lintegral_add_left (hρ1 n).1, lintegral_mul_const' _ _ (by simp)]
      rw [h5, ENNReal.le_div_iff_mul_le (by simp) (by simp), one_mul, ← one_add_one_eq_two]
      exact add_le_add h3 h4
    have h6 : (energy A (ρ n) + energy A (ρ (n + 1))) / 2 ≤ m + ε n := by
      rw [ENNReal.div_le_iff_le_mul (by simp) (by simp), mul_two]
      refine add_le_add (hρ2 n) ((hρ2 (n + 1)).trans ?_)
      gcongr; exact hεa n
    have h7 : energy A (fun x => adiff (ρ n) (ρ (n + 1)) x / 2) ≤ 2 * ε n := by
      have hfin : mod A (Γ (k n)) ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top (hm _)
      refine (ENNReal.add_le_add_iff_left hfin).1 ?_
      calc _ ≤ (m : ℝ≥0∞) + ε n := (add_le_add h2 le_rfl).trans (h1.le.trans h6)
        _ ≤ mod A (Γ (k n)) + ε n + ε n := by gcongr; exact hkk n
        _ = _ := by ring
    have h8 : energy A (adiff (ρ n) (ρ (n + 1))) =
        4 * energy A (fun x => adiff (ρ n) (ρ (n + 1)) x / 2) := by
      have := energy_smul A 2 (hd.div_const 2)
      rw [show (4 : ℝ≥0∞) = 2 ^ 2 by norm_num, ← this]
      congr 1; ext x
      rw [ENNReal.mul_div_cancel (by simp) (by simp)]
    rw [h8]
    calc _ ≤ 4 * (2 * (ε n : ℝ≥0∞)) := by gcongr
      _ = _ := by
        simp only [hε]; push_cast
        rw [ENNReal.coe_inv (by norm_num)]; push_cast; ring
  have hT := energy_tsum_le A (fun i => adiff_meas (hρ1 i).1 (hρ1 (i + 1)).1) _ hdiff
  have hTm : Measurable fun x => ∑' i, adiff (ρ i) (ρ (i + 1)) x :=
    Measurable.tsum fun i => adiff_meas (hρ1 i).1 (hρ1 (i + 1)).1
  have hdom : ∀ n x, ρ n x ≤ ρ 0 x + ∑' i, adiff (ρ i) (ρ (i + 1)) x := by
    intro n x
    have h1 : ρ n x ≤ ρ 0 x + ∑ i ∈ Finset.range n, adiff (ρ i) (ρ (i + 1)) x := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ← add_assoc]
        exact (le_add_adiff _ _ x).trans (add_le_add ih le_rfl)
    exact h1.trans (by gcongr; exact ENNReal.sum_le_tsum _)
  have hmain : mod A (⋃ n, Γ n) ≤
      energy A (fun x => ρ 0 x + ∑' i, adiff (ρ i) (ρ (i + 1)) x) := by
    refine mod_le ((hρ1 0).1.add hTm) fun γ hγ => ?_
    obtain ⟨n, hn⟩ := mem_iUnion.1 hγ
    exact ((hρ1 n).2 γ (hΓ (Nat.le_add_right _ _) hn)).trans (P30.lineIntegral_mono (hdom n) γ)
  refine hmain.trans ?_
  calc _ ≤ ∫⁻ x, ((1 + t : ℝ≥0) * ρ 0 x ^ 2 +
        (1 + t⁻¹ : ℝ≥0) * (∑' i, adiff (ρ i) (ρ (i + 1)) x) ^ 2) ∂A :=
      lintegral_mono fun x => young ht _ _
    _ = (1 + t : ℝ≥0) * energy A (ρ 0) +
        (1 + t⁻¹ : ℝ≥0) * energy A (fun x => ∑' i, adiff (ρ i) (ρ (i + 1)) x) := by
      rw [lintegral_add_left (((hρ1 0).1.pow_const 2).const_mul _),
        lintegral_const_mul _ ((hρ1 0).1.pow_const 2), lintegral_const_mul _ (hTm.pow_const 2)]; rfl
    _ ≤ _ := by
      gcongr
      · refine (hρ2 0).trans (le_of_eq ?_); simp [hε]
      · refine hT.trans (le_of_eq ?_); push_cast; ring

theorem mod_iUnion (A : Measure X) (Γ : ℕ → Set (Curve X)) (hΓ : Monotone Γ) :
    mod A (⋃ n, Γ n) = ⨆ n, mod A (Γ n) := by
  refine le_antisymm ?_ (iSup_le fun n => mod_mono A (subset_iUnion Γ n))
  rcases eq_or_ne (⨆ n, mod A (Γ n)) ∞ with h | h
  · rw [h]; exact le_top
  obtain ⟨m, hm⟩ : ∃ m : ℝ≥0, (m : ℝ≥0∞) = ⨆ n, mod A (Γ n) := ⟨_, ENNReal.coe_toNNReal h⟩
  rw [← hm]
  have hb : ∀ n, mod A (Γ n) ≤ m := fun n => hm ▸ le_iSup (fun n => mod A (Γ n)) n
  have key : ∀ t : ℝ≥0, 0 < t →
      mod A (⋃ n, Γ n) ≤ ((1 + t) * (m + t ^ 2) + 32 * (t ^ 2 + t) : ℝ≥0) := by
    intro t ht
    refine (mod_iUnion_le A Γ hΓ hb hm.symm ht).trans (le_of_eq ?_)
    norm_cast
    have : (1 + t⁻¹) * (32 * t ^ 2) = 32 * (t ^ 2 + t) := by field_simp
    rw [this]
  have hc : Tendsto (fun t : ℝ≥0 => (((1 + t) * (m + t ^ 2) + 32 * (t ^ 2 + t) : ℝ≥0) : ℝ≥0∞))
      (𝓝[>] 0) (𝓝 (((1 + 0) * (m + 0 ^ 2) + 32 * (0 ^ 2 + 0) : ℝ≥0) : ℝ≥0∞)) := by
    refine (ENNReal.continuous_coe.tendsto _).comp ?_
    have : Continuous fun t : ℝ≥0 => (1 + t) * (m + t ^ 2) + 32 * (t ^ 2 + t) := by fun_prop
    exact (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 : (((1 + 0) * (m + 0 ^ 2) + 32 * (0 ^ 2 + 0) : ℝ≥0) : ℝ≥0∞) = m := by simp
  rw [h2] at hc
  refine ge_of_tendsto hc ?_
  filter_upwards [self_mem_nhdsWithin] with t ht using key t ht

/-- **Extremal length is continuous along increasing families.** -/
theorem extremalLength_iUnion {A : Measure X} (hA : ∃ ρ, AdmissibleDensity A ρ)
    (Γ : ℕ → Set (Curve X)) (hΓ : Monotone Γ) :
    extremalLength A (⋃ n, Γ n) = ⨅ n, extremalLength A (Γ n) := by
  simp_rw [extremalLength_eq hA, mod_iUnion A Γ hΓ, ENNReal.inv_iSup]

/-- Extremal length of an open family of curves is upper semicontinuous in the parameter. -/
theorem upperSemicontinuous_extremalLength {A : Measure X} (hA : ∃ ρ, AdmissibleDensity A ρ)
    {Y : Type*} [TopologicalSpace Y] [FirstCountableTopology Y] {G : Set (Y × Curve X)}
    (hG : IsOpen G) : UpperSemicontinuous fun y => extremalLength A {γ | (y, γ) ∈ G} := by
  intro y c hc
  obtain ⟨V, hV⟩ := (𝓝 y).exists_antitone_basis
  let Γ : ℕ → Set (Curve X) := fun n => {γ | ∀ y' ∈ V n, (y', γ) ∈ G}
  have hm : Monotone Γ := fun i j h γ hγ y' hy' => hγ y' (hV.antitone h hy')
  have hU : (⋃ n, Γ n) = {γ | (y, γ) ∈ G} := by
    ext γ
    simp only [mem_iUnion, Γ, mem_ofPred_eq]
    constructor
    · rintro ⟨n, h⟩; exact h y (mem_of_mem_nhds (hV.mem n))
    · intro h
      have h1 : ∀ᶠ y' in 𝓝 y, (y', γ) ∈ G :=
        (hG.preimage (Continuous.prodMk_left γ)).mem_nhds h
      obtain ⟨n, -, hn⟩ := hV.toHasBasis.mem_iff.1 h1
      exact ⟨n, fun y' hy' => hn hy'⟩
  change extremalLength A {γ | (y, γ) ∈ G} < c at hc
  rw [← hU, extremalLength_iUnion hA Γ hm, iInf_lt_iff] at hc
  obtain ⟨n, hn⟩ := hc
  filter_upwards [hV.mem n] with y' hy'
  exact (P30.extremalLength_anti A fun γ (hγ : ∀ y' ∈ V n, (y', γ) ∈ G) => hγ y' hy').trans_lt hn

end CriticalFK.P571

#print axioms CriticalFK.P571.upperSemicontinuous_extremalLength
