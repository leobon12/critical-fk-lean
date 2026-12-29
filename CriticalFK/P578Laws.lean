import CriticalFK.P578Sums
import CriticalFK.P503DiskEncoding
import CriticalFK.P82Smooth
import CriticalFK.P75SpectralIdentification

/-! From the law of a prefix to the averaged main law and the averaged inner law. -/
noncomputable section
open MeasureTheory Set
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P578
open CriticalFK.I01

theorem f_pos (p : ℕ) : 0 < S03.f p := ((P75.U3_criticalDisk_of P73.E3_3_of).1 p).2.2

theorem f_ratio : ∃ c : ℝ, 0 < c ∧ ∀ p q : ℕ, 1 ≤ q → (p : ℝ) / 2 ≤ q → (q : ℝ) ≤ 2 * p →
    c ≤ S03.f q / S03.f p := by
  obtain ⟨C,hC,h⟩ := P82.ratio_bound (P75.U3_criticalDisk_of P73.E3_3_of) (1/2) 2
    (by norm_num) (by norm_num)
  refine ⟨C⁻¹, inv_pos.2 hC, fun p q hq h1 h2 => ?_⟩
  have h3 := h q p hq (by linarith) (by linarith)
  rw [← inv_div]
  exact inv_anti₀ (div_pos (f_pos p) (f_pos q)) h3

instance coin_probability : IsProbabilityMeasure coinLaw := by
  constructor
  simpa only [coinLaw, Measure.add_apply, Measure.smul_apply, measure_univ,
    smul_eq_mul, mul_one] using ENNReal.add_halves (1 : ℝ≥0∞)

theorem lintegral_uniform {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    (s : Finset A) (F : A → ℝ≥0∞) :
    ∫⁻ a, F a ∂S20.uniformOn s = (s.card : ℝ≥0∞)⁻¹ * ∑ a ∈ s, F a := by
  rw [S20.uniformOn, lintegral_smul_measure, lintegral_finsetSum_measure]
  simp [lintegral_dirac]

theorem uniformBelow_eq {n : ℕ} (h : n ≠ 0) :
    uniformBelow n = S20.uniformOn (Finset.range n) := by simp [uniformBelow, h]

/-- A stay in a box keeps every target in the middle half. -/
theorem survives_of_stays {p x : ℕ} {w : List Move} {ρ : ℝ} (h : Stays w ρ)
    (h1 : ρ + 1 ≤ x) (h2 : ρ + 1 ≤ (p : ℝ) - x) : Survives p x w := by
  intro j hj
  have a := abs_le.1 (h j hj 0)
  have b := abs_le.1 (h j hj 1)
  constructor
  · have : (1 : ℝ) ≤ (x : ℝ) + wsum (w.take j) 0 := by linarith
    exact_mod_cast this
  · have : (1 : ℝ) ≤ (p : ℝ) - x + wsum (w.take j) 1 := by linarith
    exact_mod_cast this

/-- The prefix law with the ratio of the sizes replaced by a constant. -/
theorem prefix_lower (hL : PrefixLaw) : ∃ c : ℝ≥0∞, 0 < c ∧ c < ∞ ∧
    ∀ (p x : ℕ) (w : List Move) (ρ : ℝ), Stays w ρ → 0 ≤ ρ → 8 * ρ + 8 ≤ p →
      (p : ℝ) / 4 ≤ x → (x : ℝ) ≤ 3 * p / 4 →
      c * wordMass w ≤
        ∫⁻ D, coinTape D {c | w <+: (targetedTrace ⟨p,D⟩ x c).steps} ∂S03.criticalDisk p := by
  obtain ⟨c,hc,h⟩ := f_ratio
  refine ⟨ENNReal.ofReal c, ENNReal.ofReal_pos.2 hc, ENNReal.ofReal_lt_top, ?_⟩
  intro p x w ρ hw h0 hp h1 h2
  refine le_trans ?_ (hL p x w (survives_of_stays hw (by linarith) (by linarith)))
  rw [mul_comm]
  gcongr
  have a := abs_le.1 (hw w.length le_rfl 0)
  have b := abs_le.1 (hw w.length le_rfl 1)
  rw [List.take_length] at a b
  set z : ℤ := (p : ℤ) + wsum w 0 + wsum w 1 with hz
  have hz' : (z : ℝ) = p + wsum w 0 + wsum w 1 := by rw [hz]; push_cast; ring
  have hz1 : (1 : ℝ) ≤ z := by rw [hz']; linarith
  have hz2 : (1 : ℤ) ≤ z := by exact_mod_cast hz1
  have hq : ((z.toNat : ℕ) : ℝ) = z := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ z)
  refine h p z.toNat (by omega) ?_ ?_ <;> rw [hq, hz'] <;> linarith

theorem reroot_target_unique {p i : ℕ} {D E F : S03.Disk p}
    (hE : IsReroot D E i) (hF : IsReroot D F i) : E = F := by
  by_cases hp : p = 0
  · simp only [IsReroot,hp,↓reduceIte] at hE hF
    exact hE.symm.trans hF
  cases D with
  | inl D => exact (hp D.property).elim
  | inr D =>
    cases E with
    | inl E => exact (hp E.property).elim
    | inr E =>
      cases F with
      | inl F => exact (hp F.property).elim
      | inr F =>
        obtain ⟨d⟩ := (P503.reroot_raw D E i).mp hE
        obtain ⟨e⟩ := (P503.reroot_raw D F i).mp hF
        exact congrArg Sum.inr (P182.rawD_injective (d.symm.trans e))

theorem reroot_of_is {p i : ℕ} {D E : S03.Disk p} (h : IsReroot D E i) :
    reroot D i = some E := by
  have h' : ∃ E, IsReroot D E i := ⟨E,h⟩
  rw [reroot, dite_eq_left h']
  exact congrArg some (reroot_target_unique h'.choose_spec h)

/-- The critical disk seen from another boundary slot is critical. -/
theorem reroot_lower {p i : ℕ} (hi : i ≤ p) (F G : S03.Disk p → ℝ≥0∞)
    (h : ∀ D E, reroot D i = some E → S03.diskLoops D = S03.diskLoops E → G E ≤ F D) :
    ∫⁻ E, G E ∂S03.criticalDisk p ≤ ∫⁻ D, F D ∂S03.criticalDisk p := by
  choose π hπ using fun E : S03.Disk p => P503.reroot_preimage E i hi
  have hinj : Function.Injective π := fun E E' hh =>
    reroot_target_unique (hπ E) (hh ▸ hπ E')
  rw [lintegral_countable', lintegral_countable']
  refine le_trans (ENNReal.tsum_le_tsum fun E => ?_)
    (ENNReal.tsum_comp_le_tsum_of_injective hinj fun D => F D * S03.criticalDisk p {D})
  have hs := P503.reroot_stats (hπ E)
  have hm : S03.criticalDisk p {π E} = S03.criticalDisk p {E} := by
    simp only [S03.criticalDisk, P71.boltzmann_atom, S03.diskWeight, hs.1, hs.2.1]
  rw [hm]
  gcongr
  exact h _ _ (reroot_of_is (hπ E)) hs.2.1

/-- At most one word of the length `n` is a prefix. -/
theorem prefix_sum_le (n : ℕ) (l : List Move) (Φ : List Move → ℝ≥0∞) (B : ℝ≥0∞)
    (h : ∀ w, w.length = n → w <+: l → Φ w ≤ B) :
    ∑' w : List Move, (if w.length = n ∧ w <+: l then Φ w else 0) ≤ B := by
  by_cases hn : ∃ w : List Move, w.length = n ∧ w <+: l
  · obtain ⟨w,h1,h2⟩ := hn
    rw [tsum_eq_single w]
    · rw [ite_eq_left ⟨h1,h2⟩]; exact h w h1 h2
    · intro v hv
      rw [ite_eq_right]
      rintro ⟨h3,h4⟩
      exact hv ((List.prefix_of_prefix_length_le h4 h2 (by omega)).eq_of_length (by omega))
  · refine le_trans (le_of_eq (ENNReal.tsum_eq_zero.2 fun w => ?_)) zero_le
    exact ite_eq_right fun hw => hn ⟨w,hw⟩

/-- Sum of the prefix law over the targets in the middle half and over the words. -/
theorem targets_lower {c : ℝ≥0∞} {p n : ℕ} (hp : 8 ≤ p) {ρ : ℝ} (h0 : 0 ≤ ρ)
    (hρ : 8 * ρ + 8 ≤ p)
    (hL : ∀ (x : ℕ) (w : List Move), Stays w ρ → (p : ℝ) / 4 ≤ x → (x : ℝ) ≤ 3 * p / 4 →
      c * wordMass w ≤
        ∫⁻ D, coinTape D {c | w <+: (targetedTrace ⟨p,D⟩ x c).steps} ∂S03.criticalDisk p)
    (Φ : List Move → ℝ≥0∞) :
    c / 8 * ∑' w : List Move, (if w.length = n ∧ Stays w ρ then wordMass w * Φ w else 0) ≤
      ∫⁻ D, ∫⁻ x, ∑' w : List Move, (if w.length = n ∧ Stays w ρ then Φ w else 0) *
        coinTape D {c | w <+: (targetedTrace ⟨p,D⟩ (x+1) c).steps}
          ∂uniformBelow (p-1) ∂S03.criticalDisk p := by
  have hu : uniformBelow (p-1) = S20.uniformOn (Finset.range (p-1)) := uniformBelow_eq (by omega)
  simp_rw [hu, lintegral_uniform]
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (by
      rw [Finset.card_range]; exact_mod_cast (by omega : p-1 ≠ 0))),
    lintegral_finsetSum _ (fun _ _ => measurable_of_countable _)]
  have hx : ∀ x : ℕ, ∫⁻ D, ∑' w : List Move, (if w.length = n ∧ Stays w ρ then Φ w else 0) *
      coinTape D {c | w <+: (targetedTrace ⟨p,D⟩ (x+1) c).steps} ∂S03.criticalDisk p =
      ∑' w : List Move, (if w.length = n ∧ Stays w ρ then Φ w else 0) *
        ∫⁻ D, coinTape D {c | w <+: (targetedTrace ⟨p,D⟩ (x+1) c).steps} ∂S03.criticalDisk p := by
    intro x
    rw [lintegral_tsum fun _ => (measurable_of_countable _).aemeasurable]
    exact tsum_congr fun w => lintegral_const_mul _ (measurable_of_countable _)
  simp_rw [hx]
  set S := ∑' w : List Move, (if w.length = n ∧ Stays w ρ then wordMass w * Φ w else 0) with hS
  have hone : ∀ x ∈ Finset.Ico (p/4) (p/2), c * S ≤
      ∑' w : List Move, (if w.length = n ∧ Stays w ρ then Φ w else 0) *
        ∫⁻ D, coinTape D {c | w <+: (targetedTrace ⟨p,D⟩ (x+1) c).steps} ∂S03.criticalDisk p := by
    intro x hx
    rw [Finset.mem_Ico] at hx
    rw [hS, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun w => ?_
    split_ifs with hw
    · have h1 : (p : ℝ) / 4 ≤ (x+1 : ℕ) := by
        have : p ≤ 4 * (x+1) := by omega
        have : (p : ℝ) ≤ 4 * (x+1 : ℕ) := by exact_mod_cast this
        linarith
      have h2 : ((x+1 : ℕ) : ℝ) ≤ 3 * p / 4 := by
        have : 4 * (x+1) ≤ 3 * p := by omega
        have : 4 * ((x+1 : ℕ) : ℝ) ≤ 3 * p := by exact_mod_cast this
        linarith
      calc c * (wordMass w * Φ w) = Φ w * (c * wordMass w) := by ring
        _ ≤ _ := by gcongr; exact hL (x+1) w hw.2 h1 h2
    · simp
  have hcard : (p-1 : ℕ) ≤ 8 * (Finset.Ico (p/4) (p/2)).card := by
    rw [Nat.card_Ico]; omega
  have hfin : ((Finset.range (p-1)).card : ℝ≥0∞) ≠ 0 := by
    rw [Finset.card_range]; exact_mod_cast (by omega : p-1 ≠ 0)
  have hfin' : ((Finset.range (p-1)).card : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  calc c / 8 * S = ((Finset.range (p-1)).card : ℝ≥0∞)⁻¹ *
        (((Finset.range (p-1)).card : ℝ≥0∞) / 8 * (c * S)) := by
        rw [← mul_assoc, ← mul_div_assoc, ENNReal.inv_mul_cancel hfin hfin', ENNReal.div_eq_inv_mul,
          ENNReal.div_eq_inv_mul, mul_one, mul_assoc]
    _ ≤ ((Finset.range (p-1)).card : ℝ≥0∞)⁻¹ * ∑ x ∈ Finset.Ico (p/4) (p/2), c * S := by
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr
        rw [Finset.card_range]
        refine ENNReal.div_le_of_le_mul' ?_
        exact_mod_cast hcard
    _ ≤ _ := by
        gcongr
        refine (Finset.sum_le_sum hone).trans (Finset.sum_le_sum_of_subset ?_)
        intro x hx
        rw [Finset.mem_Ico] at hx
        rw [Finset.mem_range]; omega

end CriticalFK.P578
