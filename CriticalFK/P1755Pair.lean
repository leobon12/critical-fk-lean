import CriticalFK.P1755Walk
import CriticalFK.P1715
import CriticalFK.P1817Window
import CriticalFK.P1311Mass

/-! P1755: from the fan of one disk to the freely mixed pair, and the tail of the central perimeter. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1755
open I01 S03 S48 P659 P1664 P1715

/-- Maps in which the caller below the rules has a word in `W`. -/
def palmDeep (s : Bool) (fs : ℕ → List Rule) (W : Set (List F14.Step)) : Set PalmSample :=
  {x | ∃ D, palmFound x s fs (fun _ => .kid (seen W)) = some D}

def codeDeep (s : Bool) (fs : ℕ → List Rule) (W : Set (List F14.Step)) : Set (P191.CutCode × (Bool → Seeds)) :=
  ⋃ C : S08.Filling, codeHit s fs (fun _ => .kid (seen W)) C

theorem codeDeep_measurable (s fs W) : MeasurableSet (codeDeep s fs W) := .iUnion fun C => codeHit_measurable s fs _ C

theorem palm_le {P : ℝ} (hP : 0 < P) (s : Bool) (fs : ℕ → List Rule) (W : Set (List F14.Step)) :
    pairLaw P (palmDeep s fs W) ≤ (mixedCode P).prod (Measure.pi fun _ : Bool => seedsLaw) (codeDeep s fs W) := by
  rw [← code_tapes_law P660.ring_law hP, Measure.map_apply
    (readCode_measurable.prodMk (tapes_measurable _)) (codeDeep_measurable s fs W)]
  have hbit : ∀ᵐ x ∂pairLaw P, x.2.2.2 = false := ae_iff.2 (bit_null P)
  refine measure_mono_ae ?_
  filter_upwards [hbit, dense_pair hP, dense_tapes hP s] with x ht hx hy
  rintro ⟨D, hD⟩
  have hp : 0 < (codeDisk (readCode x) s).1 := by
    obtain ⟨e, -, he⟩ := chosen_cut P660.ring_law x ht
    have hD' := hD
    rw [palmFound_cut he s] at hD'
    have hinj : Function.Injective (ringDisk e x.2.2 s).dart := by
      refine e.symm.injective.comp ?_
      cases s
      · exact Sum.inl_injective.comp Sum.inl_injective
      · exact Sum.inl_injective.comp Sum.inr_injective
    exact kid_pos (P656.fresh_valid _ hinj true) hD'
  have h := (P1715.keys_good P660.ring_law x.1 x.2.1.1.1 x.2.2).2.2 ht x.2.1.1 rfl x.2.1.2 s hp hx hy fs
    (fun _ => .kid (seen W)) D.filling ⟨D, hD, rfl⟩
  change ((codeDisk (readCode x) s, tapes P660.ring_law x s) : FanInput) ∈ fanHit none (fs (palmBlue x)) _ _ at h
  rw [blue_eq P660.ring_law ht] at h
  exact mem_iUnion.2 ⟨D.filling, hp, h⟩

theorem cell_deep (s : Bool) (fs : ℕ → List Rule) (W : Set (List F14.Step)) (p : ℕ × ℕ) :
    P660.cellLaw p (codeDeep s fs W) ≤
      if 0 < P1715.sideOf s p then fanLaw (P1715.sideOf s p) (deep none (fs p.1) W) else 0 := by
  have hs : ∀ z : P191.CutCode × (Bool → Seeds), z.1.1 = p → (codeDisk z.1 s).1 = P1715.sideOf s p := by
    rintro z rfl; cases s <;> rfl
  split_ifs with hp
  · have hm : Measurable fun z : P191.CutCode × (Bool → Seeds) => ((codeDisk z.1 s, z.2 s) : FanInput) :=
      ((measurable_of_countable fun c : P191.CutCode => codeDisk c s).comp measurable_fst).prodMk
        ((measurable_pi_apply s).comp measurable_snd)
    rw [← cell_side s p, Measure.map_apply hm (deep_measurable _ _ _)]
    refine measure_mono_ae ?_
    filter_upwards [cell_index p] with z hz h
    obtain ⟨C, h2⟩ := mem_iUnion.1 h
    have h3 := h2.2
    rw [hz] at h3
    exact mem_iUnion.2 ⟨C, h3⟩
  · refine le_of_eq (measure_mono_null (t := {z | ¬ z.1.1 = p}) (fun z h hz => hp ?_) (ae_iff.1 (cell_index p)))
    obtain ⟨C, h2⟩ := mem_iUnion.1 h
    rw [← hs z hz]
    exact h2.1

/-- The mixture over the two perimeters. -/
theorem pair_deep {P : ℝ} (hP : 0 < P) (s : Bool) (fs : ℕ → List Rule) (W : Set (List F14.Step)) {K : ℝ} {η : ℝ≥0∞}
    (h : ∀ B k : ℕ, 0 < k → (k : ℝ) ≤ K → fanLaw k (deep none (fs B) W) ≤ η) :
    pairLaw P (palmDeep s fs W) ≤ S09.normalizedFinite (P660.indexLaw P) {p | ¬ (P1715.sideOf s p : ℝ) ≤ K} + η := by
  have hν := P660.index_prob hP
  set ν := S09.normalizedFinite (P660.indexLaw P)
  refine (palm_le hP s fs W).trans ?_
  rw [P660.mixed_eq, Measure.bind_apply (codeDeep_measurable s fs W) (Measurable.of_discrete).aemeasurable]
  refine (lintegral_mono (g := fun p => {p : ℕ × ℕ | ¬ (P1715.sideOf s p : ℝ) ≤ K}.indicator (fun _ => (1 : ℝ≥0∞)) p + η) fun p => ?_).trans ?_
  · refine (cell_deep s fs W p).trans ?_
    split_ifs with h0
    · by_cases hK : (P1715.sideOf s p : ℝ) ≤ K
      · exact (h p.1 _ h0 hK).trans le_add_self
      · beta_reduce
        rw [indicator_of_mem (show p ∈ {p : ℕ × ℕ | ¬ (P1715.sideOf s p : ℝ) ≤ K} from hK)]
        exact prob_le_one.trans le_self_add
    · exact zero_le
  · rw [lintegral_add_right _ measurable_const, lintegral_indicator_const .of_discrete, one_mul,
      lintegral_const, measure_univ, mul_one]

theorem side_le {s : Bool} {p : ℕ × ℕ} (h0 : 0 < p.1) (h : centralWindow p.1 p.2) : (P1715.sideOf s p : ℝ) ≤ 2 * p.1 := by
  have h1 : (1 : ℝ) ≤ p.1 := by exact_mod_cast h0
  cases s with
  | false => change (p.1 : ℝ) ≤ _; linarith
  | true =>
    change (p.2 : ℝ) ≤ _
    have h2 := (abs_le.1 h).2
    have h3 : (p.1 : ℝ) ^ (3 / 4 : ℝ) ≤ (p.1 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
    rw [Real.rpow_one] at h3
    linarith

/-- **The central perimeter is rarely much larger than `P`.** -/
theorem index_tail : ∃ D : ℝ, 0 < D ∧ ∀ᶠ P : ℝ in atTop, ∀ (s : Bool) (K : ℝ),
    S09.normalizedFinite (P660.indexLaw P) {p | ¬ (P1715.sideOf s p : ℝ) ≤ K} ≤ ENNReal.ofReal (D * Real.exp (-(K / (4 * P)))) := by
  obtain ⟨c, hc, hmass⟩ := P1311.mass_lower
  refine ⟨c⁻¹ * 8, by positivity, ?_⟩
  filter_upwards [hmass, eventually_ge_atTop 1] with P h1 hP s K
  have hP0 : 0 < P := by linarith
  have h2 : P660.indexLaw P univ = ∫⁻ x, palmWeight P x ∂palmSource := by
    rw [palmWeight_mass P660.ring_law, codeIntensity_mass P660.ring_law, P660.indexLaw, Measure.sum_apply _ .univ]
    refine tsum_congr fun p => ?_
    rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  have h3 : P660.indexLaw P {p | ¬ (P1715.sideOf s p : ℝ) ≤ K} ≤ ENNReal.ofReal (8 * Real.exp (-(K / (4 * P)))) := by
    rw [P660.indexLaw, Measure.sum_apply _ .of_discrete]
    have h4 : ∀ p : ℕ × ℕ, ((if 0 < p.1 ∧ centralWindow p.1 p.2 then ENNReal.ofReal (perimeterDensity P p.1 * ringKernel p.1 p.2) else 0) •
        Measure.dirac p) {p | ¬ (P1715.sideOf s p : ℝ) ≤ K} ≤
        ENNReal.ofReal (2 * Real.exp (-(K / (4 * P)))) * P1817.geo (2 * P) p.1 * ENNReal.ofReal (ringKernel p.1 p.2) := by
      intro p
      rw [Measure.smul_apply, smul_eq_mul]
      split_ifs with h5
      swap
      · rw [zero_mul]; exact zero_le
      by_cases h6 : (P1715.sideOf s p : ℝ) ≤ K
      · rw [Measure.dirac_apply' _ .of_discrete, indicator_of_notMem (by simpa using h6), mul_zero]; exact zero_le
      refine (mul_le_of_le_one_right zero_le prob_le_one).trans ?_
      rw [ENNReal.ofReal_mul (density_nonneg P _), P1817.geo,
        ← ENNReal.ofReal_mul (show 0 ≤ 2 * Real.exp (-(K / (4 * P))) by positivity)]
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ((density_bound hP0 _).trans ?_)) _
      have h7 := side_le (s := s) h5.1 h5.2
      have h8 : K ≤ 2 * p.1 := (not_le.1 h6).le.trans h7
      have e1 : Real.exp (-(1 / (2 * P))) ^ p.1 = Real.exp (-(p.1 / (2 * P))) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [e1]
      have e2 : 2 * Real.exp (-(K / (4 * P))) * (1 / (2 * P) * Real.exp (-(p.1 / (2 * P)))) =
          Real.exp (-(K / (4 * P)) + -(p.1 / (2 * P))) / P := by rw [Real.exp_add]; field_simp
      rw [e2]
      refine div_le_div_of_nonneg_right (Real.exp_le_exp.2 ?_) hP0.le
      have h9 : K / (4 * P) ≤ p.1 / (2 * P) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      have e3 : -(p.1 : ℝ) / P = -(p.1 / (2 * P)) + -(p.1 / (2 * P)) := by field_simp; ring
      rw [e3]; linarith
    refine (ENNReal.tsum_le_tsum h4).trans ?_
    rw [ENNReal.tsum_prod']
    simp_rw [ENNReal.tsum_mul_left, ring_mass]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
    have h5 := P1817.geo_sum (P := 2 * P) (by linarith)
    calc _ ≤ ENNReal.ofReal (2 * Real.exp (-(K / (4 * P)))) * 2 * 2 := by gcongr
      _ = ENNReal.ofReal (2 * Real.exp (-(K / (4 * P)))) * ENNReal.ofReal 4 := by rw [mul_assoc]; congr 1; norm_num
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  rw [S09.normalizedFinite, Measure.smul_apply, smul_eq_mul, h2, mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hc]
  exact mul_le_mul' (ENNReal.inv_le_inv.2 h1) h3

end CriticalFK.P1755
#print axioms CriticalFK.P1755.pair_deep
#print axioms CriticalFK.P1755.index_tail
